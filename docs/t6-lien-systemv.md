# T6 — lien mécanique entre `system.v` et le modèle Kami `sysMem`

**Français** · [English](t6-lien-systemv.en.md)

Le théorème de sûreté vaut pour `p4st ++ sysMem` (`KHwSys.hw_system_sys`, [tcb.md](tcb.md) T6) ; `sysMem` est un modèle Kami de ce qui remplace `iom ++ mm` dans le matériel. Ce document décrit ce qui le relie au Verilog : le modèle est imprimé en Bluespec par l'imprimeur de Kami, compilé par `bsc`, et un miter SymbiYosys le compare à `system.v` et aux deux `FIFO2` de `Top.bsv`. [t6-system-formel.md](t6-system-formel.md) décrit les propriétés du Verilog elles-mêmes (RAM, CLINT, décodage, UART, files).

## 1. Ce qui est établi

Pour une mémoire de 256, 512 ou 1024 octets (`LGSZW = 6`, `7` ou `8` dans `system.v`, fenêtre RAM de même taille dans le modèle), toute exécution du matériel — `system.v` réel (RAM, décodage, CLINT, émetteur série, GPIO/SPI), deux `FIFO2` réelles câblées comme dans `mkTop.v`, cœur quelconque qui respecte les gardes de `bsc` et les hypothèses du §3 — se décompose, cycle par cycle, en pas de `sysMem` :

1. si le cœur retire une réponse de `rss` : `deq_rsToProc` ;
2. si `system.v` retire la requête de tête de `rqs` : `processLd` ou `processSt` (retrait de la requête, `memOp`, dépôt de la réponse) ;
3. si le cœur dépose une requête : `enq_rqFromProc` ;

et l'état du modèle après ces pas est l'état du matériel : mêmes contenus de files (dont la réponse de la RAM encore en route, que le modèle a déjà déposée), même mémoire (par un octet quelconque `B`, comme `ram_props.v`), même appel externe `mmioExec` (exactement pour les dix registres connus, avec la requête pour argument), même refus des adresses hors fenêtre et hors registres (le modèle ne peut pas relayer, le matériel ne répond pas). Les gardes du modèle (file non vide, non pleine, fenêtre) sont vraies chaque fois que le matériel agit. C'est une simulation pas à pas, prouvée par induction (k = 3) : `t6_prove`.

Ce que cela ferme : l'écart « le modèle `sysMem` est écrit à la main en regard du Verilog ». Le Bluespec du modèle sort de l'imprimeur de Kami ; `t6-bsv-glue.py` en retouche la présentation et, en forme « décalage » (utilisée par `formal-t6.sh`), réécrit les accès au vecteur mémoire, ce que §2 détaille et ne contrôle qu'à 256 octets ; la fidélité du modèle au matériel est vérifiée, pas supposée. Les décisions d'une seule exécution du modèle (ordre des trois pas, relais au cycle de retrait) sont celles du miter ; le modèle est non déterministe, le matériel en réalise une.

## 2. Chaîne

```
KSysMem.sysMem --KSysExtr.sysMemX--> extraction Rocq --PP.ml de Kami (patches 0002, 0004)--> SysMem.bsv   (scripts/t6-gen.sh)
SysMem_<lg>.bsv --t6-bsv-glue.py--> SysMemG.bsv --bsc --> mkG.v --t6-ns.py--> mkG_ns.v                         (scripts/formal-t6.sh)
mkG_ns.v x3 + system.v + FIFO2.v + t6_top.v --formal-t6.py--> system_t6.v --SymbiYosys--> t6_prove
```

- `SysMem_<lg>.bsv` (copies figées `verif/formal/gen-t6/`, contrôlée par `t6-gen.sh`) est la sortie de l'imprimeur : deux files `simpleFifo` de deux places, `mmWin` (mémoire, fenêtre, appel `mmioExec`), les deux règles du relais.
- `t6-bsv-glue.py` ne touche que la présentation : retire le type de largeur nulle des chargements, nomme les extractions d'octets, donne une largeur explicite aux index de la mémoire, et transforme les deux règles du relais en méthodes (pour que `bsc` ne les ordonnance pas avec les méthodes des files : le miter fixe l'ordre des pas). `bsc` est lancé avec `-aggressive-conditions` : sans cette option, il exige la garde de la branche RAM (`Assert`) même pour un registre. **Forme « décalage »** (`--shift`, utilisée par `formal-t6.sh`) : les accès au vecteur mémoire, `update(v, i, x)` et `v[i]`, deviennent des décalages et masques du vecteur empaqueté (élément 0 à poids faible), et l'initialisation à zéro énumérée (`vec(8'h0, …)`) devient `replicate(8'h0)` ; `bsc` en est environ dix fois plus rapide (13 s, 39 s, 2 min à 256, 512, 1024 octets ; la forme d'origine : 1,5 min, 16 min). C'est une étape de confiance de plus : `scripts/t6-equiv.sh` contrôle que les deux formes ont les mêmes sorties pour tout état et toute entrée (miter combinatoire de toutes les sorties, ABC `iprove`, 36 s à 256 octets ; yices n'y conclut pas), et qu'un modèle muté est déclaré non équivalent. Ce contrôle n'est exécuté qu'à la première taille de `formal-t6.sh` (256 octets) ; aux autres tailles, la forme décalage est utilisée sans être comparée à la forme d'origine, et ABC n'est pas vérifié.
- `t6-ns.py` tire de `mkG.v` la fonction d'état suivant (les registres deviennent entrées et sorties ; la logique est celle de `bsc`, mot pour mot).
- `formal-t6.py` insère dans `system` (le vrai `system.v` composé, RAM exposant ses octets) le cœur `t6_top.v` et le miter `t6_link_props.v`.

## 3. Hypothèses

Sur le cœur, toutes prouvées du vrai `mkTop.v` par `full_prove` (`top_compose.v`) :

- à chaque retrait d'une requête par `system.v`, les réponses du modèle moins le retrait du cycle laissent au plus un élément (de la place pour la réponse) ;
- après une requête perdue (hors fenêtre et hors registres), plus aucun dépôt ni retrait ;
- pas de requête de registre pendant qu'une réponse de la RAM est en route (déjà dans `system_props.v` ; un seul port de réponse).

**Fenêtre.** Ces assertions sont prouvées avec le vrai `system.v` à 64 Kio (`LGSZW = 14`, `f_is_ram` : adresse < `0x10000` ; jalon 6b, patch bedrock2 0010) ; le miter les emploie avec une fenêtre de 2^lg octets. Elles ne se transfèrent pas par une preuve : en ramenant `LGSZW` à 6, 7 et 8 (fenêtre de `f_is_ram` alignée), l'induction de `full_prove` échoue (essai du 2026-11-14, 17 s, tâches non conservées) sur « pas de requête hors RAM pendant qu'une réponse de la RAM est en route » : le contre-exemple est le chargement séquentiel de l'image, dont la requête à l'adresse `2^lg`, hors fenêtre, suit des requêtes de la RAM ; il a l'allure d'un état atteignable et n'a pas été cherché plus loin. Le miter à 256, 512 et 1 024 octets décrit donc le lien mémoire d'un cœur idéalisé qui satisfait ces hypothèses, non le système complet à ces tailles ; l'argument d'uniformité du §5 va de ce lien aux 32 Kio, où les hypothèses sont prouvées du vrai cœur. Admis : que ces hypothèses, établies à 32 Kio, soient les bonnes pour l'interface mémoire à la taille déployée (la seule où le cœur réel les satisfait).

Hors miter, comme dans [t6-system-formel.md](t6-system-formel.md) §1.7 : files vides à la mise sous tension. Le câblage des deux files de `t6_top.v` est celui de `mkTop.v` : `formal-t6.sh` en contrôle les lignes dans le Verilog engendré.

## 4. Contre-épreuves

Le fichier vérifié contient aussi les propriétés propres de la RAM, du CLINT, de l'émetteur série et du décodage (`ram_props.v`, `clint_props.v`, `uart_props.v`, `system_props.v`) : un mutant de l'un d'eux est refusé par le même fichier. Dix-sept mutants, chacun réfuté (`expect fail`, `t6_mut.sby`) :

- la RAM d'avant T13 (`t6_ram_old`), une voie de lecture de la RAM mal alignée (`t6_lane`) ;
- la `FIFO2` dont la deuxième place ne glisse plus (`t6_fifo`) ;
- pour **chacun des dix registres de périphériques** (trois GPIO, trois SPI, quatre CLINT) : le décodage matériel ne le reconnaît plus (`t6_drop0` à `t6_drop9`) ; le modèle y répond par un appel `mmioExec`, le matériel par rien : le miter échoue ;
- un registre déplacé dans le modèle (`t6_model`) ;
- le CLINT qui compte par deux (`t6_clint`), la trame série inversée (`t6_uart`, `DIV` 3 pour rester à portée du contrôle borné), la lampe écrite avec le mauvais bit (`t6_gpio`).

Le comportement interne du SPI (registre à décalage, horloge) n'a aucune spécification dans le dépôt : seuls son décodage et ses appels sont comparés. `t6_cover` atteint les sept cas comparés. Les contre-épreuves ne couvrent pas toutes les assertions du miter : toutes n'ont pas leur mutant (tailles, ordre des pas, contenu des files, octet suivi) ; elles montrent que le miter n'est vide ni sur la RAM, ni sur les files, ni sur chaque registre, et ne tournent qu'à la première taille.

## 5. Ce qui reste admis

- **Taille.** Le miter est prouvé à 256, 512 et 1024 octets de RAM (`LGSZW` 6, 7 et 8) : induction en 4 min 41 s, 24 min et 2 h 08 (forme décalage ; à 512 octets, 17 min en forme d'origine en clone neuf), couverture en 1 min 21 s à 512 octets et 15 min à 1 Kio. Le déployé est 32 Kio : `bsc` dépasse 10 Go de mémoire pour le modèle à cette taille (forme décalage, §2) et est tué ; le temps du solveur croît avec la taille. Une preuve indépendante de la taille n'est pas mécanisée (elle demanderait de traiter `LGSZW` comme une variable : largeur d'adresse symbolique, que SymbiYosys ne sait pas faire). À la place, un argument d'uniformité :
  - *Matériel* : dans `system.v`, la taille n'entre que par `LGSZW` : longueur et largeur d'adresse des quatre tableaux d'octets de la RAM (`SZW = 1 << LGSZW`, `addr_[i] = addr[LGSZW+1:2] + (rq_align > i)`), troncature de l'adresse envoyée à la RAM (`mem_rq_addr[LGSZW+1:0]`), borne de la fenêtre (`rq_addr_is_bram = (mem_rq_addr >> (2+LGSZW)) == 0`). Le décodage des dix registres, le CLINT, l'émetteur série, les `FIFO2` et le protocole n'en dépendent pas.
  - *Modèle* : trois constantes de l'impression de Kami (longueur du vecteur mémoire, son initialisation à zéro, borne de la fenêtre) ; `scripts/t6-param.py` (lancé par `t6-gen.sh`) contrôle mécaniquement que les impressions à 2^8, 2^9, 2^10 et 2^15 octets (`SysMem_15.bsv` : la taille déployée) sont identiques à ces constantes près.
  - *Miter* : la largeur de l'octet suivi `t6_B` (`LGSZW + 2` bits) et des vecteurs reliant la RAM au modèle ; aucune assertion, invariant ni hypothèse ne cite une taille.
  - *Pourquoi la preuve se généralise* : une requête n'atteint la mémoire que par son adresse d'octet, tronquée à `LGSZW + 2` bits des deux côtés ; l'octet suivi `B` est quelconque, les autres octets le sont aussi (la preuve ne les lit que par l'égalité avec la RAM) ; passer de 2^n à 2^(n+1) octets ajoute un bit au même calcul de troncature, à la même comparaison de fenêtre et au même tableau. Que la preuve passe sans changement de texte ni d'invariant aux tailles 256, 512 et 1024 octets est un indice, non une preuve, d'uniformité ; la RAM seule est prouvée à `LGSZW = 13` (`ram_prove13`).
  - Remplacer la RAM et la mémoire du modèle par un seul octet suivi (adresse `anyconst`) ne rend pas la preuve indépendante de la taille : ce qu'on compare, le calcul d'index et de fenêtre, porte sur l'adresse de 32 bits et reste dans le miter.
- **Preuve indépendante de la taille : examinée, non réalisable ici.** Trois voies ont été examinées. (1) *Largeur symbolique* : traiter `LGSZW` comme une variable demande une arithmétique d'adresses de largeur non fixée ; SymbiYosys et yices n'ont que des vecteurs de largeur fixe. (2) *Mémoire en tableau SMT, côté matériel* : possible et déjà faite pour la RAM seule à 32 Kio (`ram_prove13` : les tableaux d'octets de Yosys restent des tableaux SMT, le coût ne dépend pas de la taille) ; côté modèle, Kami et `bsc` font de la mémoire un registre de N octets, un vecteur de 8N bits, que le miter doit comparer à la RAM : le coût en dépend. Le lire comme un tableau demanderait de réécrire à la main l'accès à la mémoire de `mkG_ns.v` : ce serait remplacer l'extraction par une définition écrite ici, le contraire du but. (3) *Un seul octet suivi (`anyconst`) côté matériel et côté modèle* : l'octet `B` est déjà suivi (`t6_B`), mais ce qu'on compare est le calcul qui désigne `B` à partir d'une adresse de 32 bits (troncature à `LGSZW + 2` bits, borne de la fenêtre, relais d'un octet à l'autre selon l'alignement) ; abstraire la mémoire à un octet retire ce calcul de la comparaison au lieu de le prouver une fois pour toutes les tailles. Coûts mesurés (preuve par induction, forme décalage) : 4 min 41 s à 256 octets, 24 min à 512, 2 h 08 à 1024 (facteur environ 5 par doublement, mémoire du modèle `bsc` multipliée par 3 par doublement : plus de 10 Go à 32 Kio) ; à ce rythme, 32 Kio (cinq doublements de plus que 1 Kio) demanderait des centaines de jours. La généralisation reste donc un argument écrit (ci-dessus), pas une preuve. Mesure du 2026-11-14 sur le second PC porté à 24 Go : `formal-t6.sh` à 32 Kio (`SIZES=15 MUT=0`, `6c2579c`, `bsc` untagged-g63665af) : `bsc -verilog -aggressive-conditions … -g mkG -u SysMemG.bsv` atteint 23,9 Go de mémoire résidente en 3 min 16 s et est tué par le noyau ; la taille déployée reste hors de portée par cette voie, même avec 24 Go. Confirmation indépendante à 256 octets sur ce second PC (OSS CAD Suite, yosys 0.70, 2026-11-13) : preuve et couverture PASS, mutants refusés.
- **Réponses aux rangements.** La RAM répond à un rangement avec le dernier mot lu, `sysMem` avec 0 ; le miter exclut ces données de la comparaison. Que le cœur les ignore est contrôlé sur le Verilog engendré par `scripts/formal-ni.sh` (non-interférence, 32 min) : deux copies de la fonction d'état suivant de `mkTop.v` (celle de `formal-sched.py`), mêmes entrées et mêmes registres sauf la tête de `rss`, bouclées sur leurs décisions de règles ; toutes les sorties (requêtes émises, gardes, états suivants, écriture du banc quand elle est validée) sont égales, et la relation « seule la tête de `rss` diffère, et seulement si `rss` est vide ou si le cœur attend un rangement » se conserve (contrôle d'un pas, donc inductif). Le contrôle suppose trois faits d'état, chacun une assertion démontrée : H1 `pinit` ⇒ `f_inflight == stall` (`top_props.v:65`), H2 `rss$EMPTY_N == (f_rs_occ != 0)` et `rss$FULL_N == (f_rs_occ != 2)` (`top_props.v:48-49`), H3 `!EN_send_rs_put || f_pend != 0 || rqs$DEQ` (`top_props.v:28`, assertion de la composition avec le vrai `system.v` : `top_compose.v:23`). Ils donnent, quand le cœur attend un rangement et que `rss` n'est pas vide : un seul élément dans `rss`, rien d'autre en vol, donc aucun dépôt de `system.v` ce cycle-là. Non mécanisé : que cet unique élément soit la réponse de la requête en attente (une seule requête en vol, files en ordre). Contre-épreuve : un cœur dont le bit d'arrêt dépend de la donnée quand `repSt` tire est refusé (16 s).
- **Image initiale.** Le miter laisse le contenu initial de la RAM quelconque, le modèle prenant le même par définition de la correspondance ; que l'image chargée dans la RAM réelle soit la `memInit` du théorème (`KHwMem.img_vec`, octets des `program*.hex`) n'est pas comparé ici.
- **Périphériques.** `mmioExec` reste un appel externe : le miter compare l'appel (existence, argument), non la valeur rendue par les registres (prouvée par `system_props.v`, `clint_props.v`, `uart_props.v`).
- **Vivacité.** Rien sur le temps de réponse : le modèle relaie au cycle du retrait, le matériel répond au même cycle (registre) ou au suivant (RAM) ; l'ordre et le contenu sont comparés, non la latence au-delà de ce que `top_gap_props.v` borne.
- **Nature des preuves.** `t6_prove` est une induction non bornée (k = 3, base de profondeur 3 depuis la remise à zéro) ; `t6_cover` et les contre-épreuves sont des contrôles bornés (profondeur 10 et 12) par nature. Le cœur est libre : seul ce que le §3 lui impose est supposé.
- **Outils.** L'imprimeur de Kami (patches 0002/0004), `bsc`, Yosys et SymbiYosys ne sont pas vérifiés ; la présentation de `t6-bsv-glue.py` non plus.
- **`p4st`.** Le lien porte sur l'interface avec la mémoire ; le fait que le Verilog du cœur soit `p4st` reste T3.

## 6. Reproduction

```
scripts/t6-gen.sh               # clone construit : réimprime le modèle et le compare à verif/formal/gen-t6/SysMem_<lg>.bsv
scripts/formal-t6.sh            # bsc, miter, preuve, couverture et dix-sept contre-épreuves ; 256 et 512 octets par défaut (`SIZES="8 9 10"` ajoute 1 Kio, `MUT=0` omet les contre-épreuves)
OUT=<dossier> TASKS="full_prove" scripts/formal-system.sh   # les hypothèses du §3 sur le vrai mkTop.v
scripts/formal-ni.sh            # le cœur ignore la donnée des réponses aux rangements (§5)
```

Outils : `~/formal-tools/inst` (SymbiYosys, yices, Yosys 0.33), `bsc` (`~/bsc-src/inst`), pour `t6-gen.sh` l'arbre Rocq construit.
