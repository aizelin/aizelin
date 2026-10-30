# T6 — `system.v` vérifié formellement : RAM, CLINT, décodage, émetteur série (2026-10-30)

**Français** · [English](t6-system-formel.en.md)

**Point de départ.** Le théorème final porte sur le processeur Kami `p4mm = p4st ++ iom ++ mm` ; sa mémoire (`mm`) et ses files de requêtes (`iom`) sont des modules Kami prouvés mais **non extraits** : dans le matériel, leur rôle est tenu par du Verilog écrit à la main — la RAM, le décodage d'adresses et les registres GPIO/SPI de `system.v` (bedrock2, `processor/integration/system.v`), le CLINT (`hw/rtl/clint.v`) et l'émetteur série de la carte (`hw/rtl/uart_tx.v`), assemblés par `scripts/fix-system-ram.py`. C'est l'écart **T6** de [tcb.md](tcb.md), jusqu'ici couvert par des tests seulement ; le bug T13 (écritures partielles non alignées de la RAM, 2026-10-13) en venait. Ce document décrit la vérification formelle de ce Verilog par SymbiYosys : `scripts/formal-system.sh`, propriétés dans `verif/formal/`.

## 1. Ce qui est vérifié

Le fichier vérifié est le `system.v` **composé** exactement comme le produisent les flux de simulation, de synthèse et de la carte (`fix-system-ram.py` avec `UART=1` : RAM corrigée de T13, CLINT branché, émetteur série sur le port 0x1001200c), augmenté de blocs `` `ifdef FORMAL `` (propriétés) que seul `read_verilog -formal` active, et dont le bloc `initial $readmemh` de la RAM est retiré : **le contenu initial de la mémoire est quelconque**, la propriété vaut pour toute image. Le processeur `mkTop` (Verilog engendré par `bsc` depuis Kami, hors du périmètre : c'est l'objet des théorèmes et de l'écart T3) est remplacé par un bouchon aux sorties libres (`verif/formal/mkTop_stub.v`) : toute suite de requêtes est examinée.

### 1.1 La RAM équivaut à la mémoire de Kami (`verif/formal/ram_props.v`)

Sémantique de référence : celle du module `mm` (`Kami/Ex/SC.v`, `memStoreBytes`, `memLoadBytes`). Une requête `(addr, write_enable, write_byte_enable, write)` écrit, pour `j = 0..3`, l'octet `j` de la donnée à l'adresse d'octet `addr + j` si `write_byte_enable[j]` ; une lecture renvoie au cycle suivant les octets d'adresses `addr`, `addr + 1`, `addr + 2`, `addr + 3`, poids faible d'abord ; les adresses sont prises modulo la taille (4 · 2^LGSZW octets), `addr` étant quelconque, aligné ou non.

Méthode : une adresse d'octet `B` arbitraire mais fixe (`anyconst`) et un registre `f_sb`, ce que vaut l'octet `B` dans le modèle, mis à jour par chaque écriture qui le touche. Trois assertions : `f_sb` égale l'octet `B` tel que la RAM le range (voie `B mod 4`, mot `B div 4`) ; `rs_en` suit `rq_en` d'un cycle ; si une lecture a touché `B`, l'octet rendu à la place correspondante vaut `f_sb` au moment de la requête. `B` étant quelconque, c'est l'égalité de toutes les lectures avec le modèle pour toute suite de requêtes.

**Résultat** : prouvé par induction (k = 3, `yosys-smtbmc` avec yices) pour `LGSZW = 8` (1 Kio, défaut du module) et pour **`LGSZW = 13`, la taille déployée (32 Kio)** ; le contrôle borné à 10 cycles passe aussi.

### 1.2 Le CLINT (`verif/formal/clint_props.v`)

Spécification explicite de l'en-tête de `hw/rtl/clint.v` : `mtip = (mtime >= mtimecmp)` ; `hit` exactement pour les quatre mots `0x02004000`, `0x02004004` (`mtimecmp`), `0x0200BFF8`, `0x0200BFFC` (`mtime`) quand une requête est présentée ; la lecture rend le registre désigné ; au reset `mtime = 0` et `mtimecmp` tout à un ; ensuite `mtime` compte un tick par cycle, sauf l'écriture d'une moitié qui l'emporte sur l'incrément ; chaque moitié de `mtimecmp` ne change que par son écriture ; une lecture ne change rien. **Prouvé** par induction (k = 3).

### 1.3 Le décodage du système (`verif/formal/system_props.v`)

Vu du cœur : la fenêtre RAM est `[0, 2^(LGSZW+2))` (32 Kio) ; les dix registres MMIO connus (GPIO `0x10012008`, `0x1001200c`, `0x10012038`, SPI `0x10024018`, `0x10024048`, `0x1002404c`, CLINT) sont disjoints de la RAM ; une requête RAM reçoit sa réponse exactement un cycle plus tard, une requête sur un registre connu une réponse « instantanée » le même cycle (le CLINT seulement pour ses adresses) ; la lecture du port de sortie rend l'état des LED, son écriture pose la lampe (bit 23). Sous l'hypothèse que le cœur ne présente pas de requête MMIO pendant qu'une réponse de la RAM est en route, les deux réponses ne coïncident jamais : celle présentée au cœur est la bonne. Cette hypothèse est celle du cœur de Kami : une seule requête de donnée en vol (`stall`), et les requêtes du chargement initial sont toutes des requêtes RAM. **Prouvé** par induction (k = 3), le module `system` entier (avec les propriétés de la RAM, du CLINT et de l'UART qu'il contient).

### 1.4 L'émetteur série de la carte (`verif/formal/uart_props.v`)

Modèle indépendant : à l'acceptation d'un octet (émetteur au repos), la trame `{1, data, 0}` est figée et un compteur démarre ; la ligne reste à 1 pendant `DIV` cycles, puis porte le bit `k` de la trame (départ 0, huit bits de donnée poids faible d'abord, arrêt 1) pendant les cycles `DIV·(k+1)` à `DIV·(k+2) − 1`, puis le repos ; un octet écrit pendant l'émission est perdu. Des invariants relient le compteur du modèle aux registres de l'émetteur. **Prouvé** par induction (k = 3) pour `DIV = 27` (défaut) et `DIV = 13` (carte ECP5-5G EVN à 1,5 MHz, 115 200 bauds).

## 2. Contre-épreuves

Trois mutations, chacune réfutée par un contre-exemple (`expect fail` dans `system.sby`) :

- **la RAM d'avant T13** (`--ancienne-ram` : autorisation d'écriture indexée par la voie, patch `patches/bedrock2/0008` à l'envers) — contre-exemple trouvé en 6 cycles : octet observé 774 (alignement 2), écriture à l'adresse 774 avec `write_byte_enable = 0001`, soit un `sb` à un décalage 2 : exactement le bug du 2026-10-13, que le test aléatoire avait mis une journée à exhiber ;
- **le CLINT qui compte par deux** ;
- **la trame série inversée** (bits de départ et d'arrêt échangés).

## 3. Constats

- **Hors fenêtre, pas de réponse.** Une requête dont l'adresse n'est ni dans la RAM ni l'un des dix registres connus ne reçoit aucune réponse : le cœur attendrait indéfiniment. La spécification de Kami traite toute adresse ≥ 2^memSizeLg comme un appel externe `mmioExec` à la réponse quelconque (`kami_AbsMMIO`, `KamiProc.v`) : le matériel n'en réalise qu'une partie. Sans portée pour le système vérifié : le journal MMIO de toute trace est fait des seules écritures du port `0x1001200c` (C6, `KHwOut.hw_output`), et tout autre accès est dans la RAM. À retenir pour tout autre logiciel.
- **Réponse d'écriture.** La RAM répond aussi aux écritures, avec une donnée sans signification (le dernier mot lu) ; le cœur l'ignore. Le modèle n'exige rien de cette donnée.
- **Octet perdu.** Un octet écrit sur le port pendant l'émission d'une trame n'est pas transmis. Une trame dure `10·DIV` cycles (270 à `DIV = 27`) ; le contrôle du Lab exige au moins 270 cycles entre deux caractères du programme, ce que l'image vérifiée respecte.

## 4. Ce que cela dit, et ce que cela ne dit pas

Dit : le Verilog écrit à la main qui tient le rôle de la mémoire et des périphériques fait ce que dit sa spécification explicite, pour toute suite de requêtes, toute image initiale et la taille déployée ; en particulier la RAM a exactement la sémantique de la mémoire prouvée de Kami, ce qui ferme la classe de bugs de T13 par une preuve et non plus par des tests. Ne dit pas : (1) que le cœur engendré respecte le protocole supposé (une requête de donnée en vol) — c'est une propriété de Kami, lue dans `p4mm` et non prouvée ici ; (2) rien sur les FIFO de `Top.bsv` ni sur l'extraction Bluespec (T3) ; (3) rien sur le temps réel, l'horloge ni la carte (T5, T10) ; (4) l'écart **T6 reste ouvert** : les modules Kami `iom` et `mm` ne sont toujours pas extraits — il est **atténué** : leurs homologues sont vérifiés contre une spécification explicite, et le lien avec Kami est fait pour la RAM.

## 5. Reproduction

```
scripts/formal-system.sh                 # dans un clone construit (deps/bedrock2 présent)
B=<arbre bedrock2> OUT=<dossier> TASKS="ram_prove13 ram_old" scripts/formal-system.sh
```

Outils : SymbiYosys et yices 2.6.5 dans `~/formal-tools/inst` (installés pour C3, `scripts/eqy-env.sh`), Yosys 0.33. Dix tâches (`verif/formal/system.sby`) : sept preuves par induction ou contrôle borné, trois contre-épreuves ; quelques secondes chacune (moins d'une minute en tout). Sortie : `OUT/system_formal.v` (le fichier vérifié), `OUT/system_old.v`, `system_clint_mut.v`, `system_uart_mut.v` (les mutants), `OUT/system_<tâche>/` (journaux et traces).

**Vérifié depuis un clone neuf** (`~/t6-fresh`, clone superficiel de `t6-formel` au commit `cdfc652`, arbre bedrock2 de `~/risc-v-fresh15`) : les dix tâches au résultat attendu, sept preuves `PASS` (`ram_prove`, `ram_prove13`, `ram_bmc`, `clint_prove`, `system_prove`, `uart_prove`, `uart_prove13`) et trois contre-épreuves `FAIL` (`ram_old`, `clint_mut`, `uart_mut`), en moins d'une minute.
