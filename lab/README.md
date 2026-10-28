# Aizelin Lab

Une page web locale qui rejoue, instruction par instruction, une exécution du processeur vérifié : le Verilog extrait du processeur pipeliné Kami `p4mm`, simulé par Verilator avec l'image réelle du système (amorçage, stubs, micronoyau bedrock2, deux programmes CompCert).

La page s'ouvre sur la **vue 3D** (2026-10-28) ; le **laboratoire détaillé**, second onglet, garde toutes les cartes décrites plus bas.

## Vue 3D

Une carte ULX3S simplifiée en 3D (CSS, sans bibliothèque), que l'on tourne à la souris ou au doigt et que l'on zoome (Ctrl + molette, boutons). Chaque composant est cliquable et s'explique en trois temps : *comment ça marche*, *dans Aizelin*, *prouvé ou non*. Le FPGA s'ouvre sur l'intérieur de la puce : le processeur `p4mm` (compteur ordinal et prédiction, mémoire programme, files `f2d`, `d2e`, `e2w`, décodage, banc de registres, exécution, CSR et PMP, écriture et mémoire) et `system.v` (bus, RAM, port de sortie, SPI, CLINT). Les LED, l'ampoule et le terminal du PC suivent la trace : LED 0 à 5 = inverse du nombre d'écritures sur le port 0x1001200c (compteur sur 6 bits), LED 7 = inverse du bit 23, ampoule = bit 23, terminal = octets envoyés, lus en UTF-8.

La **visite guidée** (bouton à gauche des modes) raconte la démonstration en huit étapes : la carte ; la mise sous tension (le programme recopié dans la mémoire d'instructions) ; l'amorçage en mode machine ; le premier passage en mode utilisateur ; le premier appel système ; le noyau ; le premier caractère, suivi jusqu'au PC ; ce qui est prouvé et ce qui est seulement observé. Chaque étape place la caméra, sélectionne le composant concerné, se place au cycle voulu (cherché dans la trace : premier retrait, premier retrait en mode U, premier `ecall`, première instruction du noyau, premier caractère) et lance la lecture ; les énoncés cités renvoient à leurs fichiers. Vérifiée depuis un clone neuf (commit `5e81fb2`, page servie depuis le clone) : les huit étapes, sans erreur dans la console.

Trois modes :

- **Explorer** : cliquer sur un composant pour son explication.
- **Temps réel** : la trace est rejouée cycle par cycle (de 1 à 300 cycles par seconde). Au repos, les blocs de la puce sont éteints ; ils s'allument dans leur couleur quand une règle de `p4mm` les fait travailler à ce cycle (masque des 24 règles de la ligne `P`), quand une instruction se retire, quand le bus sert une requête ; les fils entre deux blocs actifs s'animent dans le sens du flux. Le panneau nomme les règles qui tirent ; chaque file montre l'instruction qu'elle contient. Hors de la fenêtre du pipeline, seuls les retraits, les accès au bus et les caractères sont connus.
- **Suivre une instruction** : un jeton lumineux parcourt le trajet réel d'une instruction, étape par étape, avec les valeurs et les cycles lus dans la trace : adresse envoyée par le compteur ordinal, mot lu, attente dans `f2d`, décodage et lecture des opérandes, exécution, vérification de la PMP, requête sur le bus, retrait. Pour une écriture sur le port de sortie, le jeton sort de la puce et suit les pistes de la carte : convertisseur USB-série, câble, terminal du PC (avec ce que le terminal fait de l'octet : caractère, retour à la ligne, morceau d'un caractère accentué, rien), puis LED et ampoule avec leurs valeurs. Cliquer sur une file en mode Temps réel suit l'instruction qu'elle contient.

Sous la scène, le **code** chargé en mémoire autour de l'instruction courante, désassemblé, avec les étiquettes du programme ; dans la fenêtre du pipeline, chaque instruction en vol porte sa place (adresse lue, dans `f2d`, `d2e`, `e2w`, attente de la mémoire).

Au-dessus de la scène, le **programme chargé au démarrage** : l'image vérifiée (démonstration), l'image du mode sécurité, ou l'un des cinq programmes nus ci-dessous.

## Programmes nus

Cinq petits programmes en assembleur (`verif/lab/prog/`), chargés à la place de l'image vérifiée et exécutés en mode machine depuis l'adresse 0, sans noyau ; ils montrent chacun une partie du processeur.

| Programme | Ce qu'il fait | Ce qu'on y voit |
|---|---|---|
| `bonjour` | écrit « Bonjour, Aizelin ! » | chargements d'octets (`lbu`), boucle, appels, port de sortie |
| `ampoule` | allume et éteint l'ampoule huit fois, puis écrit « fin » | bit 23 du port, LED 7, compteur des LED |
| `calcul` | suite de Fibonacci, puis factorielles de 1 à 12 en décimal | additions, `mul`, `divu`, `remu` (extension M) |
| `tri` | trie un tableau de dix nombres en mémoire (tri à bulles) | `lw`, `sw`, comparaisons, bus et RAM |
| `trap` | lit `misa`, puis `ecall`, `ebreak`, instruction illégale, saut vers une adresse mal alignée ; un `lw` mal aligné | CSR, traps (`mcause`, `mepc`, `mret`) ; le `lw` mal aligné ne fait pas de trap : la norme laisse le choix et le cœur fait l'accès (il rend 0x97000081, les octets 1 à 4 de l'image), comme QEMU et Sail sur les tests `misalign-l*` |

`scripts/lab-prog.sh` assemble chacun (`riscv64-unknown-elf-gcc`, `verif/lab/prog/link.ld` : code à 0, données à 0x1000, pile sous 0x8000), fait l'image (`scripts/lab-prog.py` : `program0..3.hex` et l'en-tête de la trace) et le simule avec le banc de trace ; le simulateur n'est construit qu'une fois (`REUSE`). L'en-tête de chaque trace porte le nom et la description du programme (`# programme`), sa source, sa disposition mémoire (`# region`, que la page utilise à la place de celle de l'image vérifiée), ses étiquettes (`# label`) et la sortie attendue (`# attendu`). `scripts/lab-trace.py` contrôle alors, en plus des contrôles habituels, que la sortie est exactement celle attendue et que deux écritures sur le port sont séparées d'au moins 270 cycles : l'émetteur série de la carte (`scripts/add-uart.py`, 10 bits de 27 cycles) perdrait sinon un octet ; `putc` (`verif/lab/prog/lib.s`) attend en conséquence. Le pipeline est enregistré sur toute la simulation (`PIPEFROM=0`).

Les cinq traces sont aussi rejouées contre la spécification des théorèmes, extraite de Coq (`STAMP=1 scripts/spec-check.sh CLONE lab/traces/prog-*.trace`, ligne `# spec` en tête de chacune) : 49 064 retraits sur 49 064 (bonjour 2 838, ampoule 2 904, calcul 13 642, tri 11 301, trap 18 379), 24 989 écritures de registre, 637 rangements comparés au bus, 337 octets émis, aucun écart, traps de `trap` compris. **Vérifié depuis un clone neuf** (branche `lab-3d`, commit `f4f1540`) : traces régénérées et rejouées, identiques octet pour octet ; page servie depuis le clone sans erreur.

Ces images ne sont pas l'image vérifiée. Le théorème du processeur (`KamiPrivEnd.p4mm_priv_sound` : tout pas de `p4mm` est un pas de la spécification privilégiée) vaut pour tout programme ; les théorèmes du système (`KHw.hw_system`, noyau, isolation, sortie) portent sur l'image vérifiée seulement. La page le dit en tête de chaque trace de programme et dans chaque énoncé.

## Votre programme (service local)

```bash
CLONE=~/risc-v SPEC=~/risc-v/tmp/spec/spec-check python3 scripts/lab-serve.py   # dans WSL, puis http://localhost:8780
```

`scripts/lab-serve.py` sert la page et ajoute, au-dessus de la scène, un bouton « votre programme » et un éditeur : on écrit un programme RV32IM en assembleur (mode machine, chargé à l'adresse 0 ; `putc`, `puts`, `putu`, `puthex` de `lib.s` sont fournis), on choisit le nombre de cycles, et le service l'assemble, le simule sur le Verilog avec le banc de trace (`scripts/lab-prog.sh`, simulateur construit une fois : 20 s la première fois, 2 s ensuite), le contrôle (`scripts/lab-trace.py`) et, si `SPEC` désigne un `spec-check` construit par `scripts/spec-check.sh`, le rejoue contre la spécification des théorèmes. La trace se charge aussitôt dans les deux vues. Les erreurs d'assemblage s'affichent avec les numéros de ligne de l'éditeur ; une écriture sur le port moins de 270 cycles après la précédente donne un avertissement en tête de la trace (l'émetteur série de la carte perdrait l'octet). Variables : `CLONE`, `GEN` (Verilog, comme `lab-trace.sh`), `OUT` (dossier de travail, `~/lab-serve`), `SPEC`.

Le service n'écoute que sur 127.0.0.1, refuse `.include` et `.incbin` (il ne lit que `lib.s`), traite les requêtes une à une, et exige l'en-tête `X-Aizelin: 1`, qui oblige le navigateur à une requête préalable CORS que le service ne satisfait pas : une autre page ouverte dans le navigateur ne peut pas lancer de simulation. Sans ce service (page ouverte depuis un fichier, ou publiée), l'éditeur ne s'affiche pas. Vérifié depuis un clone neuf (commit `adff606` et ce correctif : contrôle de sortie sans objet pour un programme sans sortie attendue) : les cinq traces des programmes nus régénérées sont identiques octet pour octet, et le service lancé depuis le clone assemble, simule et rejoue le programme d'exemple (6 768 retraits, aucun écart avec la spécification).

## Laboratoire détaillé

Ce qui est fait correspond aux étapes 1 à 4 du plan du README (section *More : Aizelin Lab*) :

- **Instruction courante** : adresse, mot, désassemblage RV32IM/Zicsr, explication en français avec les valeurs des registres, effet (registre écrit, écriture en mémoire, caractère émis), région de l'image et mode (M ou U).
- **Chemin dans le processeur** : les blocs traversés selon le type de l'instruction (lecture, décodage, exécution, PMP, mémoire, CSR et traps, écriture), avec les noms des étages de `p4mm` (m10 à m13).
- **Pipeline cycle par cycle** : le contenu réel des étages de `p4mm` (adresse de lecture, `f2d`, `d2e`, `e2w`, attente mémoire) à chaque cycle d'une fenêtre enregistrée, avec pas-à-pas d'un cycle ; les instructions lues après une prédiction de branchement fausse sont marquées « mauvais chemin » (leur époque diffère de celle de l'étage qui les consommera). Depuis le 2026-10-28, les règles de `p4mm` qui tirent à chaque cycle (signaux `WILL_FIRE` du Verilog engendré : lecture, décodage, exécution, requêtes et réponses mémoire, retraits, `irqSample`), chacune avec la règle de la spécification `proc` qui la simule (`KamiPipeRelD.specRule` : pas vide pour la plupart, `execNm`, `execNmZ`, `execLdF`, `execStF`, `irqSample` pour les autres ; les requêtes traitées par la RAM de `system.v` tiennent la place de `processLd`/`processSt` du module `mm`, non extrait, écart T6). Sur la fenêtre de la démo (8 000 cycles), `irqSample` tire à chaque cycle, `instFetchRq` 2 424 fois, `wbNm` 671, `wrongEpoch` 30. **Vérifié depuis un clone neuf** (commit `ad4ab03`) : image identique à `proofs/kernel/KImageWords.v` (`hex-to-coq.py --check`), `scripts/lab-trace.sh` et `scripts/lab-securite.sh` puis `STAMP=1 scripts/spec-check.sh` régénèrent des traces identiques octet pour octet à celles du dépôt (8 000 masques contrôlés sur chacune), et la page servie depuis le clone affiche les règles sans erreur.
- **Registres** : les 32 registres reconstruits, le dernier écrit en surbrillance.
- **Port de sortie** : les caractères écrits sur `0x1001200c`, avec un contrôle de l'exécution affichée (préfixe du message répété).
- **Historique** : les dernières instructions, cliquables.
- **Noyau** (étape 4) : l'état du noyau lu dans sa mémoire reconstruite (processus courant à 0x800, `pc` et `sp` sauvés de chaque processus à 0x840, contenu des files des endpoints à 0xA00, disposition de `KSend.queue`), puis les appels système des deux processus (`send`, `recv` avec la valeur reçue, `yield`) et les changements de processus, déduits de la trace (un `ecall` retiré et les registres `a0`, `a1`, `a7`, convention de `sw/user/sys.s`) ; les accès refusés par la PMP s'y afficheraient aussi.
- **Mémoire** : carte de l'image (code, données, piles, périphériques), dernier accès aux données, vue hexadécimale reconstruite.
- **Énoncé qui couvre le code** (amorce de l'étape 6) : pour chaque région (amorçage, routines PMP, stubs, noyau, programmes), le théorème Rocq qui la couvre (`KernelBoot.boot_correct`, `KernelMT2.trap_entry_RT`, `KSafeImg.ksafe_img`, `KernelUSysR.user_UTR`…), et pour une écriture sur le port de sortie `KHwOut.hw_output`. Chaque mention rappelle que l'énoncé vaut pour toute exécution du modèle sous les hypothèses de `docs/tcb.md`, et ne certifie pas la trace affichée.
- **Énoncé qui couvre chaque événement** (étape 6, 2026-10-28) : pour chaque retrait, en plus de son code, les énoncés de son événement : tout retrait est un pas de la machine de la spécification privilégiée (`KamiPrivEnd.p4mm_priv_sound`) qui garde l'invariant du système (`KHw.hw_system`) ; la règle de retrait de `p4mm` lue dans la trace et la règle de la spécification `proc` qui la simule (`KamiPipeRelD.p4mm_step_rel`, table `PipeRS_table` : `wbNm` → `execNm`, `wbNmZ` → `execNmZ`, `reqLdF` → `execLdF`, `reqStF` → `execStF` ; pour `repLd`, `repLdZ`, `repSt`, pas vide, le pas de `proc` ayant eu lieu au traitement de la requête par la mémoire, `processLd` ou `processSt`) ; accès à une CSR (`KamiCsr.read_model`), `mret` (`KernelMT.MT_mret`), `ecall` du mode U (`KernelUSysR.user_UTR`, puis `Kernel.kernel_trap_ok`), rangement et chargement du mode U (`KernelUSys.user_store_confined`, `user_load_confined`, `KHwIso.hw_system_iso`), écriture sur le port (`KHwOut.hw_output`, `KHwProg.hw_output_progress`), refus de la PMP.
- **Chaque passage dans le noyau confronté à son énoncé** (étape 6, 2026-10-28) : la page lit dans la mémoire reconstruite ce que le noyau lit et écrit. À l'entrée, le contexte sauvé doit contenir les registres x1 à x31 du processus au moment du trap et l'adresse de l'instruction qui l'a pris (`KernelMT2.trap_entry_RT`). L'action est décodée de ce contexte comme le fait `Kernel.decode` (`a7` : 1 send, 2 recv, sinon calcul sans effet ; endpoint `a0`), et le pas attendu est `AbsKernel.step` sur la vue abstraite `Kernel.absOf` (état local d'un processus = son `a1` sauvé ; files des endpoints), avec les tables de domaines de l'image (0xA40, 0xA50, 0xA60). Au retour en mode U, l'état lu doit être ce pas, avec le processus suivant `(p + 1) mod np`, le `pc` sauvé de `p` avancé de 4 et le reste des contextes inchangé : c'est ce que garantit `Kernel.kernel_trap_ok`. Chaque appel de la carte « Noyau » porte la marque du contrôle (✓ et l'action décodée, détail au survol), et la carte donne le décompte et le dernier passage. Résultat : démonstration, 183 passages sur 183 conformes (46 `Send 0`, 46 `Recv 0`, 92 calculs sans effet ; le 184e s'arrête avec la trace) ; mode sécurité, 185 sur 185, dont les 31 qui suivent un refus de la PMP (le noyau décode alors un calcul sans effet et passe à l'autre processus). Contrôle du contrôle : quatre altérations d'une copie de la trace (une écriture dans la file 0, le `a1` sauvé du producteur, le numéro du processus courant, le `pc` sauvé) sont toutes rejetées. C'est un contrôle de l'exécution affichée contre l'énoncé ; l'énoncé, lui, vaut pour toutes les exécutions du modèle. **Vérifié depuis un clone neuf** (branche `lab-preuves`, commit `513a668`, page servie depuis le clone) : mêmes chiffres sur les deux traces, les quatre altérations rejetées, aucune erreur dans la console.
- **Mode sécurité** : une seconde trace d'exemple, `traces/securite.trace`, produite par `scripts/lab-securite.sh` sur une image où un seul mot du consommateur change (à 0x3038, `lui a1, 0x10012` devient `lui a1, 0x4`). Son rangement vise alors 0x400c, dans la pile du producteur, au lieu du port de sortie. On y voit la PMP refuser ce rangement 31 fois (trap, le noyau reprend la main), aucune écriture n'atteindre la RAM du producteur, et aucun caractère sortir, puisque le consommateur rejoue son rangement fautif à chaque reprise. Ce n'est pas l'image vérifiée : la page l'affiche en tête.
- **Mesures** : premier retrait (cycle 4 105, après le chargement du programme), au plus 8 cycles sans retrait ensuite, 3,63 cycles par instruction, premier caractère au cycle 7 544 puis un tous les 4 255 à 4 258 cycles, et l'histogramme des écarts entre deux retraits (avec sa table). Ces chiffres recoupent la mesure de T14.1 (`verif/demo/tb_retire.v`) et en ont corrigé la lecture : les « 7 544 cycles entre deux caractères » étaient le délai du premier caractère depuis le cycle 0.
- **Comparateur** (une des « autres idées » du README) : une seconde trace rejouée au même nombre d'instructions retirées, côte à côte, avec la première divergence surlignée et un résumé (caractères émis, refus de la PMP). Entre la démonstration et le mode sécurité, la divergence tombe à l'instruction n° 951, le `lui` modifié.
- **Rejeu** : lecture à vitesse réglable, pas-à-pas avant et arrière, frise de toute la trace colorée par région (cliquable), sauts au caractère, au trap ou au processus suivant, point d'arrêt sur une adresse.

## Ouvrir

Le plus simple : servir le dossier et ouvrir la page.

```bash
python3 -m http.server 8765 --directory lab
```

Puis ouvrir `http://localhost:8765` : la trace d'exemple `traces/demo.trace` se charge seule. En ouvrant `index.html` directement (`file://`), le navigateur refuse de lire la trace d'office : utiliser le bouton « Ouvrir une trace » ou glisser-déposer le fichier. Rien n'est envoyé hors du navigateur.

Raccourcis : espace (lecture, pause), ← et → (une instruction), Maj+← et Maj+→ (caractère précédent ou suivant).

## Produire une trace

```bash
scripts/lab-trace.sh
```

Prérequis : une image assemblée par `scripts/demo.sh` (les fichiers `program0..3.hex`) et le Verilog régénéré (`GEN_OUT=hw/rtl/generated-iaddr12 IADDR=12 scripts/regen-verilog.sh`). Variables : `CLONE`, `IMG` (dossier des `program*.hex`), `GEN`, `CYCLES` (200 000 par défaut), `OUT`, `TRACE`, `REUSE` (garder le simulateur déjà construit dans `OUT`), `LAB_HEAD` (lignes d'en-tête ajoutées, voir *Programmes nus*).

Pour les programmes nus : `scripts/lab-prog.sh` (variables `CLONE`, `GEN`, `OUT`, `PROGS`), qui écrit `traces/prog-<nom>.trace`.

Le banc `verif/lab/tb_lab.v` écrit un événement par ligne : retraits d'instruction (`R`), requêtes sur le bus mémoire (`M`), caractères (`C`), instructions de mauvais chemin écartées (`D`) et, dans une fenêtre de cycles (`PIPEFROM`, `PIPELEN` : 4 100 et 8 000 par défaut), le contenu des étages du pipeline et le masque des règles qui tirent (`P` ; liste des 24 règles en tête de `tb_lab.v`). Les champs sont lus dans les registres internes du Verilog engendré par `bsc` (élément de la file `e2w`, instruction en attente mémoire, banc de registres). `scripts/lab-trace.py` contrôle ces positions sur toute la trace : chaque instruction retirée, et chaque instruction vue dans un étage, doit être le mot de l'image à son adresse, le registre écrit doit être le champ `rd` de l'instruction, et les valeurs de `lui` et `li` doivent être celles de l'instruction, sauf si une interruption ou une faute de fetch l'a remplacée (le retrait suivant n'est alors pas à pc+4) ; dans la fenêtre, les règles de retrait et `wrongEpoch` du masque doivent être exactement les lignes `R` et `D` du même cycle (8 000 masques contrôlés sur chaque trace fournie). Il ajoute ensuite les mots de l'image en tête du fichier.

**Vérifié depuis un clone neuf** (2026-10-27, branche `lab` au commit `0f42437`) : l'image utilisée est identique à l'image formelle (`scripts/hex-to-coq.py --check proofs/kernel/KImageWords.v`), et `scripts/lab-trace.sh` et `scripts/lab-securite.sh` régénèrent des traces identiques octet par octet à `traces/demo.trace` et `traces/securite.trace`.

La trace d'exemple (200 000 cycles, 3,8 Mo) contient 53 972 retraits, 37 112 requêtes sur le bus, 46 caractères (deux fois « Hello from CompCert » suivi d'un saut de ligne, puis « Hello » et une espace), 651 instructions de mauvais chemin écartées, et le pipeline des cycles 4 100 à 12 099 (23 364 instructions en vol, toutes contrôlées contre l'image).

## Observé, ou prouvé ?

La page montre une exécution observée, pas une preuve. Les théorèmes Rocq du projet portent sur toutes les exécutions du modèle Kami, dans le cadre des hypothèses de [docs/tcb.md](../docs/tcb.md). Le port de sortie ne reçoit qu'un préfixe du message répété (`KHwOut.hw_output`). Toute trace se prolonge en une trace qui en écrit autant qu'on veut (`KHwProg.p4mm_output_progress`). Aucun processus n'écrit dans la RAM de l'autre (`KHwIso.hw_system_iso`). L'extraction Kami → Bluespec → Verilog, Verilator, la synthèse et les durées en cycles restent hors des preuves.

Les deux traces fournies sont aussi rejouées contre la spécification des théorèmes elle-même, extraite de Coq (`scripts/spec-check.sh`, [docs/spec-executable.md](../docs/spec-executable.md)). Chaque instruction retirée, chaque registre écrit, chaque rangement sur le bus, chaque faute et chaque caractère concordent. Ce rejeu ne remplace pas une preuve, mais il relie l'exécution affichée au modèle sur lequel portent les preuves. La page l'affiche dans un encadré vert, tiré de la ligne `# spec` de l'en-tête de la trace, que `STAMP=1 scripts/spec-check.sh` écrit quand la trace concorde.

Le schéma « chemin dans le processeur » de l'instruction retirée est déduit de son type ; la carte « Pipeline » montre, elle, le contenu réel des étages, dans la fenêtre enregistrée.

## Suite

- ~~Étape 4, suite : nommer les appels du noyau à partir de son code (AbsKernel) plutôt que des registres de l'appelant.~~ Fait le 2026-10-28 : chaque appel porte l'action que le noyau décode de son contexte (`Kernel.decode`), à côté de celle que donnent les registres de l'appelant.
- Étape 5 : traces depuis la carte FPGA, quand elle sera disponible.
- ~~Étape 6, suite : relier chaque événement (pas seulement chaque région) à l'énoncé qui le couvre.~~ Fait le 2026-10-28 (voir plus haut). La règle de retrait est reliée à sa règle de `proc` ; la carte « Mesures » cite la borne prouvée en pas de Kami (`KamiPipeProg.p4mm_progress_run` : au plus 11 pas de service entre deux retraits une fois le programme chargé). Les règles qui ne retirent pas sont enregistrées dans la fenêtre du pipeline et reliées de même (carte « Pipeline »). Reste : le code compilé du noyau instruction par instruction (`compiler_correct_wp`), et l'enregistrement des règles sur toute la trace (aujourd'hui, la fenêtre de 8 000 cycles).
- Pipeline : ~~animer le passage d'un étage à l'autre~~ (fait le 2026-10-28 dans la vue 3D : modes Temps réel et Suivre une instruction) ; enregistrer toute l'exécution de la démonstration, en compressant la trace (fait pour les programmes nus, courts).
- Vue 3D : ~~des programmes de l'utilisateur~~ (fait le 2026-10-28 : `scripts/lab-serve.py`, voir *Votre programme*) ; la carte réelle à l'étape 5.
