# Aizelin Lab

Une page web locale qui rejoue, instruction par instruction, une exécution du processeur vérifié : le Verilog extrait du processeur pipeliné Kami `p4mm`, simulé par Verilator avec l'image réelle du système (amorçage, stubs, micronoyau bedrock2, deux programmes CompCert).

Ce qui est fait correspond aux étapes 1 à 4 du plan du README (section *More : Aizelin Lab*) :

- **Instruction courante** : adresse, mot, désassemblage RV32IM/Zicsr, explication en français avec les valeurs des registres, effet (registre écrit, écriture en mémoire, caractère émis), région de l'image et mode (M ou U).
- **Chemin dans le processeur** : les blocs traversés selon le type de l'instruction (lecture, décodage, exécution, PMP, mémoire, CSR et traps, écriture), avec les noms des étages de `p4mm` (m10 à m13).
- **Pipeline cycle par cycle** : le contenu réel des étages de `p4mm` (adresse de lecture, `f2d`, `d2e`, `e2w`, attente mémoire) à chaque cycle d'une fenêtre enregistrée, avec pas-à-pas d'un cycle ; les instructions lues après une prédiction de branchement fausse sont marquées « mauvais chemin » (leur époque diffère de celle de l'étage qui les consommera).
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

Prérequis : une image assemblée par `scripts/demo.sh` (les fichiers `program0..3.hex`) et le Verilog régénéré (`GEN_OUT=hw/rtl/generated-iaddr12 IADDR=12 scripts/regen-verilog.sh`). Variables : `CLONE`, `IMG` (dossier des `program*.hex`), `GEN`, `CYCLES` (200 000 par défaut), `OUT`, `TRACE`.

Le banc `verif/lab/tb_lab.v` écrit un événement par ligne : retraits d'instruction (`R`), requêtes sur le bus mémoire (`M`), caractères (`C`), instructions de mauvais chemin écartées (`D`) et, dans une fenêtre de cycles (`PIPEFROM`, `PIPELEN` : 4 100 et 8 000 par défaut), le contenu des étages du pipeline (`P`). Les champs sont lus dans les registres internes du Verilog engendré par `bsc` (élément de la file `e2w`, instruction en attente mémoire, banc de registres). `scripts/lab-trace.py` contrôle ces positions sur toute la trace : chaque instruction retirée, et chaque instruction vue dans un étage, doit être le mot de l'image à son adresse, le registre écrit doit être le champ `rd` de l'instruction, et les valeurs de `lui` et `li` doivent être celles de l'instruction, sauf si une interruption ou une faute de fetch l'a remplacée (le retrait suivant n'est alors pas à pc+4). Il ajoute ensuite les mots de l'image en tête du fichier.

**Vérifié depuis un clone neuf** (2026-10-27, branche `lab` au commit `0f42437`) : l'image utilisée est identique à l'image formelle (`scripts/hex-to-coq.py --check proofs/kernel/KImageWords.v`), et `scripts/lab-trace.sh` et `scripts/lab-securite.sh` régénèrent des traces identiques octet par octet à `traces/demo.trace` et `traces/securite.trace`.

La trace d'exemple (200 000 cycles, 3,8 Mo) contient 53 972 retraits, 37 112 requêtes sur le bus, 46 caractères (deux fois « Hello from CompCert » suivi d'un saut de ligne, puis « Hello » et une espace), 651 instructions de mauvais chemin écartées, et le pipeline des cycles 4 100 à 12 099 (23 364 instructions en vol, toutes contrôlées contre l'image).

## Observé, ou prouvé ?

La page montre une exécution observée, pas une preuve. Les théorèmes Rocq du projet portent sur toutes les exécutions du modèle Kami, dans le cadre des hypothèses de [docs/tcb.md](../docs/tcb.md). Le port de sortie ne reçoit qu'un préfixe du message répété (`KHwOut.hw_output`). Toute trace se prolonge en une trace qui en écrit autant qu'on veut (`KHwProg.p4mm_output_progress`). Aucun processus n'écrit dans la RAM de l'autre (`KHwIso.hw_system_iso`). L'extraction Kami → Bluespec → Verilog, Verilator, la synthèse et les durées en cycles restent hors des preuves.

Les deux traces fournies sont aussi rejouées contre la spécification des théorèmes elle-même, extraite de Coq (`scripts/spec-check.sh`, [docs/spec-executable.md](../docs/spec-executable.md)). Chaque instruction retirée, chaque registre écrit, chaque rangement sur le bus, chaque faute et chaque caractère concordent. Ce rejeu ne remplace pas une preuve, mais il relie l'exécution affichée au modèle sur lequel portent les preuves. La page l'affiche dans un encadré vert, tiré de la ligne `# spec` de l'en-tête de la trace, que `STAMP=1 scripts/spec-check.sh` écrit quand la trace concorde.

Le schéma « chemin dans le processeur » de l'instruction retirée est déduit de son type ; la carte « Pipeline » montre, elle, le contenu réel des étages, dans la fenêtre enregistrée.

## Suite

- ~~Étape 4, suite : nommer les appels du noyau à partir de son code (AbsKernel) plutôt que des registres de l'appelant.~~ Fait le 2026-10-28 : chaque appel porte l'action que le noyau décode de son contexte (`Kernel.decode`), à côté de celle que donnent les registres de l'appelant.
- Étape 5 : traces depuis la carte FPGA, quand elle sera disponible.
- ~~Étape 6, suite : relier chaque événement (pas seulement chaque région) à l'énoncé qui le couvre.~~ Fait le 2026-10-28 (voir plus haut). La règle de retrait est reliée à sa règle de `proc` ; la carte « Mesures » cite la borne prouvée en pas de Kami (`KamiPipeProg.p4mm_progress_run` : au plus 11 pas de service entre deux retraits une fois le programme chargé). Reste : les règles qui ne retirent pas (lecture, décodage, exécution, traitement mémoire) dans la carte « Pipeline », qu'il faudrait enregistrer dans la trace, et le code compilé du noyau instruction par instruction (`compiler_correct_wp`).
- Pipeline : animer le passage d'un étage à l'autre (aujourd'hui, un instantané par cycle) et enregistrer toute l'exécution, en compressant la trace.
