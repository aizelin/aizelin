# T9 — la convention d'appel entre les programmes CompCert et le noyau (2026-11-08)

**Français** · [English](t9-abi.en.md)

T9 (`docs/tcb.md`) : « équivalence des conventions d'appel (ABI ILP32D de CompCert contre ce que le noyau suppose) ». Ce document dit ce que T9 recouvre exactement, ce qui est établi, par quoi, et ce qui reste. Cadrage fait le 2026-11-08 (lecture du dépôt et de CompCert, sondes rejouables, relecture indépendante des plans) puis réalisé le même jour.

## 1. De quoi parle T9

Les deux programmes utilisateur (`sw/user/producer.c`, `consumer.c`) sont compilés par CompCert, qui suppose une convention d'appel : arguments entiers dans `a0`–`a7` puis sur la pile, résultat dans `a0`, `sp` et les registres `s0`–`s11` conservés par tout appel, y compris un appel externe. Ces programmes n'appellent le noyau que par trois fonctions écrites à la main en assembleur (`sw/user/sys.s` : `sys_send`, `sys_recv`, `sys_yield`) qui font un `ecall` : numéro dans `a7`, endpoint dans `a0`, valeur dans `a1`. Le noyau (compilé par bedrock2, avec sa propre convention) n'est jamais appelé comme une fonction par un programme utilisateur : seule la frontière `ecall` est en jeu, et la convention de bedrock2 ne la traverse pas.

**T9 n'est l'hypothèse d'aucun théorème.** `hw_system` repose sur les octets des deux binaires, et `UT` est prouvé sur les mots machine décodés, sans la sémantique de CompCert. T9 ne conditionne que le lien entre le C et le binaire, qui passe par la sémantique de CompCert et n'est donc pas séparable de T8.

| Écart | Ce que c'est | Où |
|---|---|---|
| T7 | la chaîne d'outils non vérifiée entre le théorème de CompCert et les octets : `Asmexpand.ml` (cadres de pile, copies d'agrégats), l'impression de l'assembleur (`TargetPrinter.ml`), GNU `as` et `ld` | contrôlée pour `as` et `ld` seulement (`Validate.v`, `check-progs.sh`, `KImageHex`) ; `TargetPrinter.ml` et `Asmexpand.ml` non vérifiés |
| T8 | la sémantique `Asm` de CompCert n'est pas reliée à riscv-coq : mémoire à blocs contre RAM plate, instance de `external_functions_sem`, événements, registres flottants, écriture MMIO par cast entier vers pointeur | périmètre « binaire des deux programmes » (J7) |
| **T9** | le contrat d'interface à la frontière d'appel externe, côté registres (la pile est celle du processus, voir §3) | ce document |

Règle pratique : un énoncé qui cite `Asm.v`, `external_functions_sem` ou `Mem` est T8 ; un énoncé sur `sys.s`, `crt0.s` ou les mots de `prod_prog`/`cons_prog` est T9 ; un énoncé sur `as`, `ld`, `Asmexpand` ou `TargetPrinter` est T7.

## 2. Ce qui est établi

| Exigence de CompCert | Ce qui l'établit | Nature |
|---|---|---|
| Arguments dans `a0`, `a1`…, résultat dans `a0` | `AbiCompCert.compcert_arguments` : `loc_arguments`/`loc_result` de CompCert pour les trois signatures valent `[a0; a1]`, `[a0]`, `[]` et `a0` ; `result_register_a0` : seul `sys_recv` écrit `a0` | Coq (dépend de `Archi.ptr64`, `Parameter` de CompCert, `false` pour rv32-linux) |
| `sp` et `s0`–`s11` conservés par l'appel | côté code utilisateur : `AbiCompCert.stubs_avoid_preserved` (les trois appels n'écrivent ni `sp` ni aucun registre que `is_callee_save` de CompCert déclare sauvegardé ; la liste est CALCULÉE depuis CompCert, `callee_saved_is_compcert`) ; le modèle d'appel externe de CompCert lui-même est vérifié : `undef_keeps_sp_and_saved` (son `undef_caller_save_regs` garde `sp` et ces registres), `undef_destroys_stub_registers` (il rend indéfinis `x1`, `x3`, `x4`, `x10`, `x11`, `x17`, `x31`), `preg_of_names` (`Rn` est `IR Xn`) ; côté noyau : `trap_entry_correct`, `trap_exit_correct`, `Kernel.ctxs_trap` (le stub sauve et restaure `x1`, `x3..x31` et `sp` ; seuls `a1` et le `pc` rangé changent) | Coq (les énoncés qui nomment `Asm` ou `loc_arguments` dépendent de `Archi.ptr64`, `Parameter` de CompCert) |
| Registres écrits = registres détruits par l'appel | `AbiCompCert.stubs_write_destroyed` : tout ce que les appels écrivent (`a0`, `a1`, `a7`) est dans `destroyed_at_call` | Coq |
| Retour `PC <- RA` | chaque appel se termine par `ret` (`KernelAbi.stubs_end_in_ret`) et n'écrit pas `ra` (`stubs_keep_saved`) | Coq, sans axiome |
| Aucun accès mémoire par les appels | `KernelAbi.stubs_no_mem` ; l'isolation mémoire des processus par le noyau est C4 (`KHwIso`) | Coq, sans axiome |
| Empreinte du code | `KernelAbi.stubs_write_only`, `prod_abi`, `cons_abi`, `abi_contract` : les stubs sont épinglés par leur contenu exact ; ils n'écrivent que `a0`, `a1`, `a7` ; `gp`/`tp` jamais lus ni écrits ; `sp` écrit seulement par `crt0` et le prologue de `main` ; producteur : seul `s0` parmi les sauvegardés, consommateur : aucun ; `main` sans `jalr` | Coq, sans axiome |
| Indépendance vis-à-vis des autres registres | `KernelUSys.user_UT` : vrai pour tout contenu des registres autres que `ra` et `s0` | Coq (existant) |
| Aucune instruction flottante | `KernelAbi` : toute instruction hors du fragment de 11 formes fait échouer le contrôle ; `decode RV32IM` rend « invalide » pour un mot F/D (`DecodeValid.v`) ; `build-user.sh` : `-fno-fpu` et gardes par mnémonique ET par encodage | Coq + contrôle de build |
| Même code en `ilp32` et `ilp32d` | `scripts/check-abi-ident.sh` : `producer.bin` et `consumer.bin` identiques ; et `-fno-fpu` ne change pas l'assembleur de CompCert | contrôle rejouable |
| Plus de 8 arguments, `long long`, structures | `scripts/t9-sondes.sh` : dix arguments entiers (les 9e et 10e, de valeurs 9 et 10, rangés en `0(sp)` et `4(sp)`) et `long long` comme gcc `-mabi=ilp32` ; structures par valeur refusées par CompCert (avec `-fstruct-passing` il les passe par pointeur, ce que sa source marque « Wrong » : `cparser/Machine.ml`, cible `rv32`) | observations sur CompCert 3.17, pas des preuves |

### Côté CompCert (depuis T8, [cadrage](t8-compcert-riscv-coq-cadrage.md))

Les lignes ci-dessus comparent le code aux conventions de CompCert ; T8 démontre en plus la conséquence au niveau des registres et de la mémoire, dans la relation d'états de riscv-coq :

| Énoncé | Fichier | Ce qu'il établit | Relatif à |
|---|---|---|---|
| `sim_ext_void`, `sim_ext_recv` | `T8Ext.v` | si les états sont en relation au point d'appel, pour tout état d'arrivée de l'`ecall` permis par `ecall_contract`, l'exécution de la routine (`li a7,k ; ecall ; ret`, `mv a0,a1` en plus pour `sys_recv`) mène à un état en relation avec celui de `exec_step_external` : registres `Vint`/`Vptr` conservés, résultat dans `a0`, `pc` = adresse de retour, mémoire | l'instance de `external_functions_sem` : mémoire inchangée et résultat de `sys_recv` = valeur de `a1` (hypothèses `Hext`, `Hw`) |
| `sim_runx` | `T8Run2.v` | composition de pas ordinaires et d'appels externes en une suite d'instructions de riscv-coq, pour tout comportement de l'`ecall` permis par `ecall_contract` | les mêmes |
| `producer_run_sim`, `producer_run_loop` ; `consumer_run_sim`, `consumer_run_loop` | `T8Prod.v`, `T8Cons.v` | instance sur `main` du producteur (démarrage, puis `k` tours de boucle pour tout `k`, appels `sys_send` et `sys_yield`) et du consommateur sur le chemin sans message (`sys_recv` rend `NO_MSG`, `sys_yield`), mémoire de `Genv.init_mem` | un `external_call` à mémoire inchangée par appel, résultat `Vundef` ou `Vint 0xFFFFFFFF` ; les octets des routines, contrôlés par calcul (`stub_*_ok`) |
| `ecall_contract_img`, `ecall_exec_img`, `ecall_contract_conf_img` | `T8Kernel.v`, `T8KernelSp.v` | le noyau vérifie `ecall_contract` : à la reprise, tous les registres 0..31 sauf `a1` sont ceux de l'`ecall` (donc `sp`, `ra`, `s0`–`s11`), `pc + 4`, mémoire du programme conservée | l'image, trois processus ; conditionnel à `Dyn`, `Hdiff`, `Hread` et `Rz` (`Hdom` levée ; `Dyn` et `Hdiff` déchargées au premier état utilisateur de l'image par `ecall_exec_boot`) ; `ecall_contract_conf_img` restreint le contrat aux mémoires `Confined` (octets lisibles dans la pile de `p` ou le code) et n'a plus `Hread` ; sans `Hsp` ni `Hmem` |

Avec `ecall_contract` comme interface, la conservation de `sp` et des registres sauvegardés à travers un appel système est donc établie sur trois maillons (code des routines, noyau, relation avec l'état de CompCert), sous ces réserves. Ce n'est pas une preuve de la convention d'appel de CompCert en général : `AbiCompCert` reste l'énoncé sur ses définitions, et `external_functions_sem` n'est pas instancié.

Le chemin de preuve est donc : octets du binaire → `prod_words` (`scripts/check-progs.sh`) → `prod_prog` (`prod_encodes`, Coq) → empreinte (`KernelAbi`) → comparaison avec CompCert (`AbiCompCert`).

## 3. Ce qui n'est pas établi

- **La moitié CompCert est établie en partie, relativement à des hypothèses (§ 2, « Côté CompCert »), et n'est pas fermée.** Manquent : l'instance de `Events.external_functions_sem` pour les trois appels (un `Parameter` de CompCert : mémoire inchangée, résultat de `sys_recv` égal à la valeur que le noyau dépose dans `a1` sont des hypothèses des énoncés, non démontrées) ; le lien entre les événements de CompCert et les messages du noyau ; `Hread` et `Rz` de `ecall_contract_img` (tout octet que CompCert lit est dans la pile de `p`, le code ou le rodata ; les emplacements du réduit hors registres sont nuls), non déchargées pour les deux programmes, et `Dyn` et `Hdiff`, déchargées seulement au premier état utilisateur de l'image (`ecall_exec_boot`), sans que les binaires de l'image soient établis identiques à ceux que CompCert compile pour `T8Prod`/`T8Cons` ; plus de trois processus ; la branche du consommateur qui reçoit un message : elle se termine sur l'écriture vers le port de sortie, hors périmètre (décision L5, option A). Détail et coût : [t8-compcert-riscv-coq-cadrage.md](t8-compcert-riscv-coq-cadrage.md) § 4 et 6.
- **L'empreinte est syntaxique.** `rw` lit le registre de destination dans les champs de chaque instruction (onze formes) ; c'est une transcription de la sémantique d'exécution, recoupée par les lemmes `KernelUT.UT_*` (état suivant `setReg rd v regs`), pas démontrée contre `Execute.execute` en général. `Ecall` y est donné comme le contrat du noyau (il lit `a7`, `a0`, `a1` et écrit `a1`), hypothèse prise à `Kernel.ctxs_trap` et non propriété démontrée ici.
- **`main` ne revient jamais** pour ces deux binaires : la restauration des registres sauvegardés par l'appelé n'est pas établie, elle est vide. Le contrat est « les appels système ne modifient ni `sp` ni `s0`–`s11` » ; `main` du producteur modifie `s0` mais ne revient jamais.
- **La conservation de `sp` à travers un `ecall` complet** (processus p, puis les deux autres, puis reprise de p) a maintenant un énoncé : `T8KernelSp.ecall_exec_img` (la machine à la reprise de p porte les registres de `save_regs` sauf `a1`, le même `sp`, `pc + 4`, la même mémoire au-dessus de `pr_lo P` hors pile de l'autre processus) et `ecall_contract_img`, qui en tire `ecall_contract` (tous les registres 0..31 sauf `a1` inchangés, donc `sp`, `ra` et `s0`–`s11`). La valeur de `sp` reprise est `ctxs[36 q + 2]`, égale à celle de `ctxs` avant la trappe puis à `sp` à l'`ecall`. Portée : l'image du noyau, trois processus, sous les invariants de `KSafeGWS`/`Dyn` (`PmpAny`, `UHi`, `CtxAll`, `AbsRun`…) et les hypothèses `Dyn`, `Hdiff`, `Hread`, `Rz` (`Hdom` est levée) ; sans `Hsp` ni `Hmem`. Le chiffrage de 6–14 jours de cette puce, dans la version précédente de ce document, est caduc.
- **Le lien avec les registres d'arguments du noyau est par numéro** : `Kernel.decode` lit `a7`, `a0`, `a1` (indices 17, 10, 11), CompCert donne `R10`, `R11` ; aucun énoncé unique ne relie les deux, et les signatures de `AbiCompCert` sont transcrites de `syscall.h`.
- **La pile est établie en partie** : les appels n'accèdent pas à la mémoire (`stubs_no_mem`), la pile de `main` est dans la partition du processus (isolation C4), l'allocation du cadre (`Pallocframe` contre `mv x30,x2 ; addi x2,x2,-N ; sw x30,ofs(x2)`) est simulée (`T8Mem.sim_allocframe`) et exécutée sur `main` du producteur (`T8Prod`). Reste hors preuve : `Asmexpand.ml`, qui produit ces instructions (T7 ; `t8-validate.sh` contrôle sur les deux binaires qu'elles sont celles de l'Asm dumpé), `Pfreeframe` (jamais exécuté : `main` ne rend pas la main), le placement de la pile du producteur dans la simulation (`0x6000 - 16`), choix du fichier non relié explicitement à celui du noyau.
- **Chaque nouveau programme demande son contrôle** : aucune ABI générale n'est prouvée.
- La version annoncée par `ccomp` est 3.17 alors que `setup-compcert.sh` épingle le tag v3.18. L'assembleur, l'éditeur de liens et `Asmexpand.ml` sont T7. La licence de CompCert reste non commerciale dans sa version libre.

## 4. Rejouer

```bash
scripts/build-user.sh            # CompCert -fno-fpu, gardes F/D, gp/tp, fanions ELF
scripts/test-guards-fp.sh        # auto-test des gardes, sans CompCert (aussi dans la CI légère)
scripts/check-abi-ident.sh       # mêmes binaires en ilp32 et ilp32d, même assembleur avec -fno-fpu
scripts/t9-sondes.sh             # observations de CompCert contre gcc ilp32
scripts/check-progs.sh           # mots Coq = binaire
scripts/abi-compcert.sh          # AbiCompCert.v contre les définitions de CompCert
```

`KernelAbi.v` est compilé avec `proofs/priv` par `scripts/j0-build.sh` (liste de `scripts/mk-priv-bridge.sh`) ; ses axiomes sont relevés par `scripts/kernel-build.sh`.

## 5. Ce qui reste ouvert pour T9

1. **L'instance de `Events.external_functions_sem`** pour `sys_send`, `sys_recv`, `sys_yield` : un `Parameter` de CompCert fourni à l'extraction seulement. Les énoncés l'assument par hypothèse (`external_call` à mémoire inchangée, résultat `Vundef` pour `sys_send`/`sys_yield`, `Vint` de la valeur reçue pour `sys_recv`).
2. **Le lien entre les événements de CompCert et les messages du noyau** : la valeur `w` que l'`ecall` dépose dans `a1` est donnée par `Wspec` (`ecall_contract_img_event` : tête de la file de l'endpoint pour une réception, sinon `a1` inchangé), ce qui fournit l'`Hw` de `sim_ext_recv` ; reste à l'instance de `external_functions_sem` de `sys_recv` de rendre cette valeur, et la file contenant les messages de l'autre programme est la sémantique du noyau abstrait, non reliée aux événements de CompCert.
3. **Confinement, `Rz` et la composition** : `Hread` ne peut pas être déchargée telle quelle (`ecall_contract` quantifie sur toute mémoire de CompCert reliée à l'état réduit, y compris une qui place un bloc sur la mémoire du noyau) ; `ecall_contract_conf_img` la remplace par `Confined`, démontré pour les mémoires d'exécution du producteur et du consommateur (`confined_prod`, `confined_cons`, `T8Conf.v`) ; reste à restreindre de même le contrat de `T8Ext` pour que `stepsE` l'emploie. `Rz` est conservée par un pas pour les formes à écriture de registre, `lbu`, `sw`, `jal`, `jalr 0` et démontrée pour les états de départ `T8Prod.s0` et `T8Cons.s0` (`T8Rz.v`, `T8RzStep.v`) ; sa conservation le long des boucles jusqu'au premier `ecall` ne l'est pas. Le reste : `Hdom` est levée (la RAM utilisateur, le code et le rodata sont en mémoire dans les deux machines) et `Hcov` en partie ; `Hdiff` se réduit à `DiffInv`, démontré pour l'image et conservé d'un tour à l'autre, mais `Hread` (tout octet lu par CompCert est dans la pile de `p`, le code ou le rodata) et `Rz` ne sont déchargées pour aucun des deux programmes. La composition de l'exécution concrète de CompCert, du contrat du noyau et de la restriction à riscv-coq n'est pas énoncée de bout en bout (`T8End.v` liste ce qui ne s'emboîte pas : état réduit de la trappe, `Hread` pour `T8Prod.mD`, ordonnancement du chemin sans message).
4. **Plus de trois processus** : l'image et les énoncés sont à trois processus (`KImageStat.img_npn`).
5. **La branche du consommateur avec message**, qui écrit vers le port de sortie `0x1001200c` : adresse `Vint` pour CompCert, hors de ce que T8 relie ([t8-l5-port-de-sortie.md](t8-l5-port-de-sortie.md)).
6. **`Asmexpand.ml`, `TargetPrinter.ml`, GNU `as` et `ld`** (T7) : T8 contrôle leur résultat sur les deux binaires (`expand`, AST dumpé), il ne les prouve pas ; le dumper n'est pas vérifié non plus.
7. **`main` ne revient jamais** : la restauration des registres sauvegardés par l'appelé reste vide (`Pfreeframe` jamais exécuté).
8. **Le placement de la pile** de la simulation (producteur `0x6000 - 16`, consommateur `0x8000`) est un choix des fichiers, non relié explicitement à celui du noyau dans les énoncés concrets.
9. **L'ABI générale** : aucun énoncé sur plus de 8 arguments, `long long` ou structures au-delà des sondes de `scripts/t9-sondes.sh` ; chaque nouveau programme demande son contrôle.
10. **Les registres d'arguments par numéro** : `Kernel.decode` lit `a7`, `a0`, `a1` (indices 17, 10, 11) ; les signatures de `AbiCompCert` sont transcrites de `syscall.h`.
11. **Les valeurs autres que `Vint`, `Vptr`, `Vundef`** (flottants, `Vlong`) ne sont pas dans la relation d'états : sans objet pour ces programmes, où l'absence d'instruction flottante est contrôlée.

**Ce qui se prouve d'abord** (coût estimé, non mesuré) :

- Point 10 (registres par numéro) : `Kernel.decode` lit les indices 17, 10 et 11 du contexte, `rnum X17`, `rnum X10`, `rnum X11` valent ces nombres et `void_code`/`recv_code` écrivent `a7` et `a1` : l'accord est littéral ; un lemme qui le nomme, dans le contexte de `T8Kernel.v`, demande une demi-journée.
- Formes d'instruction de CompCert sans simulation (pertinent pour l'ABI générale, point 9) : l'extension M (`mul`, `mulh`, `mulhu`, `div`, `divu`, `rem`, `remu`), les chargements et rangements de 8 et 16 bits et le chargement 32 bits, `Ploadsymbol_high` ; `Pbtbl` n'est pas non plus validée. Les calculs, les décalages, les branchements conditionnels (`T8Link.v`) et les sauts `jr`/`jalr`/`tail` (`T8Forms.v`) le sont. Les chargements et rangements demandent d'étendre `mrel` aux octets de pointeurs (la restauration de `ra` relit un pointeur) : de l'ordre de la semaine ; l'extension M, de deux à trois jours (`Utility.highBits`, `Zmod.squot` contre `Int.mulhs`, `Int.divs`).
- Points 1 à 3 et 6 : de l'ordre de semaines chacun, voir le cadrage (étapes c et d).
- Points 4, 5, 7, 8 et 11 : sans énoncé à démontrer (hors périmètre, vide ou choix de fichier).
