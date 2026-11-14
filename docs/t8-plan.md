# T8 — plan de fin (2026-11-11)

**Français** · [English](t8-plan.en.md)

État : [t8-compcert-riscv-coq-cadrage.md](t8-compcert-riscv-coq-cadrage.md) (validation de traduction, simulation de toutes les formes d'instruction des deux programmes, composition `sim_run`, appels externes contre l'`ecall` relativement à `ecall_contract`). Branche `t8-compcert-riscv-coq`, rejeu : `scripts/t8-validate.sh`.

## Lots

| Lot | Contenu | Dépend de | Branche | Fini quand | Estimation |
|---|---|---|---|---|---|
| L1 | étape externe dans `run_ok` (fait : `T8Run2.v`, `sim_runx`) ; instancier sur une exécution concrète du producteur — **fait jusqu'au retour du premier `sys_send`** (`T8Prod.v`, `producer_run_sim`, branche `t8-concrete-run` : genv, mémoire de `Genv.init_mem`, image du binaire, `sp = 0x6000`, opérandes démontrés sur les valeurs réelles) ; producteur : tous les tours de boucle (`producer_run_loop`), octets des routines `sys_*` décodés contre `void_code`/`recv_code` ; consommateur : chemin sans message jusqu'au retour de `sys_yield` (`T8Cons.v`, `consumer_run_sim`) ; consommateur : tous les tours du chemin sans message (`consumer_run_loop`, qui suppose une file vide à chaque réception) ; formes sans simulation : `mul*`/`div*`/`rem*`, `lb`/`lh`/`lhu`/`lw`, `sb`/`sh`, `Ploadsymbol_high`, `Pbtbl` ; reste : la branche avec message (écriture vers le port, décision L5) | — | `t8-compcert-riscv-coq` | `producer_run_sim` jusqu'au retour du premier appel : fait ; programmes entiers : ouvert | reste 1 à 2 semaines |
| L2 | `ecall_contract` depuis les théorèmes du noyau (`KernelUSys`, `ctxs_trap`, isolation C4) — **fait pour l'image, deux processus** (`T8KernelSp.v` : `ecall_contract_img`, sans `Hsp` ni `Hmem`, sans modifier les preuves du noyau) ; `Hdom` levée ; restent `Hread` (octets lus par CompCert dans la pile de `p` et le code/rodata, sur le programme), (`Dyn` et `Hdiff` sont déchargées pour le premier état utilisateur de l'image, `ecall_exec_boot` ; non reliées à l état de départ des exécutions concrètes de `T8Prod`/`T8Cons`), le lien de `w` au message de l'autre processus, plus de deux processus | L3 | `t8-compcert-riscv-coq` | `ecall_contract_from_kernel` sans `Hsp` ni `Hmem` — **fait** | fait ; reste 1 à 2 semaines |
| L3 | l'interprétation réduite (`ia`, `step`) est une restriction de celle de MinimalMMIO / PrivPlatform (`run1`) pour les registres, le `pc`, la mémoire et `translate` — **fait** (`T8Real.v`, sans axiome) ; réciproque `step` ⇒ `stepG` faite pour les dix formes ; reste à refaire par calcul, pour la monade à métriques, les lemmes par forme (`stepG_*`, `leak_*`, 1 jour) ; le programme de fuite ne lisant que des registres est prouvé pour les dix formes ; `run1_restriction` (cycle complet) est fait | — | `t8-compcert-riscv-coq` | `step` ⇔ `run1` forme par forme | 1 à 2 semaines |
| L4 | AST de CompCert au lieu du texte `.s` : `-sdump` (`AsmToJSON.ml` est vide) rendu réel par un patch appliqué par `scripts/setup-compcert.sh` ; le générateur lit l'AST — **fait** (aucune différence avec l'imprimeur sur les deux programmes) ; le dumper reste non vérifié | CompCert construit | `t8-compcert-riscv-coq` | — | fait |
| L5 | port de sortie `0x1001200c` (sans sens dans CompCert) — **décidé le 2026-11-12 (propriétaire du projet) : option A, le port reste hors du périmètre de T8**, écart consigné dans `tcb.md`. Analyse des deux options conservée dans [t8-l5-port-de-sortie.md](t8-l5-port-de-sortie.md) (B = symbole volatile : change le binaire du consommateur, non retenue) ; piste notée pour plus tard, non lancée : lire l'Asm avant `Asmexpand` (`Pbuiltin EF_vstore`) pour couvrir l'écriture volatile ; `sw_vint_stuck` (`T8Cons.v`) démontre que l'écriture par adresse entière est bloquée dans `Asm.exec_instr` | — | — | décision écrite | fait |
| L6 | clôture : fusion des branches, `tcb.md` et README, rejeu en clone neuf | L1 à L4 | `t8-compcert-riscv-coq` | `Print Assumptions` relevés, `check-docs.py` vert, tag | fait sur d7e24fc (voir ci-dessous) ; reste à rejouer la tête finale après les derniers lots |

## Organisation

- Session « noyau » : L3 puis L2 (même construction du noyau, une seule à la fois sur la mémoire de WSL).
- Session « AST » : L4 (construction de CompCert seulement).
- Session principale : L1, L5 (décision), L6.
- Chaque session travaille dans son propre clone WSL (`~/risc-v-t8-<lot>`), sur sa branche issue de `t8-compcert-riscv-coq`, ne modifie pas les clones des autres sessions (`~/risc-v-fresh*` en lecture seule), pousse sa branche seulement. Les fichiers partagés (`T8Sim.v`, `T8Ext.v`, `scripts/t8-validate.sh`) ne changent que par ajout, signalé dans le message de commit ; la fusion est faite par la session principale.
- `scripts/t8-validate.sh` reste vert à chaque commit ; chaque lot met à jour `tcb-journal.md` (et sa version anglaise) pour ce qu'il établit et ce qu'il laisse.
- Notes de passation : un fichier par lot dans le dossier de notes partagé.

## Rejeu depuis un clone neuf (branche `t8-concrete-run`, 0f9ccd8, 2026-11-12)

Vérifié : `git clone -b t8-concrete-run`, puis `CCDIR=~/compcert-ast OUT=~/t8-run-fresh-out KB=~/final-main3-kb bash scripts/t8-validate.sh ~/final-main3/deps/bedrock2` → code 0, aucun axiome inattendu (T8Prod, T8Cons, T8Sem compris). Prérequis exacts :

- switch opam `riscv-verified` (`env/versions.env`, Rocq 9.2) ;
- CompCert 3.17 construit avec le patch de l'AST (`scripts/setup-compcert.sh`, `patches/compcert/0001-riscv-asmtojson.patch`), dossier donné par `CCDIR` (ici `~/compcert-ast`, qui contient `lib`, `common`, `riscV`, `backend`, `flocq` compilés) ;
- bedrock2 construit par `scripts/j0-build.sh` (`deps/coqutil`, `deps/riscv-coq`, `processor`, `compiler`, `LiveVerif`, `deps/kami`), dossier passé en argument (ici `~/final-main3/deps/bedrock2`) ;
- pour T8Kernel : les `.vo` du noyau construits par `scripts/kernel-build.sh` dans le MÊME univers que ce bedrock2 (`KB`, ici `~/final-main3-kb`, doit contenir `KChain9.vo`) ; sans `KB`, T8Kernel n'est pas compilé et le script le dit ;
- binutils `riscv64-unknown-elf`, `python3`, WSL avec au moins 8 Go libres (les compilations de T8Prod et T8Cons sont brèves, celles du noyau non).

## L1, seconde moitié : exécution concrète des deux programmes — état (branche `t8-concrete-run`, 2026-11-12)

**Prouvé** (`T8Prod.v`, `T8Cons.v`, `T8Sem.v`, `T8Cons.sw_vint_stuck`) :
- producteur : depuis l'entrée de `main`, pour tout nombre `k` de tours de boucle, `producer_run_loop` conclut une exécution `runx_ok` de `Asm.exec_instr` (état d'arrivée `S'`, mémoire `mD`) et la simulation de riscv-coq sous `srel`/`mrel` ; `producer_run_sim` et `producer_run_sim2` en sont les deux premières étapes (12 et 20 pas) ;
- consommateur : `consumer_run_loop`, même énoncé pour le chemin « aucun message » (`sys_recv` rend `0xFFFFFFFF`, le branchement est pris), pour tout `k` ; `consumer_run_sim` en est le premier tour (11 pas) ;
- octets des routines `sys_*` décodés contre `void_code` / `recv_code` ; `sys_sem` satisfait `extcall_properties` ; sous `external_functions_sem = sys_sem`, `producer_run_loop_sys` et `consumer_run_loop_sys` n'ont plus d'hypothèse `external_call` ;
- le `sw` du chemin « message reçu » (adresse entière vers le port `0x1001200c`) est bloquant dans `Asm.exec_instr` : `sw_vint_stuck`.

**Boucles sur le contrat confiné** (`T8ProdInv.v`, `T8ConsInv.v`, `T8SemC.v`, ajoutés 2026-11-13) :
- `T8ProdInv.InvP` / `T8ConsInv.InvC` : `Vinv` de la mémoire et, selon le compteur de programme, le numéro du prochain bloc (5 puis 6 pour le producteur, 4 puis 5 pour le consommateur ; `ra` dans `main` à un indice non nul) ; pour le consommateur, `X11` entier aux indices 9 à 11 ;
- `Hinv_prod` (22 instructions de `code_main`) et `Hinv_cons` (15 instructions) : l'invariant est conservé par chaque pas `Next` de `exec_instr` ; `inv_ret` : il est conservé par les deux étapes externes. Le `sw` de l'indice 11 du consommateur n'a aucun pas `Next` (adresse entière) : le cas est vide ;
- `producer_run_loop_sys_c` et `consumer_run_loop_sys_c` : mêmes exécutions que `*_loop_sys`, mais reliées à riscv-coq par `T8ExtConf.sim_runx_c` ; les segments (`stepsSegsC`) portent la mémoire de CompCert à leur point, et chaque mémoire est `Confined` pour la région du processus (`OwnSt cfgP0`/`cfgP1` ∪ `CodeReg`), par `confined_prod`/`confined_cons`.

**Hypothèses restantes** (énoncées, non démontrées dans ces fichiers) :
- l'état de départ est « `main` appelée par un appelant » (`sp` et `ra` choisis dans des blocs de l'appelant), pas `Asm.initial_state` ; `Archi.ptr64 = false` ;
- `external_functions_sem = sys_sem` (`Parameter` de CompCert, instanciation à l'extraction) ;
- le comportement de l'`ecall` de riscv-coq (`wf`) est donné par segment et relié à `ecall_contract` par le lot L2 (`t8-kernel-link`), pas ici ;
- la trace de `sys_send` est vide et les événements de CompCert ne sont pas reliés aux messages du noyau.

**Hors périmètre, décision du propriétaire (option A de L5)** : la branche « message reçu » du consommateur (écriture vers le port) n'a pas d'exécution CompCert ; l'option B (port déclaré volatile, binaire du consommateur modifié) n'est pas faite.

**Prérequis de rejeu** : `scripts/t8-validate.sh` exige un CompCert construit avec le patch du dumper étendu (`patches/compcert/`, constructeurs `Psw_a`, `Plw`…) ; un CompCert construit avec l'ancien patch donne un AST différent et fait échouer `T8Prod.v`.

## Rejeu en clone neuf de la tête fusionnée (d7e24fc, 2026-11-12)

`B=~/final-main3/deps/bedrock2 KB=~/final-main3-kb CCDIR=~/compcert-dump scripts/t8-rejeu-neuf.sh t8-compcert-riscv-coq` : code 0, 23 min, 423 théorèmes, 6 contre-épreuves refusées, couverture du dumper et programmes de test compris ; journaux dans `rejeu.log`, `axiomes.txt`, `resume.md` du dossier de travail. Axiomes distincts relevés : `Archi.ptr64`, `Asm.high_half`/`low_half`, `Events.external_functions_sem`, `inline_assembly_sem` (Parameters de CompCert), `classic`, `sig_not_dec`, `sig_forall_dec`, `functional_extensionality_dep`, `propositional_extensionality` ; aucun `Admitted`.

Prérequis ajouté : `CCDIR` doit être construit avec `patches/compcert/0001-riscv-asmtojson.patch` de la révision rejouée. Un CompCert construit avec un patch plus ancien (un seul `Psw_a` dans `AsmToJSON.ml`) produit `Psw` au lieu de `Psw_a` et `T8Prod.v` échoue.

## Suite de L1 : chargements de mot (`lw`) et sous-mot — plan (2026-11-12)

Les fonctions compilées par `ccomp -O1` rechargent `ra` par `lw` : tant que `lw` n'est pas simulé, aucun programme réel hors les deux programmes utilisateur n'entre dans la validation (`scripts/t8-forms-census.sh`). Étapes, dans l'ordre :
1. `mrel` : ajouter la clause des mots 32 bits qui sont des pointeurs (`Mem.load Mint32 m b o = Some (Vptr bv ov)` ⇒ le mot plat à `addr b o` vaut `addr bv ov`) ; la redémontrer dans `sim_sw`, `sim_sw_ptr`, `sim_sw_undef`, `sim_allocframe`, `sim_add_ptr` et dans les preuves de `T8Prod.v` / `T8Cons.v` qui construisent `mrel0` et `mrel` après chaque rangement ;
2. `T8Sim.ia` : cas `LoadWord` (quatre octets plats, petit-boutiste) ; `T8Real.v` : `Grd`, `prim_loadword` (sur le modèle de `prim_storeword`), garde PMP de taille 4, `stepG_lw`, `leak_lw` ;
3. `T8Mem.sim_lw` (résultat `Vint` par les octets de `mrel`, résultat `Vptr` par la nouvelle clause), `memops_ok`, `sim_instr_all` ; `lh`, `lhu`, `lb` puis `sb`, `sh` sur le même schéma ;
4. extension M (`mul`, `mulh*`, `div*`, `rem*`) ;
5. mettre un des programmes de `tests/t8/` dans la validation, avec ses contre-épreuves (retournement de chaque bit du code).
Rien de ceci n'est fait ; `expand`, `isize` et le générateur de ces formes viennent de la branche `t8-dumper`.

## Rejeu en clone neuf de la tête fusionnée (10b17d8, 2026-11-13)

Même commande que ci-dessus, sur `t8-compcert-riscv-coq` après la fusion de `t8-kernel-link` (`T8Rz`, `T8RzStep`, `T8Conf`), `t8-concrete-run` et `t8-dumper` : code 0, 34 min de calcul, 423 théorèmes de validation de traduction, mêmes axiomes distincts. Ne sont pas couverts : les commits des branches de lot postérieurs (`consumer_msg_prefix`, formes mémoire et M, contrat confiné branché sur `stepsE`).

## Rejeu en clone neuf de la tête ecaaa06 (2026-11-13)

`scripts/t8-rejeu-neuf.sh` via `~/bl.sh 8`, `CCDIR=~/compcert-dump` : code 0, 445 théorèmes, 518 relevés d'axiomes ; axiomes distincts inchangés. `T8ExtConf`, `T8Conf` et `T8ConfRun` sont compilés et relevés. Reste : `Rz` le long des segments (`T8RzRun`), preuve d'`EcallLink`, théorème de bout en bout, formes mémoire et M.

## Reste avant la relecture en vue de `main` (2026-11-13)

Déjà établi et rejoué en clone neuf (344ad62) : validation de traduction (AST dumpé = octets), simulation par instruction des formes des deux programmes, composition `sim_run`/`sim_runx`, restriction de l'interprétation réelle (L3), contrat du noyau (L2, confiné : `ecall_contract_conf_img`), contrat par mémoire `ecall_contract_at` et `sim_runx_c` (`T8ExtConf.v`), `Confined` sous `Vinv` (`T8Conf`, `T8ConfRun`), exécutions concrètes (L1), décision L5 = A.

À faire (preuves) :
1. Fait (2026-11-13, `t8-concrete-run`) : boucles de L1 sur `sim_runx_c` — `T8ProdInv.v`, `T8ConsInv.v` (invariants `InvP`/`InvC`, conservation le long de `runx_ok`), `T8SemC.v` (`producer_run_loop_sys_c`, `consumer_run_loop_sys_c`, mémoires `Confined`).
2. `Rz` le long des segments (`T8RzRun.v`, `Rz_stepsEc`) — `t8-kernel-link`.
3. Démonstration d'`EcallLink` (`T8End.v`) : l'état réduit atteint par `sim_runx_c` au point d'un `ecall` est en relation avec la machine de la trappe — `t8-kernel-link`.
4. Théorème de bout en bout composant L1 (`sim_runx_c`), L3 (`run_restriction`) et L2 (`ecall_end_to_end_conf`), hypothèses explicites et relevé d'axiomes — `t8-kernel-link`.
5. Formes sans simulation : `mul*`/`div*`/`rem*`, `lb`/`lh`/`lhu`/`lw`, `sb`/`sh`, `Ploadsymbol_high` ; `Pbtbl` non validée — `t8-concrete-run` (`T8Link`, `T8Step`, `T8Mem`) et `t8-ast-dump` (`T8Forms.v`).

Hors périmètre ou hypothèses qui demeurent (à dire dans `tcb.md`) : port de sortie `0x1001200c` (option A ; `consumer_msg_prefix` s'arrête au `sw`) ; correspondance des événements CompCert et des messages du noyau, non commencée ; dumper `AsmToJSON`, `Asmexpand` extrait, imprimeur, `as`/`ld` non vérifiés ; `external_functions_sem = sys_sem` (Parameter), `Archi.ptr64 = false`, état de départ `sp = 0x6000`, `ra = 0x200c` différent d'`Asm.initial_state` ; deux processus.

À faire (clôture) : rejeu en clone neuf de la tête finale (`~/bl.sh 8 scripts/t8-rejeu-neuf.sh`, `CCDIR` construit avec le patch courant) ; `tcb.md` et README alignés sur les énoncés ; fusion de `main` dans la branche avant la fusion finale (les branches ne sont pas rebasées dessus) ; tag.

Compléments à la liste (relecture indépendante, 2026-11-13) :
6. Lien entre l'image du noyau et les binaires de `T8Prod`/`T8Cons` : `Dyn`/`Hdiff` sont déchargées au premier état utilisateur de l'image, sans lien avec les binaires compilés (`T8End`, point (a)) — `t8-kernel-link`.
7. Enchaînement de plusieurs `ecall` : suivre `Hdiff` et les files `qs` d'une ronde à l'autre (`T8End`, point 7) ; le théorème de bout en bout (4) ne s'énonce pas pour des boucles sans lui — `t8-kernel-link`.
8. Hypothèse d'ordonnancement « file vide à chaque réception » (`consumer_run_loop`, `T8End` point 5), à lister avec les hypothèses qui demeurent.

## État au 2026-11-13 (soir)

Faits : `T8RzSeg.v` (`StepRz` de chaque forme de `expand`), `T8RzRun2.v` (`sim_runx_cz` : `Rz` à chaque `ecall` des segments). `EcallLink` n'est pas démontrée ; ce qui lui manque, chiffré par `t8-kernel-link` : (a) `Rm DomU s0 m0` entre l'état réduit de départ de `T8Prod`/`T8Cons` et le premier état utilisateur de l'image (octets de l'image contre `T8Producer.img`, `sp = 0x6000`) ; (b) `run1_restriction` instruction par instruction le long du segment ; (c) déterminisme de la machine réelle sans MMIO pour identifier `m` de `ecall_exec_img` ; (d) `Dyn` relié à l'état de départ concret. Le bout en bout en dépend ; travail de plusieurs jours.

Lot (a) d'`EcallLink`, avancement : `T8LinkStart.v` (octets des deux binaires = RAM de l'image du noyau, sans axiome), `T8LinkCrt0.v` (le crt0 `auipc ; addi ; jal` mène de `pc` = base à `pc`, `ra`, `sp` de `T8Prod.s0` / `T8Cons.s0`), `T8LinkStart2.v` (`prod_start`, `cons_start` : après le crt0, `srel` et `mrel` de l'exécution de `main` tiennent pour tout état réduit de `pc` = base et aux octets du binaire). Reste du lot (a) : `Rm DomU s m0` pour le premier état utilisateur de la machine réelle (registres de `m0`, octets du binaire dans sa mémoire), qui dépend de `Dyn` (lot d) ; le premier état utilisateur n'est pas `mach_img` (état de démarrage à `pc` = 0).

## Rejeu de la tête 345b300 (2026-11-13, soir)

`scripts/t8-validate.sh` via `~/bl.sh 3`, `CCDIR=~/compcert-dump`, `KB=~/final-main3-kb` : code 0 ; 449 théorèmes de la chaîne de validation, 155 relevés d'axiomes pour T8Real/T8Kernel et les liens (`T8RzSeg`, `T8RzRun2`, `T8LinkStart` à `T8LinkStart3`) ; les axiomes distincts sont inchangés. Sont ensuite ajoutés au script, sans rejeu encore : `T8LinkStart4` (`prod_link_dyn`, `cons_link_dyn`) et `T8LinkStart5` (`first_user_prod_link` : le premier état utilisateur de l'image après `boot.s` donne les relations de départ du producteur). Lot (a) et lot (d) pour le premier état : faits. Restent : (b) l'invariant de code et `run1_restriction` le long du segment, (c) le déterminisme, le départ du consommateur après changement de contexte, l'enchaînement des rondes.

## Lot (b) d'`EcallLink` : découpage (2026-11-13, nuit)

`interpret_action` de MinimalMMIO est une fonction (post appliquée une fois, `fail` pour l'échec) : le déterminisme (c) se réduit à lire `mcomp_sat` sur cette fonction, sans nouveau lemme sur les six primitives. Le travail de (b) est : (b1) `interp_X` : pour chacune des six primitives, `getXAddrs` est conservé, sauf pour `StoreWord` où il devient `invalidateWrittenXAddrs 4 x` ; (b2) `run_restriction_X` : la même induction que `run_restriction` avec la conservation de `CodeX` (toute adresse de code reste exécutable) ; (b3) la garde de store plus forte que `Dom` : l'adresse écrite n'est pas dans `CodeReg` (`DomU` contient `CodeReg`) ; elle vient de `Confined` et de `valid_pointer` côté CompCert, c'est le point difficile ; (b4) `run1_restriction_code` puis le segment par récurrence, de `reduce m` (T8LinkStart3/4/5) jusqu'à l'`ecall`. `invalidate_keep` (`T8LinkSeg.v`) couvre l'arithmétique de (b1) pour le store.

## Rejeu de la tête ab5e594 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`, `CCDIR=~/compcert-dump`, `KB=~/final-main3-kb` : validation de traduction OK ; 449 théorèmes de la chaîne, 166 relevés d'axiomes (T8Real, T8Kernel et les liens : `T8LinkStart` à `T8LinkStart5`, `T8ProdInv`, `T8ConsInv`, `T8SemC`) ; aucun axiome nouveau. Non couverts : `T8LinkDet`, `T8LinkDetM`, `T8ConfW`.

## Rejeu de la tête 84ac6ef (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3` : validation de traduction OK ; 449 théorèmes de la chaîne, 171 relevés d'axiomes (`T8LinkSeg` compris) ; aucun axiome nouveau. Depuis : `T8LinkSegG`, `T8StoreOther`, `T8ConfW`, `T8ProdInvW`, `T8ConsInvW`, `T8LinkDet`/`M`/`R` et `T8LinkW` ont été ajoutés au script (validations des sous-sessions en code 0 sur leurs états, rejeu de la tête fusionnée en file). Lot (b) : `CodeX CB`, `run1_restriction_code`, `stepGS`/`leakS` (31 formes), `store_wr` et `ownst_not_code` (les écritures de CompCert sont dans la pile, hors du code) sont démontrés ; reste le segment par récurrence, puis le pont vers la machine privilégiée (`T8LinkPriv`).

## Rejeu de la tête f84adc8 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3` : validation de traduction OK ; 449 théorèmes de la chaîne, 216 relevés d'axiomes pour T8Real/T8Kernel et les liens (dont `T8LinkSeg`, `T8LinkSegG`, `T8StoreOther`, `T8ConfW`, `T8ProdInvW`, `T8ConsInvW`, `T8LinkDet`/`M`/`R`, `T8LinkW`) ; aucun axiome nouveau. Non couverts : `T8SemCW`, `T8LinkPriv`.

## Rejeu de la tête 9bfc9e1 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3` : validation de traduction OK ; 449 théorèmes de la chaîne, 226 relevés d'axiomes (T8Real, T8Kernel et les liens, dont `T8SemCW` et `T8LinkPriv` à `T8LinkPriv5`) ; aucun axiome nouveau. Depuis : `T8LinkPrivG`/`G2` (`stepGP`/`leakP`, 31 formes), `T8LinkPriv6` (`xs_runN_unique`), `T8PmpStack` (`pmp_gate_stack`), `T8LinkSegProd` (`segment_crt0`) sont ajoutés au script ; rejeu de la tête en file. Reste pour `EcallLink` : la conservation du code sur la machine privilégiée (`Hcons`, t8-kernel-link), la version sans stores de `det_run1_priv` (`Hcode` du crt0), puis l'assemblage du segment de `main` et l'enchaînement des rondes.

## Rejeu de la tête 8431f26 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3` : validation de traduction OK ; 449 théorèmes de la chaîne, 295 relevés d'axiomes (T8Real, T8Kernel et les liens, dont `T8LinkPrivG`/`G2`, `T8LinkPriv6`, `T8PmpStack`, `T8LinkSegProd`) ; aucun axiome nouveau. Depuis : `T8LinkPriv7`/`8` (pas sans écriture : `same_base`), `T8LinkSegProd2` (`segment_crt0_free`) ; rejeu de la tête en file. `segment_crt0_free` : le crt0 sur la machine privilégiée sans invariant, hypothèses = faits sur la machine initiale (mots décodés, `load_Z`, `isXAddr4`, garde fetch) ; reste à les dériver de `UEnv` (`prod_crt0_priv`).

## Rejeu de la tête 29ef2d8 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3` : validation de traduction OK ; 449 théorèmes de la chaîne, 303 relevés d'axiomes (dont `T8LinkPriv7`/`8`, `T8LinkSegProd2` : `segment_crt0_free`) ; aucun axiome nouveau. Depuis : `T8LinkSegProd3`/`4` (`prod_crt0_priv`), `T8LinkSegCons` (`cons_crt0_priv`), `T8LinkSegMain`/`2`/`3` (chemin d'entrée de `main` : `main_path_prod`, `code_inv`, gardes PMP du `Lbu`, `uenv_prod_fetch`) ; rejeu de la tête en file. Reste : `store_cons` (les trois `sw` du prologue conservent `code_inv`), `Hcons` générique pour les boucles (t8-kernel-link), puis l'assemblage d'`EcallLink`.

## Ce qui sépare l'état actuel d'`EcallLink` démontrée (2026-11-14)

Acquis : départ (`T8LinkStart1`–`5`, `first_user_prod_link`), crt0 sur la machine privilégiée sans invariant (`prod_crt0_priv`, `cons_crt0_priv`), pas déterministes (`T8LinkDet*`, `T8LinkPriv*`, `xs_runN_unique`), formes `stepGP`/`leakP`, gardes PMP du code et de la pile, `WConfined`/`NoWP`, `store_wr`, `Rz` le long des segments (`sim_runx_cz`), entrée de `main` (`main_path_prod`, `uenv_prod_fetch`).

Reste, dans l'ordre :
1. `store_cons` : les trois `sw` du prologue conservent `code_inv` (t8-concrete-run, en cours) ; version générique `interpret_priv_X` (`Hcons`) pour les boucles (t8-kernel-link).
2. `segment_main_prod` : `xs_runN_unique` instancié sur les 13 pas de `main` jusqu'au premier `ecall`, avec les hypothèses `CodeAtP` / gardes dérivées de `UEnv`.
3. Identification de l'état réduit : celui de la simulation CompCert (`sim_runx_cz`, par `T8Sim.step`) est celui du segment privilégié (`T8Sim.step` est une fonction : lemme d'unicité à écrire).
4. Lien `runsTo XS` ↔ exécution déterministe : la machine de trappe quantifiée par `ecall_exec_img` est celle atteinte après le segment (le pas de l'`ecall` lui-même est la trappe) ; lemme à écrire.
5. `EcallLink s m` : `Rm DomU s m` (point 3 et `Rpm`) et `Rz s` (`sim_runx_cz`), pour la machine `m` de la trappe ; puis `EcallLink s' m2` après la reprise (`Dyn` de la ronde suivante).
6. Départ du consommateur après changement de contexte et enchaînement des rondes (`NextRound`, `Hdiff`, files `qs`).
7. Théorème de bout en bout : composer `sim_runx_cz`, `ecall_end_to_end_at`, `EcallLink` ; relevé d'axiomes ; `tcb.md` mis à jour (l'hypothèse nommée `EcallLink` disparaît pour le premier `ecall`, reste pour les suivants tant que 6 n'est pas fait).

## Rejeu de la tête cc21aee (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3` : validation de traduction OK ; 449 théorèmes de la chaîne, 318 relevés d'axiomes (dont `T8LinkSegProd3`/`4`, `T8LinkSegCons`, `T8LinkSegMain`/`2`/`3`) ; aucun axiome nouveau. Depuis : `T8StepUniq`, `T8RunsToDet` (`runsTo_det_exact`/`_next`), `T8LinkPriv9` (`det_run1_priv_sw`), `T8LinkPriv10` (`xs_runN_unique_s`, `detsteps_runN`), `T8LinkSegMain4`/`5` (`code_inv_sw`) : pas encore tous dans le script ; rejeu de la tête à lancer après leur branchement. Identification de la machine de trappe : `phaseS` donne l'état `t` après l'entrée de trappe et `TrapState h0 u t` ; `T8TrapUniq` (en cours) en tire `m ≈ u`. Point de vigilance : `T8Sim.adv` met `npc = pc` alors que la machine réelle a `nextPc = pc + 4` au début d'un cycle ; `EcallLink` doit sans doute s'énoncer sur `start s`.

## Rejeu de la tête 80fb1af (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3` : validation de traduction OK ; 449 théorèmes de la chaîne, 329 relevés d'axiomes (dont `T8StepUniq`, `T8RunsToDet`, `T8TrapUniq`, `T8EcallLinkAsm`, `EcallLink` sur `start s`) ; aucun axiome nouveau. Depuis : `T8TrapEntry`, `T8EcallStep`, `T8LinkPriv9`–`11`, `T8LinkSegMain4`–`7` ; rejeu de la tête en file.

## `ecall_link_prod` (T8EcallLinkFinal.v) et la suite (2026-11-14)

`ecall_link_prod` démontre, pour le premier `ecall` du producteur : si le segment utilisateur est une exécution déterministe de `n` pas de la machine privilégiée (`DetSteps XS n mp u`, tous les états avant `u` en mode User, `Rpm DomU (of_hw h0) User (start s) u`), si l'instruction au `pc` de `u` est un `ecall` exécutable (`ufetchable`, `pc` aligné), si `UT mp Q` avec `Q` vraie seulement en mode Machine et donnant une machine de trappe `m` (`TrapState`, alignement, `nextPc = pc + 4`) — hypothèses qui viennent de la conclusion de `phaseS` —, et si `Rz s`, alors il existe `t`, `m` avec `Q t`, `TrapState h0 m t` et `EcallLink s m` (`Rm DomU (start s) m ∧ Rz s`). Les trois hypothèses sur `Q` se lisent dans `phaseS` ; l'hypothèse du segment vient de `segment_main_prod` (en cours : les trois `sw`, puis l'assemblage) ; `Rz s` vient de `sim_runx_cz`.

Lemmes qui restent après le premier `ecall` :
- A1 `ecall_resume_prod` : à partir de la machine de reprise `m2` de `ecall_exec_img`, construire `s'` avec `EcallLink s' m2` (par `reduce_Rm` sur `m2`, `npc` ajusté, `Rz`) et en tirer la prémisse de contrat de l'`ecall` de `stepsEc` (`ecall_contract_at`) pour cet `s'`.
- A2 `resume_code` : `code_inv` et `UEnv` à la reprise (`ExecOut` : mêmes octets du code ; `Dyn` de `NextRound`) pour enchaîner le segment suivant du producteur.
- B1 `kernel_switch_first_user` : extraire de la preuve d'`ecall_exec` (phase de l'autre processus) le premier état utilisateur du consommateur : `Dyn imgP (Wd 1) …`, `pc = 0x3000`, `UEnv`.
- B2 `segment_main_cons` : de 0x3018 au premier `ecall` (`sys_recv`), comme `segment_main_prod` ; B3 `ecall_link_cons`.
- C1 enchaînement des rondes : `NextRound`, `Hdiff` (`diff_inv_hdiff`), files `qs`, `AbsRun` conservés d'une ronde à l'autre ; C2 correspondance des événements CompCert et des messages du noyau (`Wspec`, `sys_recv`), non commencée.
- D théorème de bout en bout (point 7 de la liste précédente).

## Rejeu de la tête f174ba5 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3` : validation de traduction OK ; 449 théorèmes de la chaîne, 340 relevés d'axiomes (dont `T8TrapEntry`, `T8EcallStep`, `T8LinkPriv9`–`11`, `T8LinkSegMain4`–`7`) ; aucun axiome nouveau. Depuis : `T8EcallLinkFinal` (`ecall_link_prod`), `T8EcallResume` (`ecall_resume_prod`) ; rejeu de la tête en file.

## Rejeu de la tête 2371460 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3` : validation de traduction OK ; 449 théorèmes de la chaîne, 342 relevés d'axiomes (dont `T8EcallLinkAsm`, `T8EcallLinkFinal` : `ecall_link_prod`, `T8EcallResume` : `ecall_resume_prod`, `T8End` corrigé sur `start s`) ; aucun axiome nouveau. Depuis : `T8ResumeFacts`, `T8LinkSegMain8`–`11` (`segment_main_prod` : de `UEnv` à l'`ecall` de `sys_send` en 16 pas, `ModeChain User`, `code_inv`), `T8LinkSegModes`/`C` ; branchés au script, rejeu de la tête en file.
