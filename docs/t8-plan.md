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

## Suite de L1 : chargements de mot (`lw`) et sous-mot — plan (2026-11-12)

Les fonctions compilées par `ccomp -O1` rechargent `ra` par `lw` : tant que `lw` n'est pas simulé, aucun programme réel hors les deux programmes utilisateur n'entre dans la validation (`scripts/t8-forms-census.sh`). Étapes, dans l'ordre :
1. `mrel` : ajouter la clause des mots 32 bits qui sont des pointeurs (`Mem.load Mint32 m b o = Some (Vptr bv ov)` ⇒ le mot plat à `addr b o` vaut `addr bv ov`) ; la redémontrer dans `sim_sw`, `sim_sw_ptr`, `sim_sw_undef`, `sim_allocframe`, `sim_add_ptr` et dans les preuves de `T8Prod.v` / `T8Cons.v` qui construisent `mrel0` et `mrel` après chaque rangement ;
2. `T8Sim.ia` : cas `LoadWord` (quatre octets plats, petit-boutiste) ; `T8Real.v` : `Grd`, `prim_loadword` (sur le modèle de `prim_storeword`), garde PMP de taille 4, `stepG_lw`, `leak_lw` ;
3. `T8Mem.sim_lw` (résultat `Vint` par les octets de `mrel`, résultat `Vptr` par la nouvelle clause), `memops_ok`, `sim_instr_all` ; `lh`, `lhu`, `lb` puis `sb`, `sh` sur le même schéma ;
4. extension M (`mul`, `mulh*`, `div*`, `rem*`) ;
5. mettre un des programmes de `tests/t8/` dans la validation, avec ses contre-épreuves (retournement de chaque bit du code).
Rien de ceci n'est fait ; `expand`, `isize` et le générateur de ces formes viennent de la branche `t8-dumper`.

## Acquis pour `EcallLink` (2026-11-14)

`EcallLink s m := Rm DomU (start s) m ∧ Rz s` (`T8End.v` ; sur `start s` parce que `T8Sim.adv` laisse `npc = pc`).
- **Départ** (`T8LinkStart`–`T8LinkStart5`, `T8LinkCrt0`) : les octets des deux binaires sont ceux de la RAM de l'image ; le crt0 mène à `T8Prod.s0`/`T8Cons.s0` ; sous `UEnv`, `Rm DomU (reduce b) b`, `Rz` et `srel`/`mrel` de `main` ; `first_user_prod_link` depuis `boot.s`.
- **Exécution déterministe sur la machine privilégiée** : `T8StepUniq`, `T8RunsToDet` (`runsTo_det_exact`/`_next`), `T8LinkDet`/`M`/`R`, `T8LinkPriv`–`T8LinkPriv11` (`xs_runN_unique(_s)`, `detsteps_runN(_ustep)`), `stepGP`/`leakP` pour 31 formes (`T8LinkPrivG`/`G2`), gardes PMP (`T8PmpStack`, `T8LinkSegMain2`).
- **Segment du producteur** : `prod_crt0_priv` (crt0, trois pas), `main_prefix_prod`/`main_rest_prod`/`segment_main_prod` (`T8LinkSegMain4`–`11` : de `UEnv` à l'`ecall` de `sys_send` en 16 pas, `ModeChain User`, `code_inv`), `WConfined`/`NoWP` (`T8ConfW`, `T8ProdInvW`, `T8SemCW`) ; consommateur : `cons_crt0_priv` (`T8LinkSegCons`).
- **Trappe et reprise** : `ecall_step` (`T8EcallStep`), `trapstate_same` (`T8TrapUniq`), `trap_entry_phase` (`T8TrapEntry`), `ecall_link_trap` (`T8EcallLinkAsm`), `ecall_link_prod` (`T8EcallLinkFinal`, conditionnel : voir ci-dessous), `ecall_resume_prod` et `resume_facts` (`T8EcallResume`, `T8ResumeFacts`) ; `kernel_switch_first_user` (`T8KernelSp` : premier état utilisateur du consommateur, `pc = 0x3000`).

`ecall_link_prod` conclut `EcallLink s m` pour le premier `ecall` du producteur sous : un chemin déterministe de `n` pas de la machine privilégiée (états intermédiaires en mode User, `Rpm DomU (of_hw h0) User (start s) u`, `ecall` exécutable au `pc` de `u`, aligné), `UT mp Q` avec `Q` vraie seulement en mode Machine et donnant une machine de trappe `m` (`TrapState`, alignement, `nextPc = pc + 4`) — la conclusion de `phaseS` — et `Rz s` (`sim_runx_cz`).

## Reste (2026-11-14)

1. **Premier `ecall` du producteur — trois lemmes restants** : (i) FAIT : enveloppe de démarrage `T8EcallFirstProdBootEnv.ecall1_link_boot` (`boot_good2_w` → `UEnv_of_Dyn` → `phaseS` → `ecall1_link_core`), `T8EcallFirstProdBoot.Rm_of_trap` ; (ii) affaiblir `EcallLink` pour qu'il n'exige pas `nextPc m = pc m + 4` de la machine `m` d'`ecall_exec` (`Rm_of_trap` donne `Rm` avec `npc` de `m` ; l'alignement vient de `TrapSite`) et réécrire `ecall_end_to_end_conf`/`_at`, `ecall_resume_prod` en conséquence — `t8-kernel-link` ; (iii) `EcallLink s' m_exec` pour le `m` de `ecall_exec_boot` : `ecall1_link_boot` donne `Rm DomU (start s') mu` et le `m` de `QS` ; reste à brancher `Rm_of_trap` sur le nouvel `EcallLink`. Déjà fait : `segment_main_prod` (avec `Rz`), `ufetchable_ecall_prod`, `ecall1_link_core` (`EcallLink s' mu` pour la machine du site), `Rm_of_trap`.
2. **Consommateur** : `cons_start_priv` (`T8ConsStart.v` : `UEnv cfgP1`, `pc = 0x3000` depuis `kernel_switch_first_user`) — `t8-kernel-link` ; FAIT (`t8-concrete-run`) : `segment_main_cons` (`T8LinkConsC3`, de `0x3000` à l'`ecall` de `sys_recv` en `0x3064`, 11 pas, `ModeChain`, `Rz`), `ufetchable_ecall_cons`, `ecall1_link_core_cons` (`T8EcallFirstCons`) ; reste l'enveloppe de démarrage du consommateur, depuis `cons_start_priv` (`UEnv cfgP1`, `pc = 0x3000`).
3. **Après l'`ecall`** : brancher `ecall_resume_prod` et `resume_facts` sur la reprise de `stepsEc` ; `UEnv` à la reprise avec la configuration PMP de `h22` (`cfgP0`/`cfgP1` selon le processus).
4. **Rondes** : `NextRound`, `Hdiff` (`diff_inv_hdiff`), files `qs`, `AbsRun` conservés d'une ronde à l'autre ; correspondance des événements CompCert et des messages du noyau (`Wspec`, `sys_recv`), non commencée.
5. **Bout en bout** : composer `sim_runx_cz`, `ecall_end_to_end_at`, `EcallLink` ; relevé d'axiomes ; `tcb.md` à jour.
6. Formes sans simulation : `mul*`/`div*`/`rem*`, `lb`/`lh`/`lhu`/`lw`, `sb`/`sh`, `Ploadsymbol_high` ; `Pbtbl` non validée.

**Hypothèses qui demeurent** : le chemin « message reçu » du consommateur n'a pas de sémantique CompCert (`consumer_msg_prefix`, `sw_vint_stuck`) et chaque boucle du consommateur suppose une file vide à chaque réception ; port de sortie `0x1001200c` hors périmètre (option A) ; dumper `AsmToJSON`, `Asmexpand` extrait, imprimeur, `as`/`ld` non vérifiés ; `external_functions_sem = sys_sem` (Parameter), `Archi.ptr64 = false`, état de départ `sp = 0x6000`, `ra = 0x200c` différent d'`Asm.initial_state` ; deux processus.

**Clôture** : rejeu en clone neuf de la tête finale (`~/bl.sh 8 scripts/t8-rejeu-neuf.sh`, `CCDIR` construit avec le patch courant) ; `tcb.md` et README alignés ; fusion de `main` dans la branche avant la fusion finale ; tag.

## Prérequis de rejeu

`scripts/t8-validate.sh` : switch opam `riscv-verified` (`env/versions.env`, Rocq 9.2) ; CompCert 3.17 construit avec `patches/compcert/0001-riscv-asmtojson.patch` de la révision rejouée (`CCDIR`, ici `~/compcert-dump` ; après le patch, `make -f Makefile.extr depend` avant `make`, sinon `AsmToJSON` ne voit pas `Json`) ; bedrock2 construit par `scripts/j0-build.sh` (argument, ici `~/final-main3/deps/bedrock2`) ; `.vo` du noyau de `scripts/kernel-build.sh` dans le même univers (`KB`, doit contenir `KChain9.vo` ; ici `~/final-main3-kb`) ; binutils `riscv64-unknown-elf`, `python3`, 3 Go réservés par `~/bl.sh 3` (le rejeu complet dure environ une heure). Un CompCert construit avec un patch plus ancien produit `Psw` au lieu de `Psw_a` et fait échouer `T8Prod.v`. L'ordre des fichiers de la boucle de compilation du script suit les dépendances (`T8LinkSegModes` avant `T8LinkSegMain6`).

## Dernier rejeu

Tête `5412437` (second PC, `~/bl.sh 6`, `CCDIR=~/compcert-dump`, `KB=~/kb-pc2`) : validation de traduction OK, 449 théorèmes de la chaîne, 356 relevés d'axiomes (`T8ResumeFacts`, `T8LinkSegMain6`–`11`, `T8LinkSegModes`/`C`, `T8EcallResume`, `T8EcallLinkFinal` compris), aucun axiome nouveau. Les fichiers arrivés depuis (`T8LinkSegRz`, `T8LinkSegMain12`, `T8EcallFirstProd`, `T8EcallFirstProdBoot`, `T8LinkConsB`) ne sont pas encore couverts ; l'historique des rejeux est dans [tcb-journal.md](tcb-journal.md).

## Fusion de `main` (171e44d) : branche d'essai `t8-main-merge`

`main` a changé le noyau (`KChain8`–`10` génériques sur `UCon`, `ValsAt` renforcé, `KUCon`, `KTwoRun`, `proofs/priv/KernelUserNI`). La fusion est faite et poussée sur la branche **`t8-main-merge`** (d25f3f4 : conflits de `tcb.md`, du journal et des scripts résolus en gardant la version T8) ; `t8-compcert-riscv-coq` n'est pas touchée tant que `T8Kernel*` ne compile pas contre le noyau neuf. Calcul en cours sur le second PC (`~/t8mm.log` : `processor`, `kernel-build.sh`, puis `t8-validate.sh`, `KB=~/t8mm-kb`). Les sessions qui portent `T8Kernel*`, `T8KernelSp` ou `T8EcallLink*` sur le noyau neuf le font sur `t8-main-merge` (`git fetch origin t8-main-merge`) ; elles y reportent aussi les livraisons de `t8-compcert-riscv-coq`.
