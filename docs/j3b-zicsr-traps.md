# J3b — Option A : Zicsr, traps précis, timer, mode U et PMP

Décision de l'utilisateur le 2026-10-14 : « full focus sur A », repli possible sur B ou C ([ADR-0005](decisions/ADR-0005-isolation-apres-j3a.md)). Ce document est le plan de travail ; il est mis à jour à chaque étape.

## 1. Architecture de preuve retenue

Le théorème de bout en bout ne doit pas changer, et ne doit pas obliger à rejouer les preuves du compilateur bedrock2, qui parlent de la plateforme `MinimalMMIO` (état `RiscvMachine`, où toute primitive de CSR, de mode ou de fin de cycle anticipée est un échec).

**Deux théorèmes de raffinement, pas un.**

| | Énoncé | Sert à | Difficulté |
|---|---|---|---|
| **T-user** | Matériel étendu ⊑ `run1 RV32IM` sur `MinimalMMIO`, pour les programmes que la plateforme déclare sûrs | garder `end2end_lightbulb` : les nouvelles instructions y sont des cas contradictoires (comme `ecall` et CSR le sont aujourd'hui) | moyenne : il faut quand même que la chaîne `p4st ⊑ p3st ⊑ pdec ⊑ pinst` reste démontrable avec le nouvel état et les nouvelles règles |
| **T-priv** | Matériel étendu ⊑ `run1 RV32IM` sur la plateforme **privilégiée** (`PrivMachine`) | les théorèmes du noyau (J4+) : traps, CSR, mode, PMP | élevée : tous les cas nouveaux (CSR, `ecall`, `mret`, instruction illégale, interruption) |

**Plateforme privilégiée sans toucher à `RiscvMachine`** : `proofs/priv/PrivPlatform.v`. L'état `PrivMachine` enveloppe un `RiscvMachine` et ajoute le fichier de CSR (`CSRFile`) et le mode ; `interpret_priv` traite elle-même les primitives de CSR, de mode et la fin de cycle anticipée (= un trap) et **délègue toutes les autres** à `MinimalMMIO.interpret_action`. Le lemme d'enfouissement `interpret_embed_free` établit : si un calcul est sûr sur `MinimalMMIO`, il est sûr sur `PrivMachine` avec les mêmes postconditions. **Démontré le 2026-10-14**, `Closed under the global context`. C'est ce qui lève le premier critère d'abandon de l'ADR-0005 pour le côté compilateur : le théorème du compilateur se transporte à la plateforme privilégiée sans le rejouer.

## 2. Étapes (chacune livre matériel + preuve + tests)

- **A0 — cadrage (fait)** : lecture du pipeline et de la spécification ; plateforme privilégiée et lemme d'enfouissement.
- **A1 — Zicsr, mode M seul, sans trap** : état CSR dans le cœur (`mscratch`, `mtvec`, `mepc`, `mcause`, `mtval`, `mstatus` partiel) ; instructions `csrrw/csrrs/csrrc` et variantes immédiates exécutées à l'étage d'écriture (sérialisées, donc sans aléa entre elles) ; une CSR non prise en charge est un échec de la plateforme (donc exclue du théorème), le matériel fait ce qu'il veut. Preuves : T-user (cas contradictoires) puis T-priv pour ces instructions. Spécification : `getCSRField`/`setCSRField` de `PrivMachine`, correspondance champ ↔ bits de CSR à démontrer.
- **A2 — traps** : `ecall`, `ebreak`, instruction illégale ; entrée de trap (`mepc`, `mcause`, `mtval`, saut à `mtvec`) ; `mret`. Le trap est une redirection au point de validation, comme une mauvaise prédiction. Correction préalable de `raiseExceptionWithInfo` dans la spécification (les cinq écarts de `gap-analysis.md`) — à vérifier que cela ne casse pas le compilateur (il traite `EndCycleEarly` comme un échec et n'ouvre pas la définition).
- **A3 — timer et interruptions** : `mtime`/`mtimecmp` en MMIO, `mie`/`mip`, prise d'interruption entre deux instructions (la spécification `run1` doit tester une interruption en attente : à ajouter).
- **A4 — mode U et PMP** : mode dans le cœur, vérification d'accès par registres PMP, trap sur violation.

## 3. Risques connus

- **Quatre niveaux de raffinement** à étendre (`pinst`, `pdec`, `p3st`, `p4st`), chacun énumère ses règles par classe d'instruction ; `opType` a une valeur libre sur 2 bits pour une classe « système ». Invariants : `ProcThreeStInv.v` (897 lignes), `ProcDecInv.v` (404).
- **Illégalité** : aujourd'hui tout opcode inconnu est exécuté comme instruction « Nm » de résultat 0 ; pour trapper sur instruction illégale il faut un prédicat de validité d'instruction dans Kami, prouvé égal à celui de riscv-coq (`decode`).
- **Mémoire programme** copiée au démarrage : pas de chargement dynamique de processus (acceptable : noyau statique).
- **Fragilité des tactiques** de `KamiRiscvStep.v` (numéros de buts) : chaque ajout déplace des numéros.

## 4. Critères d'abandon (de l'ADR-0005)
(1) la spécification des traps ne se raccorde pas à la plateforme du compilateur sans rejouer ses preuves — **écarté pour l'instant par `interpret_embed_free`** ; (2) étendre le pipeline oblige à reprendre plus de la moitié de `ProcThreeStInv.v` sans schéma réutilisable ; (3) quatre semaines sans premier raffinement prouvé de Zicsr.

## 5. Conception de A1, issue de la lecture du pipeline (2026-10-14)

Lu ligne à ligne : `SC.v` (`pinst`), `ProcDec.v` (`pdec`), `ProcThreeStage.v` (`p3st`), `ProcFourStDec.v` (`p4st`), `KamiProc.v` (`p4mm`/`proc`). Constats :

1. **La chaîne est `p4mm ⊑ scmm ⊑ …`, et `p4st` ne diffère de `p3st` que par `fetchDecode`** (cache d'instructions + BTB). `executer` et `wb` sont **partagés** par `p3st` et `p4st` (`ProcFourStDec.v:125-135`). Tout ce qui est fait à l'étage d'écriture (`wb`) vaut pour les deux niveaux.
2. **Le pipeline connaît trois classes** (`opLd`, `opSt`, `opNm`, sur `Bit 2` : une valeur libre). Mais les invariants de `ProcThreeStInv.v` ne mentionnent `opNm` que sur 13 lignes sur 897 (grep), `ProcFDCorrect.v` sur 1 ligne de 203, `ProcDecSC.v` sur 2 de 367. Le critère d'abandon (2) n'est pas près d'être atteint **si on n'ajoute pas de classe**.
3. **Le prédicteur de pc est non déterministe** (`Nondet npc` dans `instFetch*`) et `commitPc` (dans `wb`) redirige quand le pc réel diffère du prédit. Un trap, un `mret` ou un `ecall` ne sont donc que des **sauts dont le pc réel est calculé au commit** : le mécanisme de mauvaise prédiction existe déjà.
4. **`wb` est en ordre** (une instruction à la fois, après le test d'époque ; `wrongEpoch` jette sans effet de bord). Un état écrit seulement par `wb` est donc **précis par construction** : les CSR lues au commit sont celles de toutes les instructions précédentes, jamais d'une instruction spéculée. `wb` possède déjà des registres propres (`stall`, `stalled`, `lastPc`).
5. **Côté pont vers riscv-coq** : `KamiRiscvStep.v:3264-3267` traite déjà « fence et CSR » comme un but **contradictoire** (le but 61 de `execNm`) ; c'est exactement le cas qui reste contradictoire pour T-user.

### Décision de conception : un point d'accroche abstrait dans `AbsExec` (champs `privK`, `privInit`, `privStep`), pas de nouvelle classe d'instruction

- On ajoute à la classe `AbsExec` de `SC.v` (et non à une classe séparée : toutes les sections de preuve prennent déjà `exec` en paramètre, aucune signature ne change) : un type d'état privilégié `privK` (initialisé par `privInit`) et **une fonction pure** `privStep : priv -> val1 -> pc -> rawInst -> Struct { priv' ; isPriv : Bool ; rdVal ; npc }`.
- Les règles `execNm`/`execNmZ` de `pinst` et `pdec`, et `wbNm`/`wbNmZ` de `wb`, deviennent : si `isPriv` alors résultat = `rdVal`, pc suivant = `npc`, état privilégié = `priv'` ; sinon comportement actuel, inchangé. L'état privilégié est un registre de `pinst`/`pdec` et du module `wb` (à côté de `lastPc`).
- **Rien ne change** dans `fetchDecode`, `executer`, la file `d2e`/`e2w`, le tableau de marquage ni le BTB : l'instruction système traverse le pipeline comme un `Nm` (ses sources sont `rs1`/`rs2` lus au décodage, le registre destination est `rd`, `val1` est transporté, `rawInst` aussi). Un aléa de scoreboard parasite (ex. `csrrwi` dont le champ « rs1 » est un immédiat) ne fait que retarder, jamais bloquer : le marquage est levé à chaque commit.
- **Les preuves génériques (`p4st ⊑ p3st ⊑ pdec ⊑ pinst`) sont faites pour un `AbsExec` quelconque**, en prenant pour état de relation « registres privilégiés égaux ». Avec `isPriv ≡ false` et `privStep` neutre, on retombe sur le processeur actuel : c'est un test de non-régression exact (le Verilog doit rester identique au bit près modulo les registres inutilisés).
- Le travail spécifique à RISC-V est confiné à **l'instance** : `privStep` pour RV32 (Zicsr : `mscratch`, `mtvec`, `mepc`, `mcause`, `mtval`, `mstatus` partiel ; `ecall`/`mret` en A2) et son raccord à `PrivMachine` dans `KamiRiscvStep.v` (le gros fichier de 3 990 lignes).

### Ordre de travail A1 (remplace la liste de la §2 pour A1)
- **A1.1** champs `priv*` de `AbsExec` + règles `pinst`/`pdec` avec `isPriv` ; preuve `pdec ⊑ pinst` (`ProcDecSC.v`/`ProcDecInv.v`), instance neutre ⇒ pas de régression de `end2end_lightbulb`.
- **A1.2** même chose pour `wb` (`wbNm`/`wbNmZ`) ; preuve `p3st ⊑ pdec` (`ProcThreeStDec.v`, `ProcThreeStInv.v`), puis vérifier que `p4st ⊑ p3st` est inchangé.
- **A1.3** instance RV32 de `privStep` (Zicsr seul, mode M, sans trap) ; vérifier que `Print Assumptions end2end_lightbulb` reste à 3 axiomes.
- **A1.4** T-priv pour Zicsr : raccord de `privStep` à `getCSRField`/`setCSRField` de `PrivMachine`.
- **Test matériel en parallèle** : programmes aléatoires avec CSR contre un modèle de référence (Spike/QEMU), comme pour M.

### Points ouverts
- La prise en compte d'un **accès mémoire fautif** (désalignement, A2/A4) se fait dans `reqLd`/`reqSt` de `wb`, pas dans `Nm` : il faudra un second point d'accroche (`privMemCheck`) ; à concevoir en A2.
- **Instruction illégale** : `isPriv` peut valoir vrai pour un opcode inconnu et `privStep` y calculer l'entrée de trap ; reste à démontrer l'équivalence avec `InvalidI` de riscv-coq (A2).
- Les `Nm` actuels exécutent `doExec` même pour une instruction système (valeur ignorée quand `isPriv`) : l'invariant `p3st_exec_inv` reste vrai tel quel.

## 6. État
- **A0 fait.** **A1 conçu** (§5).
- **A1.1 + A1.2 faits (2026-10-14, commit 471c8de)** avec une **instance neutre** (état `Bool`, `isPriv ≡ false`) :
  - `patches/kami/0006` : champs `privK/privInit/privIs/privVal/privNpc/privNext` dans `AbsExec`, registre `priv` dans `pinst`, `pdec` et `wb`, `execNm`/`execNmZ`/`wbNm`/`wbNmZ` avec `isPriv`, `nextPcP`/`commitPcP`.
  - Preuves refaites : `pdec ⊑ pinst` (`ProcDecSC`, 54 s) ; `p3st ⊑ pdec` (`ProcThreeStInv` 10 min + `ProcThreeStDec`) ; `p4st`, `p4mm` et le reste de Kami inchangés (150 s en tout). Deux ajustements seulement : (1) `"priv"` dans `pdec_pinst_regRel` et dans `p3st_pdec_regMap` — **à sa place dans l'ordre des registres de `pdec`**, sinon l'égalité syntaxique des `+` de `FMap` échoue (`meq` n'est pas appelé) ; (2) invariant `Hprivv` (le registre `priv` existe avec son type) dans `p3st_pinit_inv`, indispensable parce que `decKind` ne se réduit pas sur un `Kind` abstrait.
  - `patches/bedrock2/0003` : le pont `KamiRiscvStep.v` déroule `nextPcP`, `rv32Priv*` dans `kami_cbn_*` ; `rewrite H11` remplacé par une recherche par motif (le numéro avait glissé).
  - **`make` complet de bedrock2 vert (627 s), `Print Assumptions end2end_lightbulb` = les 3 mêmes axiomes** (`propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`).
  - Verilog régénéré : ne diffère de l'ancien que par un registre `proc_m13_priv` d'un bit, jamais lu (`D_IN = lui-même`), et par des noms de temporaires.
  - Leçon pour le critère d'abandon (2) : **aucune reprise de `ProcThreeStInv.v` au-delà d'un champ d'invariant** ; 7 fichiers Kami touchés, 133 lignes ajoutées.
- **A1.3 fait (2026-10-14, commit a0f797c)** : instance RV32 de l'accroche, Zicsr en mode M sans trap.
  - État privilégié `rv32PrivK` = structure de cinq mots de 32 bits : `mscratch` (0x340), `mtvec` (0x305), `mepc` (0x341), `mcause` (0x342), `mtval` (0x343), init à 0. Autres adresses : lecture 0, écriture ignorée (côté spécification c'est un échec de plateforme, donc exclu du théorème).
  - `privIs` = `opcode = SYSTEM (115) ∧ funct3 ≠ 0` ; `privVal` = ancienne valeur de la CSR ; `privNpc` = `pc + 4` ; `privNext` = mise à jour selon CSRRW/S/C et variantes immédiates (CSRRW écrit toujours ; CSRRS/C seulement si le champ rs1/uimm ≠ 0, comme `ExecuteCSR.v`). `ecall`, `ebreak`, `mret` (funct3 = 0) ne sont pas privilégiés (A2).
  - **T-user : `make` bedrock2 complet vert (≈ 12 min pour le pont), `end2end_lightbulb` toujours à 3 axiomes standard.** Dans le pont (`patches/bedrock2/0003`) : l'opcode SYSTEM scinde le dernier but en deux (CSR / autres) dans `execNm` (buts 61 et 62), et dans `execNmZ` (buts 11 et 12) ; les étapes d'« instructions M avec rd = 0 » sont maintenant indépendantes des numéros de buts ; deux buts `execNmZ` (SYSTEM, rd = 0, ex. `uret`, que riscv-coq exécute comme `pc + 4`) se ferment par `destruct` du `if` puis `pc_related_plus4`.
  - **Matériel** : Verilog régénéré ; test aléatoire `GEN_CSR=1 scripts/rv32i-random.sh` (instructions Zicsr sur les cinq CSR, rd quelconque ou x0, interpréteur de référence écrit dans `verif/rv32i-random/gen.py`, CSR relues et comparées en fin de programme) : **540 / 540** programmes concordants ; non-régression sans CSR : 40 / 40.
- **Prochain : A1.4 (T-priv pour Zicsr)**. Constat de lecture de `ExecuteCSR.v`/`CSRGetSet.v` : pour ces cinq CSR la spécification est un aller-retour sur mots entiers (`MScratch`, `MEPC`, `MTVal` = champ ; `MTVec` = `MTVecBase << 2 | MTVecMode` ; `MCause` = `MCauseInterrupt << 31 | MCauseCode`), sans masque WARL ; en mode M `checkPermissions` ne lève jamais d'exception pour ces adresses (bits 9:8 = 3, bits 11:10 ≠ 3). Le matériel et la spécification coïncident donc exactement, à condition que `PrivMachine` contienne ces champs et que `pmode = Machine`.
- **A1.4a fait (2026-10-14)** : `proofs/priv/PrivPlatform.v` refait au-dessus de **`MetricMinimalMMIO`** (la plateforme sur laquelle le pont `KamiRiscvStep.v` est réellement énoncé : états `MetricRiscvMachine`, actions = couples (mise à jour des métriques, primitive)). L'ancien lemme d'enfouissement portait sur `MinimalMMIO` nu ; le nouveau, `mcomp_sat_embed`, porte sur `MPrivMachine`/`mcomp_sat_priv` et est démontré sans axiome (`Closed under the global context`, comme `interpret_embed_free`).
- **A1.4b — plan (non commencé, > 1 h)** : T-priv pour Zicsr.
  1. *Côté spécification* (`proofs/priv/CsrSpec.v`, sans Kami) : monotonie de `interp_action_priv` ⇒ `interp_bind` ; lemmes de pas pour `getPC`, `loadWord Fetch`, `leakEvent`, `getRegister`, `setRegister`, `setPC`, `endCycleNormal` (par enfouissement) et `getCSRField`/`setCSRField`/`getPrivMode` (directs) ; puis `run1 iset` sur `CSRInstruction (Csrrw|s|c|wi|si|ci …)` en mode M ⇒ état final explicite (registre `rd`, champ de CSR, pc + 4).
  2. *Décodage* : pour `opcode = 115`, `funct3 ∈ {1,2,3,5,6,7}`, `decode iset w = CSRInstruction (…)` avec les champs lus dans `w` (même `eval_decode` que le pont, restreint par hypothèse d'opcode).
  3. *Côté matériel* : `evalExpr` de `rv32PrivVal/Next/Npc` égal au modèle (calcul sur `Zmod`).
  4. *Recollement* : énoncé `kamiStep_sound_case_csr` parallèle à `kamiStep_sound_case_execNm`, avec l'invariant `priv_related` (le registre `priv` de Kami ↔ champs `MScratch`, `MTVecBase/Mode`, `MEPC`, `MCauseCode/Interrupt`, `MTVal` de `CSRFile`, et `pmode = Machine`) ; ouverture identique au pont existant.
  Seules les instructions CSR sur les cinq adresses sont couvertes ; les autres restent un échec de la plateforme.
- **A1.4b fait (2026-10-14) : T-priv pour Zicsr est démontré**, pour les six instructions CSRRW/S/C et variantes immédiates, en mode M, sur `mscratch`, `mtvec`, `mepc`, `mcause`, `mtval`.
  - `proofs/priv/CsrSpec.v` (sans Kami) : lemmes de pas de `run1` sur la plateforme privilégiée avec métriques (`mcomp_sat_priv`, `priv_step_nonpriv` : toute primitive qui n'est ni CSR, ni mode, ni fin anticipée se comporte comme sur `MetricMinimalMMIO`) ; `getCSR`/`setCSR` sur les cinq CSR (aller-retour sur mots entiers, `lnot_eq`) ; `run1_csr` : l'effet de `run1` sur une instruction CSR est `csr_res` (registre `rd`, champs du fichier de CSR, pc + 4, métriques, traces de fuite) ; forme unifiée `csr_res_stx_unified` indexée par `funct3` (c'est celle que calcule le matériel).
  - `proofs/priv/KamiCsr.v` : `decode_csr` (le décodeur de riscv-coq rend `CSRInstruction (mk_csr funct3 rd rs1 csr12)`) et correction du matériel : `privIs_csr`, `privVal_correct`, `privNext_correct` (les fonctions Kami `rv32Priv*` valent le modèle).
  - `proofs/priv/KamiPrivGlue.v` : `kamiStep_priv_case_csr_execNm` et `kamiStep_priv_case_csr_execNmZ` — un pas Kami (`rd ≠ 0`, `rd = 0` donc `csrw`) depuis un état lié à une `MPrivMachine` en mode M, avec `mcomp_sat_priv (run1 iset)`, aboutit à un état lié (`states_related`, registre `priv` ↔ `CSRFile` par `hw_rel`/`csr_rel`) qui satisfait la postcondition. **Axiomes : `functional_extensionality_dep` et `eq_rect_eq`** (deux des trois axiomes standard déjà présents) ; `Print Assumptions end2end_lightbulb` reste à ses 3 axiomes.
  - Intégration : `scripts/mk-priv-bridge.sh` insère `KamiCsr.v` avant `Section Equiv` et `KamiPrivGlue.v` avant son `End Equiv` dans `KamiRiscvStep.v` (les `Ltac` du pont sont locaux à la section : la preuve de recollement doit vivre dedans) ; le résultat est le patch `patches/bedrock2/0003` ; `scripts/j0-build.sh` copie `PrivPlatform.v` et `CsrSpec.v` dans `processor/src/processor`. Les `.v` de `proofs/priv` se compilent aussi seuls (`scripts/proofs-build.sh`, `-Q proofs/priv processor`).
  - Pièges de cette étape : (1) **réimporter `Kami.Ex.IsaRv32` dans `KamiRiscvStep.v` change le sens de `funct3_*`/`opcode_*`** (riscv-coq contre Kami, selon l'ordre des imports) et rend le pont non terminant — toujours des noms qualifiés (`Kami.Ex.IsaRv32.funct3_CSRRW`) ; (2) les `cbv`/`exact R` qui échouent par conversion profonde peuvent faire exploser le temps et la mémoire (150 cas ont fini tués à 10,8 Go) : choisir le bon cas par motif, pas par `first [exact … | …]` ; (3) les hypothèses de forme `forall z, … -> …` sont instanciées de travers par `rt` : les cacher derrière une définition opaque.
- **Prochain : A2** (traps : `ecall`, `ebreak`, instruction illégale, entrée de trap, `mret`), avec une correction de `raiseExceptionWithInfo` dans la spécification et un second point d'accroche (fautes mémoire) dans `reqLd`/`reqSt`.

## 7. Conception de A2 (traps), 2026-10-14

### Constats de lecture (riscv-coq, sans modification)
- `run1` = `getPC; leakEvent; loadWord Fetch; decode; leakage; execute; endCycleNormal`. Un trap est `raiseExceptionWithInfo` = `getPC`, `getCSRField MTVecBase`, cinq `setCSRField` (`MTVal`, `MPP`←Machine, `MPIE`←0, `MEPC`, `MCauseCode`), `setPC (base*4)`, **`endCycleEarly`**. `MetricSane.v` démontre `raiseExceptionWithInfo_sane` en le dépliant : **on ne modifie donc pas riscv-coq**.
- Les cinq écarts de `gap-analysis.md` se corrigent **dans la plateforme privilégiée**, à `EndCycleEarly` : à cet instant le mode (`pmode`) et `MIE` n'ont pas encore changé, donc la plateforme peut finaliser le trap (`MPP`←mode, `MPIE`←`MIE`, `MIE`←0, `pmode`←Machine, `MCauseInterrupt`←0). Elle ne l'accepte que pour les causes qu'elle sait exactement refléter (ci-dessous) ; toute autre cause est un **échec de plateforme** (exclu du théorème), comme les CSR non prises en charge.
- `Execute.v` : `InvalidInstruction i` → `raiseExceptionWithInfo 0 2 i` (`mtval` = l'instruction) ; `Jal/Jalr/Bxx` à cible désalignée → `raiseExceptionWithInfo 0 0 newPC` **avant** d'écrire `rd` ; `checkPermissions`, `getCSR_{Cycle,Time,InstRet}`, `mret` hors mode M → `raiseException 0 2` (`mtval` = 0). `sret`/`wfi`/`sfence.vma` lisent `TSR`/`TW`/`TVM` (champs non pris en charge ⇒ échec de plateforme). `uret` = `Return tt`.
- `getCSR` : les adresses `UStatus`, `UIE`, `UTVec`, `UScratch`, `UEPC`, `UCause`, `UTVal`, `UIP`, `MHPMCounter3..31` et toute adresse hors table (`InvalidCSR`) lisent **−1** (aucun champ) ; `setCSR` par défaut est un no-op ; `MHartID` lit 0. Le matériel actuel lit 0 : à corriger en A2.1.

### Paliers (la plateforme s'élargit à mesure que le matériel apprend)
- **A2.1** : mode (`U`/`M`), `mstatus` (champs `MIE`, `MPIE`, `MPP`), `ecall`, `ebreak`, `mret`, traps de permission CSR, lecture de `cycle`/`time`/`instret` (trap), CSR « valeur par défaut » (−1), **mot nul** (seule instruction invalide dont `mtval` vaut 0, donc indiscernable des traps (2, 0)). Causes acceptées par la plateforme : (2, mtval 0), (3, 0), (8, 0), (11, 0). Autres causes (0 = saut désaligné, 2 avec `mtval` ≠ 0 = instruction illégale) : échec de plateforme.
- **A2.2** : saut/branche à cible désalignée (cause 0, `mtval` = cible).
- **A2.3** : instruction illégale générale (prédicat de validité du décodeur riscv-coq).

### Décisions
- **Accroche privilégiée étendue** : `PrivFunT` reçoit en plus `val2` et `rdOld` (la valeur actuelle de `rd`, lue dans `rf` au commit) : un trap ne doit pas écrire `rd`, et le routage `execNm`/`execNmZ` se décide au décodage (avant de connaître le mode), donc `privVal` rend `rdOld` quand l'instruction trappe.
- **`MEPC` est WARL** (`CSRField.fieldType`) : la plateforme met les deux bits de poids faible à 0 (IALIGN = 32). Cela garantit que `pc` reste aligné sur 4 après `mret` ; sinon le matériel (qui adresse l'instruction par `pc >> 2`) et la spécification (qui lit à `pc`) divergeraient.
- **Transfert pour les instructions ordinaires** : sur la plateforme A2.1 toute cause hors liste est un échec ; donc, pour une instruction I/M non CSR, `mcomp_sat_priv` entraîne `mcomp_sat` de la plateforme de base (les branches qui lèvent une exception sont fausses des deux côtés). On réutilise ainsi **telle quelle** la preuve T-user (`kamiStep_sound_case_*`) pour tout ce qui n'est pas privilégié. À démontrer : lemme de transfert par induction sur la monade libre, avec un prédicat « les seules primitives privilégiées sont sous un `raise` de cause refusée ».
