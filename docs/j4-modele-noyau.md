# J4 — Modèle d'exécution du noyau (conception, 2026-10-19)

**Français** · [English](j4-modele-noyau.en.md)

Objectif du jalon ([PLAN.fr.md](../PLAN.fr.md)) : une spécification du noyau qui s'exécute en mode M, interruptions masquées, sur la plateforme privilégiée (`proofs/priv/PrivPlatform.v`), et des stubs `trap_entry` / `trap_exit` prouvés au niveau ISA, composables avec `compiler.Pipeline.compiler_correct`.

## 1. Constats de lecture

- **Ce qu'on a déjà.** `sat_step` (un pas de `run1` sur la plateforme privilégiée, trap compris), `run1_priv` (un pas privilégié : CSR, `mret`, mot illégal → `psem_ins`), `Transfer.v` (`transfer`, `NAP` : une instruction non privilégiée se ramène à `MetricMinimalMMIO`), `mcomp_sat_embed` (un calcul sûr sur `MetricMinimalMMIO` l'est sur la plateforme privilégiée si la PMP permet tout : mode M, `pmpcfg0 = 0`).
- **Ce que bedrock2 fournit** (`compiler/RunInstruction.v`) : `run_Addi`, `run_Lw`, `run_Sw`, `run_Jal`, `run_Jalr0`… sur `MetricMinimalMMIO`. Les instructions du stub qui ne touchent pas aux CSR (sauvegarde et restauration des registres, appel du noyau) s'y ramènent par `Transfer.v` ; seules `csrrw`/`csrr` et `mret` passent par `psem_ins`.
- **Ce qui manque** : une notion de « n pas » sur la plateforme privilégiée (seul `sat_step` existe), un prédicat de programme en mémoire pour cette plateforme, et une convention de contexte.

## 2. Décisions

| # | Décision | Raison |
|---|---|---|
| **K1** | Le noyau tourne en mode M avec `MIE = 0` (interruptions masquées) et PMP éteinte pendant son exécution ; seul le mode U est contraint par la PMP | Le noyau compilé par bedrock2 est alors un calcul de `MetricMinimalMMIO` : `compiler_correct` et `mcomp_sat_embed` s'appliquent tels quels |
| **K2** | Convention de contexte : en mode U, `mscratch` contient l'adresse de la zone de contexte du processus courant ; en mode M il contient 0 | Une seule instruction (`csrrw sp, mscratch, sp`) échange la pile utilisateur et le pointeur de contexte, sans registre libre |
| **K3** | `trap_entry` (à l'adresse de `mtvec`, mode direct) : échange `sp`/`mscratch`, sauve `x1..x31` (sauf `sp`) et `sp` utilisateur, `mepc`, `mcause`, `mtval` dans la zone de contexte, charge la pile du noyau, appelle `kernel_trap` | Forme classique, 40 instructions environ, sans branche |
| **K4** | `trap_exit` : restaure `mepc`, les registres, replace `mscratch` sur le contexte, `mret` | Symétrique de K3 |
| **K5** | Énoncés sur la plateforme privilégiée, pas sur Kami : le théorème T-priv relie déjà le matériel à elle | Pas de nouvelle preuve de matériel dans J4 |
| **K6** | Une instruction non privilégiée est exécutée via `Transfer.v` + `RunInstruction.v` ; une instruction CSR via `run1_priv` | Réutilisation maximale |

## 3. Étapes

- **J4.0** conception (ce fichier).
- **J4.1** `proofs/priv/KernelModel.v` : `steps n` (n pas de `run1`, sans trap), prédicat `prog_at` (un programme d'instructions à une adresse alignée, dans `getXAddrs`), lemmes d'avance : une instruction non privilégiée et une instruction `csrrw` font avancer d'un pas avec l'effet attendu.
- **J4.2** `trap_entry` : définition des instructions (`Encode`), lemme `trap_entry_correct`.
- **J4.3** `trap_exit` : définition et lemme `trap_exit_correct` (état restauré, mode ← MPP, pc ← mepc).
- **J4.4** composition avec `kernel_trap` compilé : énoncé « entrée, appel, sortie » sous les hypothèses de `compiler_correct`.
- Critère de repli : si `steps` sur la plateforme privilégiée s'avère trop lourd, énoncer les stubs sur `MetricMinimalMMIO` avec des primitives CSR abstraites (écart à consigner dans `docs/tcb.md`).

## 4. Avancement et correction de méthode (2026-10-19)

- **Forme « élimination ».** Les théorèmes du projet ont la forme « si le calcul est sûr sur la plateforme, alors... » (`run1_priv`) ; la sûreté est une hypothèse de l'énoncé de plus haut niveau (comme celle de `compiler_correct`). Les stubs seront donc énoncés sous cette forme : on n'a pas besoin des réciproques de `elim_*` (la décision de l'étape J4.1 initiale est abandonnée).
- **Fait.** `proofs/priv/KernelModel.v` : `runs`, `runs_add`, `runs_step_embed`. `proofs/priv/KernelCsr.v` : `psem_csrrw_mscratch` (effet exact de `csrrw rd, mscratch, rs` en mode M) et `step_csrrw_mscratch` (si le pas est sûr, la postcondition tient sur l'état calculé).
- **Reste pour J4.2.** (1) Le pas ordinaire (`lw`, `sw`, `addi`, `jal`) sous forme d'élimination : les lemmes de bedrock2 (`RunInstruction.v`) sont dans le sens direct, avec `valid_machine` et `program` de la logique de séparation du compilateur ; pour en tirer une élimination il faut (a) un lemme de non-vacuité de `free.interp` et (b) la conjonction de deux postconditions (`interpret_action_and`, déjà dans `Transfer.v`). (2) Les pas `csrr` de `mepc`, `mcause`, `mtval` et `mret` : mêmes lemmes que `step_csrrw_mscratch` avec d'autres CSR. (3) L'assemblage des ~45 pas de `trap_entry`.

## 5. Pas ordinaires (2026-10-19, soir)

`proofs/priv/KernelStep.v` (compilé par le `make` de bedrock2 comme `processor.KernelStep`, copié par `scripts/mk-priv-bridge.sh`) donne, **sans réciproque et sans passer par bedrock2**, l'effet exact d'un pas pour :

| Lemme | Instruction | Hypothèses propres |
|---|---|---|
| `step_addi` | `addi rd, rs, imm` | aucune (hors fetch) |
| `step_lw` | `lw rd, imm(rs)` | garde PMP vraie, mot lisible à l'adresse |
| `step_sw` | `sw rs2, imm(rs1)` | garde PMP vraie, écriture de 4 octets réussie ; invalide les `xaddrs` écrits |
| `step_csrrw_mscratch` (`KernelCsr.v`) | `csrrw rd, mscratch, rs` | mode M, `hw_ok` |

Méthode : `run1_prefix` ramène `run1` à `tail_of ins` ; la queue est éliminée par les lemmes `elim_*` de `CsrSpec.v` plus `elim_loadWord_exec` et `elim_storeWord_exec` (nouveaux, qui passent par `priv_step_gate_ok`). Piège : il faut ouvrir la machine (`destruct m`) avant d'éliminer, sinon `getRegs (withLeakageEvent …)` ne se réduit pas ; et `apply elim_getRegister in H` peut déplier `Execute.execute` par conversion (compter les `rewrite sat_bind` à la main). `runs_to_sat` + `runs_addi` montrent le branchement avec `runs` (n pas sans trap).

**Reste pour `trap_entry`** : les variantes `csrrs`/`csrr` de `mepc`, `mcause`, `mtval` (copie de `step_csrrw_mscratch`), `jal` (appel du noyau) ; les formes `runs_lw`/`runs_sw`/`runs_csrrw` (même schéma que `runs_addi`) ; l'assemblage de la suite d'instructions avec ses conditions de mémoire (adresses de la zone de contexte distinctes, écritures qui réussissent, instructions non réécrites). Cela se fait mieux avec une fonction de « pas calculé » unique que par une preuve à la main de ~45 pas : c'est l'objet de l'étape suivante.

## 6. Enchaînement (2026-10-19, nuit)

- Faits : `step_jal` (`KernelStep.v`), `step_csrr` (lecture d'un CSR de classe « cinq » en mode M, `KernelCsr.v`), et `KernelRuns.v` : `runs_lw`, `runs_sw`, `runs_jal`, `runs_csrr`, `runs_csrrw_mscratch` (et `runs_addi` dans `KernelStep.v`), tous de la forme « `runs (S k)` depuis l'état courant ⇒ `runs k` depuis l'état calculé ». Les six fichiers `Kernel*.v` sont copiés par `scripts/mk-priv-bridge.sh` et compilés par le `make` de bedrock2 (`processor.Kernel*`).
- **Reste pour `trap_entry`** : (1) le décodage de l'instruction lue : `decode_encode` + `encode_range` de riscv-coq donnent `decode RV32IM (unsigned (of_Z _ (encode i))) = i` si `verify i RV32IM` (modèle : `go_fetch_inst` de `compiler/GoFlatToRiscv.v`) ; (2) la mémoire : une écriture réussit si l'adresse est dans la zone de contexte (`Memory.store_bytes`), et elle laisse intacts le code et les mots déjà sauvés (lemmes `load_store_bytes_*` de riscv-coq) ; (3) le programme `trap_entry` (≈ 45 instructions) et son énoncé : registres sauvés dans la zone de contexte, `mscratch` et `sp`, `mepc`/`mcause`/`mtval` copiés, mode M, pc = `kernel_trap`. L'enchaînement se fait par une tactique qui applique le bon `runs_*`.

## 7. `trap_entry` démontré (2026-10-19, nuit)

**Fait** (tous compilés par le `make` de bedrock2 comme `processor.Kernel*`, copiés par `scripts/mk-priv-bridge.sh`, aucun `Admitted`) :

| Fichier | Contenu |
|---|---|
| `KernelMem.v` | `far a b` (deux mots de 4 octets disjoints), `store4_ok`, `load4_store4_same`, `load4_store4_far`, `load_Z_unchecked_far`, `isXAddr4_invalidate_far` : écrire 4 octets ne change ni les lectures ni les `xaddrs` d'un mot éloigné |
| `KernelTrip.v` | `Trip n P Q` (n pas depuis P, sûrs, arrivent dans Q et la suite `runs k` tient), `Trip_seq`, `St pc regs mem xa h` (état exact en mode M), et les triplets `Trip_lw/sw/jal/csrr/csrrw_mscratch` |
| `KernelSaves.v` | `Trip_saves` : par récurrence sur la liste, une suite de `sw base, r, o` range chaque registre dans `ctx + o` et ne touche ni le code ni les mots éloignés |
| `KernelEntry.v` | `entry_prog` (42 instructions) et `trap_entry_correct` |

**Énoncé de `trap_entry_correct`** (hypothèses : code en mémoire et exécutable, `ctx = mscratch` aligné, zone de contexte de 144 octets lisible et disjointe du code, saut `jal` aligné) : il existe `regs'`, `mem'`, `xa'`, `h'` et `ksp` tels que `Trip 42` mène de l'état d'entrée à un état de pc `kernel_trap`, avec
- `h' = hs_mscratch h0 0` (mode M : `mscratch = 0`, convention K2), les autres CSR inchangés ;
- `ra = pc_jal + 4`, `sp` = la pile du noyau lue à `ctx + 140`, `t0` = `mtval` ; tout autre registre est celui de l'entrée ;
- `ctx + 4r` contient le registre `xr` de l'entrée (r = 1, 3..31), `ctx + 8` le `sp` utilisateur, `ctx + 128/132/136` `mepc/mcause/mtval` ;
- mémoire et `xaddrs` inchangés loin des mots écrits (`Unch`).

Axiome : `Print Assumptions trap_entry_correct` donne seulement `functional_extensionality_dep`.

**Pièges rencontrés** : (1) `lia` ne sait pas les congruences (`x mod 4 = 0` ⊢ `4 ≤ y − x`) : passer par `Z.mod_divide` ; (2) `repeat split` descend sous les `forall`/`→` ; (3) un `subst` d'une égalité `getReg regs b = ctx` supprime `ctx` ; (4) `set … in *` rend les variables opaques au `rewrite` ; (5) les fonctions `with*` de `RiscvMachine` s'écrivent par filtrage : ouvrir la machine (`destruct m`) avant de projeter.

**Reste** : J4.3 `trap_exit` (`mret` : `mepc`, registres, mode), J4.4 composition avec le noyau compilé (`compiler_correct`, passage de la forme `Trip` à la logique de séparation de bedrock2).

## 8. `trap_exit` démontré (2026-10-19, nuit)

Nouveaux fichiers : `KernelLoads.v` (`Trip_loads` : suite de `lw` depuis la zone de contexte, mémoire inchangée), `KernelExit.v` (`exit_prog`, 35 instructions, et `trap_exit_correct`). Ajouts : `psem_csrrw`/`step_csrrw`/`psem_mret`/`step_mret` (`KernelCsr.v`), `runs_csrrw`/`runs_mret` (`KernelRuns.v`), `Trip_csrrw`/`Trip_mret`/`StRet` (`KernelTrip.v`).

Programme : `lw t0,128(sp) ; csrw mepc,t0 ; csrw mscratch,sp ; lw xr,4r(sp)` (r = 1, 3..31) ; `lw sp,8(sp) ; mret`. Hypothèses : `sp = ctx` aligné, zone de contexte lisible, code en mémoire et exécutable. Conclusion : `Trip 35` mène à l'état `StRet` (pc = `mepc` restauré, mode = `MPP`, CSR = `mret_hw h'`) avec `h' = hs_mscratch (hs_mepc h0 (land z128 (-4))) ctx`, `sp` = mot de `ctx+8`, et chaque `xr` = mot de `ctx+4r`. Seul axiome : `functional_extensionality_dep`.

Piège : `lia` de cet environnement ne traite pas `/` ; utiliser `Z.div_mod_to_equations; lia`. Les hypothèses `u32 x` (conjonctions) doivent être dépliées et décomposées avant `lia`.

**Reste** : J4.4, composition entrée → noyau compilé → sortie (`compiler_correct`), qui demande de relier `Trip`/`St` à la logique de séparation de bedrock2.

## 9. J4.4 : composition avec le noyau compilé (2026-10-19, nuit)

**Difficulté de fond.** `compiler_correct` donne une conclusion de type *introduction* (`runsTo` : toute exécution du noyau est sûre et atteint `Pk`), alors que les stubs sont prouvés en *élimination* (si l'exécution est sûre, alors l'état est tel). Pour les combiner il faut une notion d'atteignabilité sur la plateforme privilégiée et deux lemmes de pont.

**Fait** (`KernelRT.v`, `KernelTrip.v` refondu, `KernelRoundtrip.v`) :
- `RT s post` = `runsTo` de bedrock2 sur la plateforme privilégiée ; `RT_step_inv` (un pas est sûr si `post` est faux), `RT_embed` (un `runsTo` de bedrock2 donne un `RT`, PMP permissive ; pour le noyau on utilise `RT_after_base` de `KernelRT2.v`, sans hypothèse sur la PMP) ;
- `interpret_priv_and` / `mcomp_sat_priv_and` : la conjonction de deux sûretés sans trap est une sûreté ;
- `RT_after_embed` : si le noyau atteint `Pk` et si la suite est sûre jusqu'à `PostU` (mode non-Machine), alors la suite est sûre depuis chaque état `Pk` atteint ;
- `Trip n P Q` est désormais énoncé sur `RT` : depuis `P`, si toute exécution est sûre et atteint `Post` (jamais en mode Machine), alors n pas plus tard on est dans `Q` et la suite est encore sûre. L'ancienne forme (sur `runs`) s'appelle `TripE` ; `Trip_of_E` passe de l'une à l'autre. `trap_entry_correct`, `trap_exit_correct` sont inchangés dans leur énoncé et valent pour la nouvelle forme ;
- `kernel_then_exit` : si `runsTo b1 Pk` (le noyau), si tout état `Pk` est une entrée valide de `trap_exit`, si `RT s1 PostU` (hypothèse de sûreté globale), alors toute exécution atteint un état de retour du noyau d'où, 35 pas plus tard, l'état de sortie existe avec les propriétés de `trap_exit_correct` et la suite reste sûre. Seul axiome : `functional_extensionality_dep`.

**Piège.** Une conclusion `RT s0 Post` serait de l'introduction, donc impossible à tirer d'hypothèses en élimination : les théorèmes concluent « ∃ état de sortie, et la suite reste sûre ».

**Reste pour J5** : instancier `Hk` avec `compiler_correct` pour le noyau réel (le `runsTo` de bedrock2 s'identifie à celui de `RT_embed` par `exact`), et relier `Hpk` à `machine_ok` (logique de séparation) du compilateur.
