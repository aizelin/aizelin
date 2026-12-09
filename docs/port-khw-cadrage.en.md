# Porting the KHw family to the interrupt-aware invariant: scoping

[Français](port-khw-cadrage.md) · **English**

Status: scoping (2026-12-09), `main` = cba0257, branch `port-khw`. Nothing is proved here; lemma names were found by grep on `proofs/kernel`, estimates are orders of magnitude. Context: [tcb.en.md](tcb.en.md) (T16), [tcb-journal.en.md](tcb-journal.en.md), [merge-irq-main-etat.en.md](merge-irq-main-etat.en.md), the `DEFAULT_EXCLUDE` list of `scripts/kernel-build.sh`.

## 0. The problem

`KHwIrq.static_ok` states that no image instruction in the executable ranges writes `mie` (CSR 0x304). Since interrupts it is false (the 0xDC boot stub and the 0x270 trampoline write it). Everything built on `IrqOff` (`mtie = msie = 0` preserved by the shadow machine `KHw.shadow_step`) is therefore broken: the 19-module family. None of the 19 is imported by a built module (grep of `Require`: only they cite each other), so excluding them loses nothing but their theorems.

Proved replacements:
- `KStepIG.hw_system_Q_iso`: `Behavior p4mm → ∃ t' s, KamiLabelSeqR t t' ∧ HInvQI s ∧ traces_related`, from `hinvQI_reset`, step `hinvQI_step` (`sat_step_irq b`: `b` = arbitrary timer line). `HInvQI s := ∃ s0, XLeM s0 s ∧ SysInvQI s0`; `SysInvQI s := runsTo XSI s (QQI cs_img)`. No hypothesis.
- `KHwOutQ.hw_system_Q_out (HP : H_prol_irqoff)`: like `hw_output`, with `HInvQO` and `∃ j, log = outlog j`. `SysInvQO s := runsTo XSI s QOfin`, `QOfin := ∃ k, GoodOQI k s`.
- `KSafeNQ`: only the kernel part of `KSafeN` (`KSafeGWN`, `ksafeGWN_img_final`).
Axioms of these theorems: `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`.

Structuring fact: `XSI` (step with interrupts) replaces `XS`; the generic form `p4mm_priv_sound … HInv hinv_reset hinv_step` only asks for `sat_step_irq b` for every `b`, so **any invariant of the form `∃ s0, XLeM s0 s ∧ Sys s0` plugs in without touching Kami**. A port = find a Q-ified `Sys` + three lemmas (`_step`, `_reset`, projection).

## 1. Inventory

Legend: **T** carries over almost as is (rename `HInvX → HInvQX`, `XS → XSI`); **R** to rewrite on the Q family; **A** to abandon / replace by a named hypothesis.

| Module | Stated | Depends on | Fate |
|---|---|---|---|
| KHwIrq (153 l) | `static_ok : check_l img_bytes = true`; `mieb`, `xranges`, `xs_img2_in` | KImageHex/2, KernelIrq/Run | **A** (false). `xs_img2_in`, `word_at`, `windows` only serve it. |
| KHw (136 l) | `IrqOff`, `HInv`, `shadow_step`, `hw_system` (memory safety of p4mm from reset) | KHwIrq, KHwInv, KamiPrivEnd | **A**: replaced by `hw_system_Q_iso`. Keep `s_shadow`, `xs_img2_kami` if used (already reused by `hinvQI_reset`). |
| KHwL (159 l) | `cs_img`, `system_from_reset_L`, `SysInvL`, `HInvL`, **`hw_system_abs`** (abstract link A5.2) | KHw, KHwIrq, KernelIrqRun | **R**: `cs_img` is already in the Q family; `hw_system_abs` to re-derive from `SysInvQI` (batch B). |
| KHwSys (65 l) | `p4sysD` (model with devices), `p4sysD_refines`, `hw_system_sys`: `HInv` on the full system | KHw, KSysDev/Mem/Proc | **T**: same arguments with `HInvQI`, if `p4sysD_refines` does not name `HInv` (to check). |
| KHwSysOut (55 l) | `hw_output_sys`, `hw_system_iso_sys` | KHwSys, KHwOut, KHwIso | **T** (batch A) on `hw_system_Q_out` / `hw_system_Q_iso`. |
| KHwOut (209 l) | `outlog`, `SysInvO`, `HInvO`, `hw_output` (log = `outlog j`) | KHw, KOut | **Replaced** by `KHwOutQ` (`outev`, `outlog_S`, `outlog_suffix`, `sysinvQO_log`, `hw_system_Q_out`). Nothing to port; `HP` remains. |
| KHwIso (148 l) | `GoodI`, `SysInvI`, `HInvI`, `hw_system_iso` | KHw, KHwL, KIsoMem | **Replaced** by `KStepIG.hw_system_Q_iso`. |
| KHwNI (101 l) | `NIPhase`, `GoodN`, `SysInvN`, `HInvN`, `hw_system_ni` (user-program non-interference, inherits from `iso`) | KHwIso, KernelUserNI | **R** (batch B): `hw_system_ni` follows from `hw_system_iso`; a `PhaseNI` across the interrupt is needed. Risk: NI with observable interrupt timing must be restated. |
| KServed (141 l) | `HInvOD`, `hw_served`: log `outlog j` **and** memory outside `[0, 65536)` never written | KHwOut, KernelDom | **R** (batch C): domain lemma `hinvOD_dom` to redo on `HInvQO`; first check what `KIrqMem` covers. |
| KSpecRun (55 l) | `spec_run_inv`, `spec_run_output`: the executable `SpecExec.exec_steps` from `s_reset` keeps `HInvO` | KHwOut, SpecExec | **T** (batch C): `SpecExec.exec_steps_inv` asks `∀ s, inv s → sat_step_irq b …`, exactly `hinvQO_step`; `hinvQO_reset HP`, `hinvQO_log`. Inherits `HP`. |
| KHwProg (140 l) | `liveI_ev`, `hinvO_ev`, `hw_output_progress` (the pipelined processor makes progress) | KLive, KHwLive, KHwOut | **R** conditional (batch E). |
| KLive (105 l) | `goodO_reach(_n)`, `system_output_live`: from reset, every `XS` execution reaches `GoodO n` | KHwOut, KOut | **A as is**, named hypothesis `H_output_live` (see §4). |
| KHwLive (125 l) | `sysinvO_live`, `hinvO_live`, `hw_output_live` | KLive, KHwOut | same, depends on KLive. |
| KHwSimN (81 l) | `liveI_evN` (transport of a shadow run in ≤ n `pstep` steps with interrupts) | KHwLive | **A** with the bounds, unless batch E is done. |
| KBoundSys (160 l), KBoundDischarge (145 l), KHwCycles (119 l) | `Bounded`, `KernelBound`, `output_char_cycles_final` (≤ `12·(17+Bk)` steps), `hw_char_cycles` (≤ `9·12 480` cycles per character, hardware hypothesis `Hgap_K`) | KSafeN, KLive, KHwSimN | **A** without a timer hypothesis (§4); replace by a statement under a named hypothesis on the timer period, if wanted. |
| KResetN (76 l) | `system_from_reset_ON`, `reset_boot_steps`: 26 steps from reset to `GoodO 0` | KernelBootN, KHwOut | **R** (batch D): the boot stub changed (0xDC); the step count must be recomputed, and `GoodO 0` becomes `GoodOQI 0`, **which the initial state does not reach through `QInfoI`** (§2). |
| KSafeN (319 l) | `KSafeGWN`, `ksafeGWN_img_final`, `output_char_cycles_img` (log part) | KOut, KLive, KBoundDischarge | Kernel part **done** (`KSafeNQ`); `output_char_*` part **A** with the bounds. |

Counts: 19 modules; 4 replaced with nothing left (KHw, KHwOut, KHwIso, KHwIrq), 4 to port (KHwSys, KHwSysOut, KSpecRun, KServed), 3 to rewrite (KHwL, KHwNI, KResetN), 8 tied to liveness/bounds (KLive, KHwLive, KHwProg, KHwSimN, KBoundSys, KBoundDischarge, KHwCycles, KSafeN output part).

## 2. Design review (one page): the target invariant

Target invariant, per family: `HInvQ* s := ∃ s0, XLeM s0 s ∧ SysInvQ* s0`, `SysInvQ* s := runsTo XSI s Φ*` (Φ_I = `QQI cs_img`, Φ_O = `QOfin`). Replaying the `init_not_in_RL` / `static_ok` checklist:

1. **Real initial state (image, reset).** `hinvQI_reset` is proved from `s_reset … img_vec` with `s_shadow`, `hw_ok_reset`, `mie_reset`, `regs_init_kami` (KStepIG 551–617): **holds for Φ_I**. For Φ_O: `boot_sysinvQO`/`sysinvQO_reset` need `H_prol_irqoff`. Exact reason (KOutQI `RL`, KUConProlQI `init_not_in_RL`): the producer's first send is preceded by the prologue 0x2000..0x2074 run with MTIE = 1; an interrupt there leads to a current consumer with the producer saved before its first send, initial tuple `(0, 0x3000, f, 0, f, 0x1C00)` outside `RL`. **This is exactly the `init_not_in_RL` trap**: the regime invariant does not contain the boot state. Any new invariant (liveness, domain, NI) must be checked on that state before being written.
2. **First steps.** Boot 26 steps (KResetN), then `mret` to U with `mie = 0x80`. Interrupts become takeable at the first user step, before any send. The 26 boot steps run in M mode without interrupts (MIE = 0): `XS` suffices there, hence only `boot_RTN` needs recounting (constants `length boot_head`, `boot_stub1`) and chaining `XSI`.
3. **All known paths.** To check per invariant: (a) interrupted prologue (`ProlIrqU`); (b) interrupt during a trap/relay (idle zone 0x1C28, trampoline 0x270, sites 0x1C10/0x1C24); (c) interrupt at each `RL` site (8 tuples); (d) `Unch img_mem xs_img2` (image code unmodified: must be preserved by `XSI`, obtained in `KStepIG`); (e) `PmpAny`, `UHi` (high memory inaccessible); (f) for KServed: the memory domain during the interrupt handler (does it write contexts beyond `[0,65536)`?).
4. **Liveness: the invariant is not enough.** `XSI` quantifies over every line `b`. An adversarial timer that interrupts at every step prevents progress; no cycle or step bound can be derived from `HInvQ*` alone. Liveness needs a hypothesis on `b` (fairness: the timer fires at most once per quantum; the trampoline reprogramming `mtimecmp` is the real mechanism). So KLive / bounds are not a "port" but a new specification.
5. **General safeguard.** Each batch starts with a non-vacuity `Example`/`Lemma` on `kreset` (instantiate the invariant on the initial state and on a post-interrupt prologue state) before proving the step.

## 3. Batch plan

| Batch | Content | Useful lemmas/paths | Estimate |
|---|---|---|---|
| A | Port `KHwSys`, `KHwSysOut` onto `HInvQI` / `HInvQO` (new `KHwSysQ.v`) | `KHwSys.p4sysD`, `p4sysD_refines`, `sys_transfer`; `KStepIG.hw_system_Q_iso`, `hinvQI_step`, `hinvQI_reset`; `KamiPrivEnd.p4mm_priv_sound` | 1 session |
| B | Re-derive `KHwL.hw_system_abs`; `KHwNI.hw_system_ni` on Q | `KStepIG.sysinvQI_armedAr`, `boot_sysinvQI`, `phase_isoL`, `IsoNextQ`; `KernelUserNI`, `KHwNI.NIPhase/GoodN`; `KHwL.hw_system_abs` | 2 to 3 sessions (NI is the risk) |
| C | `KSpecRun` (`spec_run_inv/output`) on `HInvQO`; `KServed.hw_served` | `SpecExec.exec_steps_inv`; `KHwOutQ.hinvQO_step`, `hinvQO_reset`, `hinvQO_log`; `KServed.hinvOD_dom`, `getMem_withX`, `KernelDom`; `KIrqMem` | 1.5 sessions (inherits `HP`) |
| D | Prove `H_prol_irqoff` (§4), then recount `KResetN` | `KHwOutQ.ProlIrqU`, `H_prol_irqoff`, `boot_ctx`, `prolA_QO`; `KOutQI.RL`, `QInfoI`, `AutoQI`; `KUConProlQI.QInfoAX`, `QInfoAX_entry`, `init_not_in_RL`, `RchA_facts`; `KernelBootN`, `KResetN.boot_RTN` | 3 to 5 sessions |
| E (optional) | Liveness under a timer fairness hypothesis: named `H_timer_fair`, then `goodOQI_reach`, `hw_output_live_Q`, `hw_output_progress_Q` | `KLive.goodO_reach` (model: decreasing measure `KOut.mu`), `KHwProg.liveI_ev`, `KHwSimN.liveI_evN`, `T8ConsMsgAll.H_output_live` | 3 to 4 sessions, after D |
| F (optional) | Cycle bounds under the same hypothesis: `KSafeNQ` output part, `KBound*`, `KHwCycles` | `KSafeNQ.ksafeGWN_img_final`, `KBoundDischarge.output_char_cycles_final`, `KHwCycles.hw_char_cycles` (`Hgap_K`) | 2 to 3 sessions, after E |
| End | Update `DEFAULT_EXCLUDE`, tcb/tcb-journal, rerun the build in a fresh clone | `scripts/kernel-build.sh` | 0.5 session |

Value/cost order: A → C (without `HP`) → B → D → end; E and F only on decision (see §4). Batches A, B, C are independent of D. Total A–D + end: 8 to 12 sessions; with E–F: 13 to 19.

Fate of modules at the end: the replaced ones (KHwIrq, KHw, KHwOut, KHwIso) stay in the tree under an "OBSOLETE: replaced by…" header and in `DEFAULT_EXCLUDE` (tag `avant-fusion-irq-2026-12-09` keeps their compilable state); E/F ones likewise if abandoned. None is deleted.

## 4. Positions

**`H_prol_irqoff`.** Keep it named until batch D, then prove it (batch D, 3 to 5 sessions). Reasons: (i) all other batches ignore it (isolation, NI, memory, system); it only blocks the log; (ii) it is honest and bounded: it does not say "no interrupt" but `SysInvQO` at the interrupt entry, on the `ProlIrqU` path; (iii) it also covers states conforming to the path but unreachable, so it may be too strong and proving it as is may fail: the first move of batch D is to **tighten** `ProlIrqU` to states reachable from `QInfoAX cs_img`, then extend `RL` with the initial tuple and the prologue tuples (new case in `QIfld`, producer step from the prologue nodes). Rejected alternative: change the boot stub to arm `mie` after the first send (removes `HP` by construction): changes the image (`KImageWords`, hex, 174 T8 files, relay tables), costlier than the proof.

**Liveness and bounds (KLive, KHwLive, KHwProg, KBound*, KHwCycles, KHwSimN, KSafeN output).** Abandoned as they stand: they are false or empty under an arbitrary timer (§2.4). `T8ConsMsgAll` keeps taking `H_output_live` as a named hypothesis (statement unchanged, on `XS` from reset: to restate on `XSI` with `H_timer_fair` if E is done). Decision: do not start E and F before D; open them only if a liveness claim is wanted in the tcb. At closure the tcb says "liveness: named hypothesis", claiming no more.

**KResetN.** Recounted in D (the "26 steps" result is a boot fact, not an interrupt property).

## 5. Verification

This document compiles nothing. The default build (152 modules) is untouched. Check: `scripts/check-docs.py`.

## 6. Lot D: design review of `H_prol_irqoff` (2026-12-09, session `port-khw-d`)

**Finding: the hypothesis can only be proved by changing `SysInvQO`, not by tightening `ProlIrqU`.** `SysInvQO s := runsTo XSI s QOfin` requires reaching `QOfin` (`∃ k, GoodOQI k`) in finitely many steps for every line `b`. After an interrupt taken in the prologue the system goes through the consumer (0x3000), the relay (0x1C00), then the producer resumes **in the prologue** (`QInfoAX`), where `b` may fire again at once; the infinite branch (an interrupt at every resumption) never meets `QOfin`, because (i) a context saved at a `ProlPc` pc (0x2000..0x202c) is not a `PCtxW` (`ProdPcOK` starts at 0x2030: `r8` does not exist yet), so `QIfld` fails, and (ii) the tuple `(1, f, 0x3000, f, 0x1C00, f, 0, 0)` is not in `RL`. In the ordinary case (producer interrupted after the first send) the arrival state is in `QOfin` immediately, hence `runsTo` succeeds; here it is not. Tightening `ProlIrqU` to reachable states changes nothing: the obstruction is in the goal, not in the set of `u`. (The defect is not mechanised as a refutation; the argument is structural, from reading `KOutQO.good2L_pre_armedQIFI`, `KOutQJ.autoQI_irq`, `KOutQN.irq_post_autoQI`.)

**The right invariant.** `QOfinD := QOfin ∨ AX0 ∨ AXs`, `SysInvQOD s := runsTo XSI s QOfinD`, where:
- `AX0`: producer current in the prologue, before the first send: `QInfoAX cs_img` plus `QQIF`; it contains the initial state.
- `AXs`: consumer (t = 1) or relay (t = 2) current, producer saved in the prologue (`ctxw ctxs 0 32 = pcZ n`, `ProlPc n`, saved registers with `ProlRegs`), log `outlog 0`, empty queues, tuple in `RchX t f cp f rp f 0 0`.

Tuples (module `proofs/kernel/KHwOutD.v`, **compiled, axiom-free**): `RLX0` = {`(0,f,0x3000,f,0x1C00,f,0,0)`, `(1,f,0x3000,f,0x1C00,f,0,0)`, `(2,f,0x3068,f,0x1C00,f,0,0)`}, none in `RL` (`RLX0_not_in_RL`); `RchX_nxt`: an interrupt-free turn leads into `RL ++ RLX0`; `RchX_irq`: a lost producer turn maps `RchX 0` to `RchX 1`; `init_in_RchX`, `RchA_RchX`: non-vacuity on the initial state (`init_not_in_RL` bypassed).

Transitions to prove: `AX0` →(interrupt)→ `AXs` t=1; `AX0` →(first send)→ `QOfin` (exists: `KUConProlQI.case_QPSAX`, `prolA_preQIFX`); `AXs` t=1 → `AXs` t=2 (`nxt`: `(2,f,0x3068,f,0x1C00)`); `AXs` t=2 → `AX0` with `RchA cp rp` (`(0,f,0x3068,f,0x1C10,f,0,0)` is the first line of `RL`). The final result follows without `H_prol_irqoff`: `hinvQOD_reset` (the initial state is already in `AX0`), `sysinvQOD_step`, `sysinvQOD_log`, then `hw_system_Q_out` with no hypothesis; lots A and C plug back in by renaming `HInvQO` to `HInvQOD`.

**Remaining (hand-over state; none of the following is written):**
1. `irq_post_AXs`: the interrupt entry on `QInfoAX` leads to `AXs` t=1. Model: `KOutQJ.autoQI_irq` (l.69) and `KOutQN.irq_post_autoQI` (l.283); the `IrqBody`/`IrqExtra` contracts are already supplied by `irq_obligation` (see `KOutQO.good2L_pre_armedQIFI`, `irq` branch); the producer `PCtxW` field is replaced by the prologue context.
2. Consumer and relay turns from `AXs`: copies of `KOutQL.cons_next` (l.209) and of the relay lemma, with the producer datum replaced; the `UT`s are those of `KHwOutQ.good2L_pre_offQIF` (consumer branch, l.171).
3. Producer resumption: from the relay's arrival state, `QInfoAX` (`PmpAny`, `UHi`, `NextPc`, `ProlRegs` from the saved context); then `prolA_QO` without `HP` (interrupt → 1, send → `QOfin`).
4. `sysinvQOD_step` (model `KHwOutQ.sysinvQO_step`, l.224), `sysinvQOD_log` (l.265), `hinvQOD_*`, `hw_system_Q_out_D`, `Print Assumptions`.
5. Second part: `KResetN` recounted (`KernelBootN`, `KResetN.boot_RTN`, 26 steps, entry stub 0xDC): not started.
Estimate: 3 to 4 sessions; the `AXs` turns module is the heaviest (Qed of 10 to 30 minutes).

**Hand-over 2 (2026-12-09, session `port-khw-d` bis, context at 200k).** Done and compiled (commit `bc84a50`, `proofs/kernel/KOutQD.v`, no axiom): `ProdSavedX ctxs` (producer saved before its first send: `PCtxW` at 0x2030..0x2074, site 0x2074, index 0, or `PrologCtx`), `QXfld`, `AXsInfo`, `AXs s := QQIF cs_img s ∧ AXsInfo s`, and `irq_post_AXs_fld` (`IrqExtra` contract + old-state fields + `ProdSavedX ctxs'` ⇒ `QXfld` at process 1). Design finding: an interrupt at 0x2030..0x2074 saves a `PCtxW` (not `PrologCtx`); `PNode_ctx` (KUConProl l.355) gives the disjunction. On resumption: producer saved as `PCtxW` ⇒ arrival in `QOfin` (first `RL` row, `RchA`), saved as `PrologCtx` ⇒ arrival in `QInfoAX` (AX0).
**Remaining, in order**: (1b) `irq_AX0`: plug `irq_post_AXs_fld` into the irq branch of `prolA_QO`, replacing `UT_XSI_TAUP` by `KOutQO.UT_XSI_TAULHQI` with `Inv := PNode lg h0` (`KUConProl.pnode_step` l.316; `ProlNode_irq` l.325; `SavedFromSp` + `PNode_ctx` for `ProdSavedX`: `SavedFromSp` follows from `IrqBody` fields 11–13 and `IrqExtra` E1); model: `KOutQO` l.394–461; goal: `r_mtvm = 0 ∧ runsTo XSI (irq_entry u) QOfinD` via `runsToDone` on `AXs`. (2) consumer and relay turns from `AXs` (copies of `KOutQL.cons_next` l.209 and of the relay with `RchX`; `UT`s of `KHwOutQ.good2L_pre_offQIF` l.171; irq branch: an interrupt in consumer/relay stays `AXs` at the next process; `RchX_nxt`, `RchX_irq`). (3) producer resumption from the relay (`QInfoAX` from `PrologCtx`, `QOfin` from `PCtxW`). (4) `QOfinD`, `SysInvQOD`, `sysinvQOD_step/_log`, `hinvQOD_*`, `hw_system_Q_out_D`, `Print Assumptions`. Build: `~/pkd-c.sh Module` (copy `~/portkhw-d-kb`, 190 files, opam switch `riscv-verified`), WSL `bash -c`.

**Handover 3 (2026-12-09, session `port-khw-d` ter, context at 212 k).** Done, compiled, committed (axioms: `propositional_extensionality`, `functional_extensionality_dep` only): (1b) finished. `KOutQD2.v` (e41c768): `PNodeX lg h u` (prologue node, or `ProdNodeQ … 0x2074 0`: producer before its first send), `prolnodeX_succ`, `pnodeX_succ`, `pnodeX_step` (shape of `pnode_step`), `PNodeX_ctx : PNodeX → SavedFromSp ctxs u → ProdSavedX ctxs`. Finding: `PNode` alone is not enough (`ProdNode` fixes neither site 0x2074 nor index 0); the invariant is strengthened with `ProdNodeQ` (entry at 0x2030, s0 = 0). `KOutQD3.v` (ca1596b): `irq_AX0` — hypotheses = unfolded `QInfoAX` fields + `ArmedHW h0`, `CfgInj`, `PmpPc (getPc m0) h0`, `P` with `P t → mpmode t = Machine ∧ TrapAny (phase_log …) h0 t`, `PC … s0 u`, `UT u P`, `Unch/NN/AlPc/LogSame/MemLo/MemHi u`, `PNodeX (getLog m0) h0 u`, `irq_taken b u`; conclusion `r_mtvm (mpcsrs u) = 0 ∧ runsTo XSI (irq_entry u) AXs`. At the call site (in `prolA_QOD`, to write): replace `UT_XSI_TAUP` by `KOutQO.UT_XSI_TAULHQI` with `Inv := PNodeX (getLog m0) h0` (step: `pnodeX_step`; entry `Inv s0`: `left; ProlNode` from `n`, `Hrg`, `HEc`, `HUst`), `P` = `HUT` of `prolA_QO` (KHwOutQ l.373), `HPP` by `TrapAny_mode`, `HPc0` by `node_pmppc_A`.
**Remaining, in order**: (2) consumer and relay turns from `AXs` (copies of `KOutQL.cons_next` l.209 and the relay, `RchX`, `RchX_nxt`, `RchX_irq`; `UT` of `KHwOutQ.good2L_pre_offQIF` l.171; an interrupt in the consumer/relay stays `AXs` at the next process); (3) producer resumption (`PrologCtx` ⇒ `QInfoAX`/AX0, `PCtxW` (site 0x2074, index 0) ⇒ `QOfin`); (4) `AX0 := QInfoAX ∧ QQIF` (check QQIF on the initial state: `IrqOffI` is false at boot, read `GoodOffCL` first), `QOfinD`, `SysInvQOD`, `prolA_QOD` (irq branch: `irq_AX0`; send branch: as `prolA_QO`), `sysinvQOD_step/_log`, `hinvQOD_*`, `hw_system_Q_out_D`, `Print Assumptions`. Build: `MSYS_NO_PATHCONV=1 wsl -d Ubuntu-24.04 -- bash -c '~/pkd-c.sh Module'`; the `.vo` of KOutQD, KOutQD2, KOutQD3 are in `~/portkhw-d-kb`. Pitfall: `subst t` after destructing `IrqBody` before using `HCKN`; explicit predicate in `ex_intro` for `node_pmppc_A`.
