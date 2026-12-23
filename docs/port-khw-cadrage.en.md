# Porting the KHw family to the interrupt-aware invariant: scoping

[Français](port-khw-cadrage.md) · **English**

Status: port done (2026-12-11), result in §8. §0 to §7 are the scoping of 2026-12-09 (`main` = 41ebf16); nothing is proved there; lemma names were found by grep on `proofs/kernel`, estimates are orders of magnitude. Context: [tcb.en.md](tcb.en.md) (T16), [tcb-journal.en.md](tcb-journal.en.md), the `DEFAULT_EXCLUDE` list of `scripts/kernel-build.sh`.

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
| KBoundSys (160 l), KBoundDischarge (145 l), KHwCycles (119 l) | `Bounded`, `KernelBound`, `output_char_cycles_final` (≤ `12·(17+Bk)` steps), `hw_char_cycles` (≤ `9·37 440` cycles per phase of the program on the image without interrupts, hardware hypothesis `Hgap_K`) | KSafeN, KLive, KHwSimN | **A** without a timer hypothesis (§4); replace by a statement under a named hypothesis on the timer period, if wanted. |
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

**Batch A (2026-12-09): done.** `proofs/kernel/KHwSysQ.v`: `p4sysQ`, `p4sysQ_refines`, `sys_transferQ`, `hw_system_Q_sys` (on `HInvQI`), `hw_output_Q_sys` (on `HInvQO`, under `H_prol_irqoff`); non-vacuity `hinvQI_kreset`, `hinvQO_kreset`. Added to the default build.

Value/cost order: A → C (without `HP`) → B → D → end; E and F only on decision (see §4). Batches A, B, C are independent of D. Total A–D + end: 8 to 12 sessions; with E–F: 13 to 19.

Fate of modules at the end: the replaced ones (KHwIrq, KHw, KHwOut, KHwIso) stay in the tree under an "OBSOLETE: replaced by…" header and in `DEFAULT_EXCLUDE` (tag `avant-fusion-irq-2026-12-09` keeps their compilable state); E/F ones likewise if abandoned. None is deleted.

**Batch C status (branch port-khw-c).** Done, compiled against a copy of a fresh kernel build, no original module modified or excluded family imported: `KSpecRunQ.v` (`spec_run_inv_Q`, `spec_run_output_Q` on `HInvQO`) and `KServedQ.v` (`SysInvQOD`/`HInvQOD`, `sysinvQOD_step`, non-vacuity `hinvQOD_reset`, `hw_served_Q`). Only added hypothesis: `H_prol_irqoff`. Axioms: those of the originals (extensionality). No `run1_irq` or `KIrqMem` needed: interrupt entry leaves memory and xaddrs untouched, other steps go through `sat_unch` then `sat_dom`.

## 4. Positions

**`H_prol_irqoff`.** Keep it named until batch D, then prove it (batch D, 3 to 5 sessions). Reasons: (i) all other batches ignore it (isolation, NI, memory, system); it only blocks the log; (ii) it is honest and bounded: it does not say "no interrupt" but `SysInvQO` at the interrupt entry, on the `ProlIrqU` path; (iii) it also covers states conforming to the path but unreachable, so it may be too strong and proving it as is may fail: the first move of batch D is to **tighten** `ProlIrqU` to states reachable from `QInfoAX cs_img`, then extend `RL` with the initial tuple and the prologue tuples (new case in `QIfld`, producer step from the prologue nodes). Rejected alternative: change the boot stub to arm `mie` after the first send (removes `HP` by construction): changes the image (`KImageWords`, hex, 174 T8 files, relay tables), costlier than the proof.

**Liveness and bounds (KLive, KHwLive, KHwProg, KBound*, KHwCycles, KHwSimN, KSafeN output).** Abandoned as they stand: they are false or empty under an arbitrary timer (§2.4). `T8ConsMsgAll` keeps taking `H_output_live` as a named hypothesis (statement unchanged, on `XS` from reset: to restate on `XSI` with `H_timer_fair` if E is done). Decision: do not start E and F before D; open them only if a liveness claim is wanted in the tcb. At closure the tcb says "liveness: named hypothesis", claiming no more.

**KResetN.** Recounted in D (the "26 steps" result is a boot fact, not an interrupt property).

## 5. Verification

This document compiles nothing. The default build (152 modules) is untouched. Check: `scripts/check-docs.py`.

## 6. Batch B: done (branch `port-khw-b`)

Module `proofs/kernel/KHwLQ.v`, compiled on the reference clone (152 modules); axioms of `hw_system_abs_Q` and `hw_system_ni_Q`: `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` (the usual three).

- **Abstract link**: `QQI cs_img` already contains `QQL cs_img` (each branch carries `AbsRun imgP cs_img _`); `hinvQI_QL : HInvQI → HInvQL` and `hw_system_abs_Q` (both invariants on the `p4mm` trace from reset). `KStepIF.hw_system_Q_abs` already existed for `HInvQL` alone.
- **Non-interference**: `UTI g P` is `UT` with the permissive step `XSI` (any timer line `b`); `uti_ni` generalises `ut_ni`: `MRel` is preserved by `irq_entry` (it writes only CSRs and pc). `NIPhaseQ`, `GoodNQ := QQI cs_img ∧ NIPhaseQ`, `SysInvNQ`, `HInvNQ`, `hw_system_ni_Q`; `NIPhaseQ` holds in every `QQL` state (`qql_csr`, `niQ_of`), unconditionally.
- **Exact statement, not weakened**: for every user execution from `g`, interrupted or not (same `b` on both sides), the execution from `g` with the other process's memory replaced has a counterpart, at the first machine-mode state (trap or interrupt entry): same log, registers, pc, CSRs, memory equal on the accessible region. The interrupt instant does not depend on memory (the timer is not read from memory). Gap with `KHwNI`: none, except that the phase also ends at an interrupt entry. The handler (M mode) is covered by `PhaseIso` (already in `QQI`), not by read NI.
- Non-vacuity: `hinvQI_nonvac`, `hinvNQ_nonvac` on the real reset state.

**KHw port, lots A-B-C (2026-12-10, batch branches merged).** Modules: `KHwSysQ` (`hw_system_Q_sys`, `hw_output_Q_sys`), `KHwLQ` (`hw_system_abs_Q`, `hw_system_ni_Q`), `KSpecRunQ` (`spec_run_inv_Q`, `spec_run_output_Q`), `KServedQ` (`hw_served_Q`, `hinvQOD_reset`), on the invariant with interrupts. Compiled together (now in the default build, `scripts/kernel-build.sh`), rc = 0, no `Admitted`. Axioms: KHwSysQ and KHwLQ `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`; KSpecRunQ and `hinvQOD_reset` the first two only, `hw_served_Q` all three. Remaining named hypothesis: `H_prol_irqoff` (batch D, not done). Liveness: named hypothesis. Replaced modules (KHwSys, KHwL, KServed, KSpecRun...) stay in `DEFAULT_EXCLUDE`. Not yet checked in a fresh clone nor in `kernel-build.sh` (batch Fin).

## 7. Lot D: design review of `H_prol_irqoff` (2026-12-09)

**Finding: the hypothesis can only be proved by changing `SysInvQO`, not by tightening `ProlIrqU`.** `SysInvQO s := runsTo XSI s QOfin` requires reaching `QOfin` (`∃ k, GoodOQI k`) in finitely many steps for every line `b`. After an interrupt taken in the prologue the system goes through the consumer (0x3000), the relay (0x1C00), then the producer resumes **in the prologue** (`QInfoAX`), where `b` may fire again at once; the infinite branch (an interrupt at every resumption) never meets `QOfin`, because (i) a context saved at a `ProlPc` pc (0x2000..0x202c) is not a `PCtxW` (`ProdPcOK` starts at 0x2030: `r8` does not exist yet), so `QIfld` fails, and (ii) the tuple `(1, f, 0x3000, f, 0x1C00, f, 0, 0)` is not in `RL`. In the ordinary case (producer interrupted after the first send) the arrival state is in `QOfin` immediately, hence `runsTo` succeeds; here it is not. Tightening `ProlIrqU` to reachable states changes nothing: the obstruction is in the goal, not in the set of `u`. (The defect is not mechanised as a refutation; the argument is structural, from reading `KOutQO.good2L_pre_armedQIFI`, `KOutQJ.autoQI_irq`, `KOutQN.irq_post_autoQI`.)

**The right invariant.** `QOfinD := QOfin ∨ AX0 ∨ AXs`, `SysInvQOD s := runsTo XSI s QOfinD`, where:
- `AX0`: producer current in the prologue, before the first send: `QInfoAX cs_img` plus `QQIF`; it contains the initial state.
- `AXs`: consumer (t = 1) or relay (t = 2) current, producer saved in the prologue (`ctxw ctxs 0 32 = pcZ n`, `ProlPc n`, saved registers with `ProlRegs`), log `outlog 0`, empty queues, tuple in `RchX t f cp f rp f 0 0`.

Tuples (module `proofs/kernel/KHwOutD.v`, **compiled, axiom-free**): `RLX0` = {`(0,f,0x3000,f,0x1C00,f,0,0)`, `(1,f,0x3000,f,0x1C00,f,0,0)`, `(2,f,0x3068,f,0x1C00,f,0,0)`}, none in `RL` (`RLX0_not_in_RL`); `RchX_nxt`: an interrupt-free turn leads into `RL ++ RLX0`; `RchX_irq`: a lost producer turn maps `RchX 0` to `RchX 1`; `init_in_RchX`, `RchA_RchX`: non-vacuity on the initial state (`init_not_in_RL` bypassed).

Transitions to prove: `AX0` →(interrupt)→ `AXs` t=1; `AX0` →(first send)→ `QOfin` (exists: `KUConProlQI.case_QPSAX`, `prolA_preQIFX`); `AXs` t=1 → `AXs` t=2 (`nxt`: `(2,f,0x3068,f,0x1C00)`); `AXs` t=2 → `AX0` with `RchA cp rp` (`(0,f,0x3068,f,0x1C10,f,0,0)` is the first line of `RL`). The final result follows without `H_prol_irqoff`: `hinvQOD_reset` (the initial state is already in `AX0`), `sysinvQOD_step`, `sysinvQOD_log`, then `hw_system_Q_out` with no hypothesis; lots A and C plug back in by renaming `HInvQO` to `HInvQOD`.

## 8. Result (2026-12-11)

Batches A, B, C and D done, merged into `main`; E and F not started (liveness: named hypothesis `H_output_live`).

- **Batch D.** `H_prol_irqoff` is no longer a hypothesis: `SysInvQOD s := runsTo XSI s QOfinD`, `QOfinD := QOfin ∨ AX0 ∨ AXs` (producer in the prologue before the first send). Modules `KHwOutD` (tuples), `KOutQD`…`KOutQD11` (interrupt entry on `QInfoAX`, consumer and relay turns from `AXs`, producer resumption, `sysinvQOD_step_ok`, `sysinvQOD_log_ok`), `KOutQD12` (`HInvQOD`, `hinvQOD_reset`, `hinvQOD_step`, `hinvQOD_log`, `hw_system_Q_out_D`: same statement as `hw_system_Q_out`, without `H_prol_irqoff`).
- **Intermediate designs.** `ArmedC` replaces `ArmedS` in the relay ([port-khw-conception-armed.en.md](port-khw-conception-armed.en.md)); `CtxAllS0` at the initial state ([port-khw-conception-ctxalls0.en.md](port-khw-conception-ctxalls0.en.md)).
- **Boot.** `KResetND`: `reset_boot_stepsD` (`runsToN XS 26 s BootDoneD`, boot code 0xD8: the 0xDC of §0 was inaccurate), `boot_sysinvQOD_N` (`BootDoneD` → `SysInvQODC`). `KResetN.v` is unchanged.
- **Axioms** (`Print Assumptions`): `hw_system_Q_out_D` `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`; `KResetND` the first two. None added, no `Admitted`.
- Build in a fresh clone (2026-12-12): 175 modules, 0 failures, 19 excluded (`IrqOff` family, `DEFAULT_EXCLUDE` unchanged). Details: [tcb-journal.en.md](tcb-journal.en.md).
