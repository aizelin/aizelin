# C7 — liveness of the output: the system actually writes the message (scoping, 2026-10-25)

[Français](c7-vivacite.md) · **English** — translation of the French document, which remains the reference.

> **Scope.** Holds for the version without interrupts (tag `v0.5-t9-abi`); not proved on the current image.

**Goal.** C6 (`KHwOut.hw_output`, [c6-sortie.en.md](c6-sortie.en.md)) is a safety property: the observed output is always a prefix of the repeated message, but nothing says that it moves forward. C7 proves that it does: from reset, for every `n`, **every execution** of the machine (privileged platform, not `XS` = one `run1`) reaches a state whose log equals `outlog n` — `n` characters written.

**Why it is true.** The automaton of `KOut` (six states A–F in this two-process version; three processes: see below) advances by one transition per phase (user phase then kernel cycle); the write happens on the transition D → E. Measure: the number of phases before the next write (D: 1; C: 2; B, F: 3; A, E: 4). Every phase without a write strictly decreases the measure; so at most four phases separate two writes, and every phase is finite (`UT`, `RT` are “every execution reaches”).

**Steps.**
1. `mu` (measure, from the pc of the current process); strengthened `auto_next`: the phase writes (`GoodO (k + 1)`) or keeps `k` while decreasing the measure.
2. `goodO_reach`: from `GoodO k`, every execution reaches `GoodO (k + 1)` (induction on the measure, `UT_XS`, `RT_XS`).
3. `system_output_live`: from reset, for every `n`, every execution reaches `GoodO n` (hence `logOf s = outlog n`).

**What C7 does not cover.** Liveness is proved on the specification machine (`run1`), not on the Kami processor: Kami's semantics (`Behavior`) imposes no fairness (a trace where no rule executes is allowed), and `p4mm_priv_sound` only links execution prefixes. Linking the progress of the pipeline to that of the specification would require a proof of progress of the processor, outside this work. The complement `KHwLive.hw_output_live` (below) nevertheless links liveness to every trace of the processor: whatever point the hardware is at, the rest of the output is unavoidable at the specification level; what is missing, and only that, is that the hardware actually executes instructions (gap T14 of [docs/tcb.md](tcb.en.md)). **Closed on 2026-10-27** at the level of Kami's semantics: `KHwProg.p4mm_output_progress` (T14.5, [t14-progres-pipeline.md](t14-progres-pipeline.en.md) §9) — every trace of the pipelined processor extends to a trace that writes at least `n` characters, for every `n`.

## Result (2026-10-25)

- `KOut.mu` / `muS`: the measure, from the pc of the current process (`mu_bounds`: between 1 and 4). Strengthened `auto_next`: without a write, `muS s' < mu pc`; **`KOut.goodO_step_m`**: from `GoodO k`, every execution makes a phase and reaches `GoodO (k + 1)`, or `GoodO k` with a strictly smaller measure (`goodO_step` is its weakening).
- `proofs/kernel/KLive.v`: `goodO_reach_m` (induction on the measure), **`goodO_reach`**: from `GoodO k`, every execution reaches `GoodO (k + 1)`; `goodO_reach_n`: `GoodO (n + k)`; **`system_output_live`**: from every reset state (pc 0, M mode, valid CSRs, defined registers, RAM = the image, empty log), for every `n`, every execution reaches `GoodO n`; **`system_output`**: from reset, `SysInvO` (hence, in every state reached, log `outlog j`, C6) **and**, for every `n`, every execution reaches a state with log `outlog n`.
- Axioms (`Print Assumptions`): `goodO_step_m`, `goodO_reach`, `system_output_live`, `system_output`: `propositional_extensionality`, `functional_extensionality_dep`.

“Every execution reaches” is `runsTo XS`: all the executions of the specification machine (not `run1`, normal outcomes and traps), in a finite number of steps; with `sat_step_nv` (every step has an outcome, C6), there is always at least one. The number of steps is not bounded by the statement (at most four phases per character with two processes, twelve with three).

## Complement: seen from the processor (`KHwLive.hw_output_live`, 2026-10-25)

**Question.** `system_output_live` starts from the reset of the specification machine. The Kami processor, however, is only linked to that machine trace by trace (`KHwOut.hw_output`): to each trace `t` of `p4mm` corresponds a machine `s` whose log is that of `t` (`outlog j`). What can be said about what follows?

**Answer** (`proofs/kernel/KHwLive.v`). `HInvO s` provides a shadow machine `s0` (same registers, memory, CSRs, mode and log; fewer executable addresses, `XLeM s0 s`) such that every execution from `s0` reaches a good state `GoodO k` (`SysInvO`). `sysinvO_live`: from there, for every `n`, every execution reaches `GoodO (n + k)` (`KLive.goodO_reach_n`). `runsTo_xle` carries an “every execution reaches” from the shadow machine to Kami's machine: every step of `s` is the corresponding step of `s0` (`KernelXLe.sat_xle`), and the log is the same (`XLeM_log`). Hence `hinvO_live`: from every state that satisfies `HInvO`, for every `n`, every execution reaches a state with log `outlog k`, `k ≥ n`.

**`hw_output_live`**: for every trace `t` of `p4mm` from power-on, there exist `t'`, `s`, `j` with `KamiLabelSeqR t t'`, `HInvO s`, `traces_related t' (getLog s)`, `getLog s = outlog j` (C6) **and**, for every `n`, `runsTo XS s (fun u => exists k, n <= k /\ getLog u = outlog k)`: whatever point the hardware is at, every execution of the specification from that point writes at least `n` characters, for every `n`. Axioms: `XLeM_log` none; `runsTo_xle`: `functional_extensionality_dep`; `sysinvO_live`, `hinvO_live`: `propositional_extensionality`, `functional_extensionality_dep`; `hw_output_live`: additionally `eq_rect_eq` (those of `hw_output`).

**What remained, and why.** The statement speaks of the executions of the specification from the linked machine, not of the future traces of the processor. To conclude that the hardware writes `n` characters, the processor must still execute instructions: Kami's semantics (`Behavior`) admits steps without a rule, and the refinement `p4mm_priv_sound` is an inclusion of traces, so a trace where the pipeline no longer moves is a legal trace. An unconditional liveness on the traces of `p4mm` is therefore false as such; the true form is “every trace extends to a trace that writes `n` characters” (absence of deadlock of the pipeline), which requires invariants on the rules of `p4mm`. That was gap **T14** of [docs/tcb.md](tcb.en.md), observed in simulation (703 characters in 3,000,000 cycles, `scripts/demo.sh`) and expected from the Bluespec scheduler (every enabled rule fires at every cycle), closed since at the level of Kami's semantics (above).

Verified from a fresh clone on 2026-10-25 (`~/risc-v-fresh12`: `c7-live` at `8728c4f`, 48 files, 0 errors, 24 min, full RTL demo; then `c7-hw` at `8a0aed4`, `kernel-build.sh` replayed in full, 49 files, 0 errors, 23 min, same axioms); details in [docs/tcb.md](tcb.en.md).

**With three processes** (branch `n3-etape2`, [scoping](n-processus-cadrage.en.md) §6): the `KOut` automaton has nine states (A–F plus GB, GD, GF for process 2) and the measure `mu` ranges from 1 to 6 (`mu_bounds`); the bounds become `6 (17 + Bk)` steps. With the three-process relay, added later, `mu` ranges from 1 to 12 and the bound is `12 (17 + Bk)` steps.
