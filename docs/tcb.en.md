# Trusted base (TCB) and known gaps

[Français](tcb.md) · **English**

This document lists everything the final theorem **assumes without proving it**. A gap stays here until it is closed by a proof or an independent check; a commit that opens or closes a gap modifies this file and [tcb-journal.en.md](tcb-journal.en.md) in the same revision. We never write “verified end to end” without citing the list of axioms below.

## In short

Status on 2026-11-10. One line per gap; the dated detail, with commands and measurements, is in [tcb-journal.en.md](tcb-journal.en.md).

| # | Gap | Status | In one sentence |
|---|---|---|---|
| T1 | Rocq's kernel, extraction | assumed | `rocqchk` accepts the whole context of the theorem; no independent second kernel |
| T2 | Is the ISA specification the official ISA? | open, mitigated | cross-checked against QEMU and Sail (55 tests, 1,000 programs); `mcycle`/`minstret` read 0 |
| T3 | Kami → Bluespec → `bsc` → Verilog | open, mitigated | 24 rules out of 24 equal to Kami's, text read back by a SystemVerilog semantics in Rocq; that semantics, the wiring of the comparisons, `bsc`, Yosys and the extracted OCaml code remain |
| T4 | Yosys, RTL → gates | open, mitigated | synthesis proved step by step, from the circuit read by Yosys to the final netlist; decomposition of the multiplier included; reading of the processor's Verilog cross-checked by Icarus Verilog; still assumed: the reading of `system.v` and `RegFile.v` and the models of the RAM and multiplier blocks |
| T5 | nextpnr, bitstream, FPGA | open, point of attention | placed-and-routed netlist equivalent to Yosys's (flip-flop by flip-flop, under a cell semantics written here) and simulated over 12,000,000 cycles, bitstream read back and re-encoded identically; no board trial |
| T6 | Peripherals | open, mitigated | `system.v` verified with SymbiYosys and composed with `mkTop.v`; in Rocq, a Kami model of the memory system (two-slot queues, RAM, ten registers) refines `iom ++ mm` and `hw_system_sys` carries the theorem over; the link between this model and `system.v` is not mechanised |
| T7 | CompCert outside its proof, assembler, linker | partial | validator on the two binaries |
| T8 | CompCert's `Asm` semantics not related to riscv-coq | open | bypassed: the proof is about the machine code; the Asm CompCert emitted for the two programs' `main` is checked equal to the bytes decoded by riscv-coq ([t8-compcert-riscv-coq-cadrage.en.md](t8-compcert-riscv-coq-cadrage.en.md)); the Asm semantics is still not linked |
| T9 | CompCert ↔ kernel calling convention | partial | register footprint proved and compared with CompCert; the rest is T8 |
| T10 | Clock, power, physical faults | assumed | outside the model |
| T11 | Kami pipeline proofs disabled upstream | closed (2026-10-10) | re-enabled and repaired |
| T12 | Four lemmas admitted upstream | closed (2026-10-10) | proved |
| T13 | `system.v` RAM ≠ Kami's memory | closed (2026-10-25) | fixed at the source |
| T14 | Progress of the processor | closed at the Kami level (2026-10-27); cycle bound: conditional (2026-11-13) | proved in Kami steps; on the generated Verilog, a retirement at least every 9 cycles (SymbiYosys induction, **not a Rocq theorem**). **Bound obtained**: `KSafeN.output_char_steps_img` (a theorem about the specification, no hardware hypothesis: one more character in at most 12,480 steps) and `KHwCycles.hw_char_cycles`: for a run of the `p4mm` processor (`cyc`: any monotone assignment of a clock cycle to each Kami step, several steps possibly sharing a cycle; the theorem holds for every assignment satisfying `Hgap_K`), from a state related to a machine above a `GoodO k` shadow, one more character is written (meaning: a `GoodO (k + 1)` shadow machine related by `RR`; the link with the write on the port goes through `traces_related` and the log, `KHwOut`) at most `9 · 12,480 = 112,320` cycles later (measured: 4,255 cycles per character). **Remaining named hypotheses**: `LoadedStable`: proved (`KamiHwLoaded.loaded_stable`, 2026-11-14, two standard axioms); `Hgap_K` (a retiring rule fires in every 9-cycle window: the SymbiYosys property, whose `f_retire`/`processLd` alignment is still to be written, valid while no request targets an address `system.v` does not serve, lot 5.4); the trace is a run of `p4mm` with its cycles (T3, T6, outside Rocq); start from a good state: `boot.s` is counted in steps (23, lot 5.5 a); loading (≈ 4,105 cycles) is bounded by a SymbiYosys property on the Verilog (at most 4 · (2 · 4096 + 2) cycles, `full_load_prove`, lot 5.5 b), not linked in Rocq; the timer is an oracle (the bound holds for any value, interrupts being disabled in the shadow machine). To discharge each hypothesis (table with estimates) and plan of lots (6 to 10 weeks in all, 5.1 to 5.5 done; `Hgap_K` reduced to a single statement `HgapHw` (SymbiYosys property on Kami's rule set + T3/T6 link), 3 to 5 weeks, not started): [t14-borne-cycles.en.md](t14-borne-cycles.en.md) |

## Rocq axioms

| Theorem | Axioms |
|---|---|
| `end2end_lightbulb` (bedrock2's lightbulb demo, after T11 and T12) | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` — no non-standard axiom, no admitted lemma (the published tree had `cheat` and 4 `Admitted`) |
| `KamiPrivEnd.p4mm_priv_sound`, `kamiStep_priv_sound` (T-priv: a step of the hardware is a step of the privileged specification) | `functional_extensionality_dep`, `eq_rect_eq` |
| `KHw.hw_system`, `KHwL.hw_system_abs`, `KHwIso.hw_system_iso`, `KHwNI.hw_system_ni`, `KHwOut.hw_output`, `KHwLive.hw_output_live`, `KHwProg.p4mm_output_progress`, `KHwProg.hw_output_progress` | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` |
| `KFinalC.system_from_reset_C` (software part, from the reset state), `KLive.system_output_live` | `propositional_extensionality`, `functional_extensionality_dep` (they come from the bedrock2 compiler) |

These are the three standard axioms of classical logic and extensionality, accepted. `scripts/kernel-build.sh` prints the `Print Assumptions` of every statement; they are to be re-read at every change of version of bedrock2, Kami or Rocq. Raw records: [tcb-journal.en.md](tcb-journal.en.md), `docs/axioms/`.

## Other assumptions, outside the gaps

- The memory initialised with the image: `img_mem` is the transcription of `program0..3.hex` into Coq by `scripts/hex-to-coq.py`, checked (`--check`, replayed by `scripts/demo.sh`), not proved.
- The timer wire is an **oracle**: the theorems hold whatever the timer does; `mip.MTIP` reads 0.
- Isolation between processes: no execution writes into the other's RAM (`KHwIso.hw_system_iso`) and, in every user phase of the execution, nothing the process reads or executes depends on memory outside its region (`KernelUserNI.user_phase_ni`, `KHwNI.hw_system_ni`: non-interference; a generic proof about `run1` in U mode, valid for any user code the PMP confines; replayed in a fresh tree on 2026-11-12). Left outside the statement: chaining two complete runs of the system that differ only in the other process (what `Related` asks for in `KIso.isolation_concrete`), and the non-interference of the kernel cycle (it only accesses its footprint `Fk`, below `pr_lo`, by the frame rule of `compiler_correct_wp`, but this is not written as a non-interference statement).
- The consumer may write the whole range `[0x6000, 0x10013000)` (268,488,704 bytes); only 8,204 are wired there: its stack (8,192) and three GPIO registers (12), of which only the port `0x1001200c` is written by the binaries. Tightening it takes hardware with six TOR entries or with NA4/NAPOT ([c4-isolation-memoire.en.md](c4-isolation-memoire.en.md) §15); nothing is changed.
- `CUser`, in `KIso`, is no longer a hypothesis: each phase of the execution builds the `CUser` step with its premises proved (`KChain8`, `entry_outside`), so `KHwL.hw_system_abs` and `KHwNI.hw_system_ni` do not assume it. What remains of modelling: the abstract action of a phase is `Compute` (local state = the saved word a1); `user_phase_obs_ni` establishes that registers, pc and log at the trap depend only on the process's region, but carrying this to the equality of the `Related` actions of two complete runs is not written. For the two binaries of the repository, `KTwoRun.phase_acts_canon` and `good2_stepC` (2026-11-13) show that the abstract actions of a phase are fixed by the resume point, s0 and a1 at the start (a1 at the `yield` `ecall`s: `ValsAt`); `KSafeGWA`, `Good2` and `good2_stepW` are written for every program that provides the `UCon` contract (`KUCon`: resume invariant, stopping sites, phase theorem `user_ut`; `KUConImg.UC_img` proves it for the two binaries); another program's `user_ut` proof, `KOut` and `KTwoRun` remain to be written for it. Detail: [c4-isolation-memoire.en.md](c4-isolation-memoire.en.md) §16.
- Deliberate deviations from the ISA: `wfi` is a nop (illegal only in S mode with TW = 1, a mode the core does not have), direct `mtvec` only, no S mode, no NA4/NAPOT PMP modes nor lock bit, `mcycle`/`minstret` read 0; `sfence.vma` is illegal.
