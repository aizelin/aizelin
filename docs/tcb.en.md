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
| T6 | Peripherals | open, mitigated | `system.v` verified with SymbiYosys and composed with `mkTop.v`; in Rocq, a Kami model of the memory system (two-slot queues, RAM, ten registers) refines `iom ++ mm` and `hw_system_sys` carries the theorem over; the link with `system.v` is proved at 256, 512 and 1,024 bytes; 32 KiB by an uniformity argument, not mechanised ([t6-lien-systemv.en.md](t6-lien-systemv.en.md)): the model, printed to Bluespec by Kami and compiled by `bsc`, is compared cycle by cycle with the real `system.v` and `FIFO2` by a SymbiYosys miter (induction), under assumptions on the core proved on the real `mkTop.v` at 32 KiB only (they cannot be proved at these small sizes: the core's initial load reads the image in a burst beyond the window), so the three sizes check the memory link of an idealised core, not the complete system. Also assumed: the presentation step `t6-bsv-glue.py` and the “shift” form of the model (used at every size, compared with the original form by ABC at 256 bytes only); the data of store responses, left out of the miter (that the core ignores it is checked by `formal-ni.sh`, except that the single element of `rss` is the response of the awaited store: not mechanised); the correspondence between the RAM's initial image and the theorem's `memInit`; the values of the peripheral registers; liveness. The seventeen mutants and the ABC equivalence concern 256 bytes only (proof and cover: every size); replayed in a fresh clone at 256 and 512 bytes; the 1 KiB proof has not been replayed |
| T7 | CompCert outside its proof, assembler, linker | partial | validator on the two binaries |
| T8 | CompCert's `Asm` semantics not related to riscv-coq | open | bypassed: the proof is about the machine code; the Asm CompCert emitted for the two programs' `main` is checked equal to the bytes decoded by riscv-coq ([t8-compcert-riscv-coq-cadrage.en.md](t8-compcert-riscv-coq-cadrage.en.md)); the Asm semantics is still not linked |
| T9 | CompCert ↔ kernel calling convention | partial | register footprint proved and compared with CompCert; the rest is T8 |
| T10 | Clock, power, physical faults | assumed | outside the model |
| T11 | Kami pipeline proofs disabled upstream | closed (2026-10-10) | re-enabled and repaired |
| T12 | Four lemmas admitted upstream | closed (2026-10-10) | proved |
| T13 | `system.v` RAM ≠ Kami's memory | closed (2026-10-25) | fixed at the source |
| T14 | Progress of the processor | closed at the Kami level (2026-10-27) | proved in Kami steps; on the generated Verilog, a retirement at least every 9 cycles (induction); no bound in cycles on the system's output |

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
