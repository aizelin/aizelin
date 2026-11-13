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
| T4 | Yosys, RTL → gates | open, mitigated | synthesis proved step by step, from the circuit read by Yosys to the final netlist; decomposition of the multiplier included; reading of the processor's Verilog, of `system.v`, `ecp5_top.v` and of the memories (`system.v`, `RegFile.v`) cross-checked by Icarus Verilog, meaning of the `* / %` operators cross-checked by simulation; models of the RAM and multiplier blocks compared, on the netlist's modes, with a reference written here; still assumed: the manufacturer's documentation these models derive from, the stubs of the memory bodies (cross-checked by simulation only) and the `techmap`/`autoname` passes |
| T5 | nextpnr, bitstream, FPGA | open, point of attention | placed-and-routed netlist equivalent to Yosys's (flip-flop by flip-flop, under a cell semantics written here) and simulated over 12,000,000 cycles, bitstream read back and re-encoded identically; no board trial |
| T6 | Peripherals | open, mitigated | `system.v` verified with SymbiYosys and composed with `mkTop.v`; in Rocq, a Kami model of the memory system (two-slot queues, RAM, ten registers) refines `iom ++ mm` and `hw_system_sys` carries the theorem over; the link between this model and `system.v` is not mechanised |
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
| `KHw.hw_system`, `KHwL.hw_system_abs`, `KHwIso.hw_system_iso`, `KHwOut.hw_output`, `KHwLive.hw_output_live`, `KHwProg.p4mm_output_progress`, `KHwProg.hw_output_progress` | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` |
| `KFinalC.system_from_reset_C` (software part, from the reset state), `KLive.system_output_live` | `propositional_extensionality`, `functional_extensionality_dep` (they come from the bedrock2 compiler) |

These are the three standard axioms of classical logic and extensionality, accepted. `scripts/kernel-build.sh` prints the `Print Assumptions` of every statement; they are to be re-read at every change of version of bedrock2, Kami or Rocq. Raw records: [tcb-journal.en.md](tcb-journal.en.md), `docs/axioms/`.

## Other assumptions, outside the gaps

- The memory initialised with the image: `img_mem` is the transcription of `program0..3.hex` into Coq by `scripts/hex-to-coq.py`, checked (`--check`, replayed by `scripts/demo.sh`), not proved.
- The timer wire is an **oracle**: the theorems hold whatever the timer does; `mip.MTIP` reads 0.
- Isolation between processes: no execution writes into the other's RAM (`KHwIso.hw_system_iso`); the confinement of reads and of fetch is a local lemma about the PMP (`user_load_confined`, `user_fetch_confined`), not a statement about the execution; the consumer may write the whole range `[0x6000, 0x10013000)` (its stack and the port, nothing else is wired there).
- The abstract model `KIso` assumes that an abstract user step only changes the context of the current process (`CUser`).
- What T4 still assumes (dated detail in [tcb-journal.en.md](tcb-journal.en.md)): (1) the manufacturer's public documentation the `DP16KD` and `MULT18X18D` models derive from (physical organisation, `INITVAL` order, 9th bit, write behaviour, signed product), never confronted with silicon or a Lattice model: the repository's model and the reference written here agree on the netlist's modes (`scripts/t4-blocs.sh`) and, for `MULT18X18D`, for all inputs (`scripts/t4-mul-preuve.sh`, Rocq; the translation of the two Verilog modules into integer equations is done by hand), not on what the chip does; the `DP16KD` model is also proved equal to the reference, for any input sequence and any initial contents, in both modes of the netlist (A at width 2; widths 4/4 with read-before-write; `scripts/t4-dp-formal.sh`, SymbiYosys, induction; instrumented copies of both models cross-checked against the originals by simulation; one fixed `INITVAL` draw, collision of two ports on one word excluded, `RST` at 0; four faults injected into the model, all refuted) and `RegFile.v` is proved to read what it wrote on its five ports (`scripts/t4-regfile-formal.sh`, z3); (2) the models of the `TRELLIS_*` cells and those of the routed netlist ([fpga-postpnr-sim.en.md](fpga-postpnr-sim.en.md)); (3) the bodies of `ram` (`system.v`) and `RegFile.v`, register initial values and the meaning of the `* / %` operators, cross-checked by random simulation (`t4-lecteur-sim.sh`, `t4-ops.sh`), not by formal equivalence; (4) the `techmap`/`simplemap`/`dffunmap`/`memory_collect` passes, `autoname`, the distributivity lemma of the multiplier decomposition; (5) Icarus Verilog, Verilator, ABC and Yosys themselves, unverified tools; (6) the zero-divisor case, not compared; (7) outside T4: `bsc` (T3), `nextpnr` and the bitstream flow (T5).
- Deliberate deviations from the ISA: `wfi` is a nop (illegal only in S mode with TW = 1, a mode the core does not have), direct `mtvec` only, no S mode, no NA4/NAPOT PMP modes nor lock bit, `mcycle`/`minstret` read 0; `sfence.vma` is illegal.
