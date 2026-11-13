# Trusted base (TCB) and known gaps

[Français](tcb.md) · **English**

This document lists everything the final theorem **assumes without proving it**. A gap stays here until it is closed by a proof or an independent check; a commit that opens or closes a gap modifies this file and [tcb-journal.en.md](tcb-journal.en.md) in the same revision. We never write “verified end to end” without citing the list of axioms below.

## In short

Status on 2026-11-10. One line per gap; the dated detail, with commands and measurements, is in [tcb-journal.en.md](tcb-journal.en.md).

| # | Gap | Status | In one sentence |
|---|---|---|---|
| T1 | Rocq's kernel, extraction | assumed | `rocqchk` accepts the whole context of the theorem; no independent second kernel |
| T2 | Is the ISA specification the official ISA? | open, mitigated | cross-checked against QEMU and Sail (55 tests, 1,000 programs); equivalence proved with the Sail model in Rocq, decoding included, for 37 RV32IM instructions out of 57 (29 computational ones, the six conditional branches, JAL and JALR, the last eight with an aligned target), plus 8 memory accesses (`LW`, `LB`, `LBU`, `LH`, `LHU`, `SW`, `SB`, `SH`) with decoding chained (`full_*`), M mode without PMP (`rel` does not link the CSRs: [scoping](spec-sail-preuve-cadrage.en.md)): 45 of 57, 12 remaining (6 privileged, 6 Zicsr); `mcycle`/`minstret` read 0 |
| T3 | Kami → Bluespec → `bsc` → Verilog | open, mitigated | 24 rules out of 24 equal to Kami's, text read back by a SystemVerilog semantics in Rocq; that semantics, the wiring of the comparisons, `bsc`, Yosys and the extracted OCaml code remain |
| T4 | Yosys, RTL → gates | open, mitigated | synthesis proved step by step, from the circuit read by Yosys to the final netlist; decomposition of the multiplier included; reading of the processor's Verilog cross-checked by Icarus Verilog; still assumed: the reading of `system.v` and `RegFile.v` and the models of the RAM and multiplier blocks |
| T5 | nextpnr, bitstream, FPGA | open, point of attention | placed-and-routed netlist equivalent to Yosys's (flip-flop by flip-flop, under a cell semantics written here) and simulated over 12,000,000 cycles, bitstream read back and re-encoded identically; no board trial |
| T6 | Peripherals | open, mitigated | `system.v` verified with SymbiYosys and composed with `mkTop.v`; the theorem's `iom`/`mm` modules are not extracted |
| T7 | CompCert outside its proof, assembler, linker | partial | validator on the two binaries |
| T8 | CompCert's `Asm` semantics not related to riscv-coq | open | bypassed: the proof is about the machine code |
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
| `SailEquivJump.equiv_BTYPE`, `SailEquivJump2.equiv_JAL`, `equiv_JALR` (T2: branches and jumps, aligned target, [scoping](spec-sail-preuve-cadrage.en.md)) | `functional_extensionality_dep` only |
| `SailEquiv.equiv_RTYPE`, `equiv_ITYPE`, `equiv_SHIFTIOP`, `equiv_UTYPE`, `equiv_MUL`, `equiv_DIV`, `equiv_REM` (T2: Sail model in Rocq = `exec_free`, [scoping](spec-sail-preuve-cadrage.en.md)) | `functional_extensionality_dep`; no axiom of the Sail model (the decoding `full_*` also mention the 68 uninterpreted functions of `rv32d`, without using them) |
| `KFinalC.system_from_reset_C` (software part, from the reset state), `KLive.system_output_live` | `propositional_extensionality`, `functional_extensionality_dep` (they come from the bedrock2 compiler) |

These are the three standard axioms of classical logic and extensionality, accepted. `scripts/kernel-build.sh` prints the `Print Assumptions` of every statement; they are to be re-read at every change of version of bedrock2, Kami or Rocq. Raw records: [tcb-journal.en.md](tcb-journal.en.md), `docs/axioms/`.

## Other assumptions, outside the gaps

- The memory initialised with the image: `img_mem` is the transcription of `program0..3.hex` into Coq by `scripts/hex-to-coq.py`, checked (`--check`, replayed by `scripts/demo.sh`), not proved.
- The timer wire is an **oracle**: the theorems hold whatever the timer does; `mip.MTIP` reads 0.
- Isolation between processes: no execution writes into the other's RAM (`KHwIso.hw_system_iso`); the confinement of reads and of fetch is a local lemma about the PMP (`user_load_confined`, `user_fetch_confined`), not a statement about the execution; the consumer may write the whole range `[0x6000, 0x10013000)` (its stack and the port, nothing else is wired there).
- The abstract model `KIso` assumes that an abstract user step only changes the context of the current process (`CUser`).
- Equivalence with the Sail model (T2, [scoping](spec-sail-preuve-cadrage.en.md)): it assumes the Sail 0.20.3 compiler (Rocq output), the hand-written functions of `riscv_extras.v` (read by the proof), the patch `patches/sail-riscv/0001` (two bookkeeping registers, `tdiv_int`/`tmod_int`) and the truncation of the output before `run_hart_active`; the jump theorems (`equiv_BTYPE`, `equiv_JAL`, `equiv_JALR`) hold on states where the target of a taken jump is aligned on 4 bytes (the exact no-trap condition on both sides: the misaligned-target trap is not compared) and, for `JAL`/`JALR`, where the next pc is the pc plus 4 (invariant set by the fetch, not proved for lack of a full step); CSRs and the full step are not covered. Loads: only LW is proved, in the read-capable interpreter `runm` (`SailMemAccess.runm_execute_LW`), **under these exact restrictions**: current privilege Machine, `mstatus.MPRV` = 0, `satp` Bare, no active PMP (all sixteen `pmpcfg` with A = OFF), readable PMA region, four-byte aligned address, `htif_tohost_base = None`, model without CLINT; no U mode, no active PMP, no misaligned load: this is **not** the real system case. `runm` is an interpretation choice for the `MemRead` effect (flat byte memory, little-endian, reads always succeed), not a property of the model; the link with the specification's memory is not stated yet.
- Deliberate deviations from the ISA: `wfi` is a nop (illegal only in S mode with TW = 1, a mode the core does not have), direct `mtvec` only, no S mode, no NA4/NAPOT PMP modes nor lock bit, `mcycle`/`minstret` read 0; `sfence.vma` is illegal.
