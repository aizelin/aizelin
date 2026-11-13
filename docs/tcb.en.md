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
| T6 | Peripherals | open, mitigated | `system.v` verified with SymbiYosys and composed with `mkTop.v`; the theorem's `iom`/`mm` modules are not extracted |
| T7 | CompCert outside its proof, assembler, linker | partial | validator on the two binaries |
| T8 | CompCert's `Asm` semantics not related to riscv-coq | open, mitigated | bypassed: the proof is about the machine code; CompCert's internal Asm for the two programs' `main` (AST dumped by `ccomp -sdump`, Aizelin patch; the printer's text is cross-checked: identical) is checked equal to the bytes decoded by riscv-coq ([t8-compcert-riscv-coq-cadrage.en.md](t8-compcert-riscv-coq-cadrage.en.md)); every instruction form of the two programs is simulated against riscv-coq (registers, `pc`, memory, stack frame, external calls relative to a confined kernel contract, proved under hypotheses not yet tied to CompCert's binaries: see "Remaining before the review" in [t8-plan.en.md](t8-plan.en.md)) and the steps compose; concrete executions of `main` simulated over 12 steps (producer), 11 steps (consumer, no-message path) and, by recursion, over the producer and consumer loop rounds (the loops' end state `S'` is that of a CompCert execution, `runx_ok` is part of the conclusion; the consumer loop follows the "no message" path: it assumes an empty queue at every receive, which the composition does not establish); RV32IM integer forms of the expansion simulated except `mul*`/`div*`/`rem*`, `lb`/`lh`/`lhu`/`lw`, `sb`/`sh` and `Ploadsymbol_high`; L1 ∘ L2 ∘ L3 composition not stated; the L1 theorems (`stepsE`, `sim_runx`, loops) are stated with the contract `ecall_contract`, which the kernel does not guarantee for a memory one of whose blocks overlaps the kernel's memory: the per-memory contract derived from the kernel's confined contract (`ecall_contract_at`, `stepsEc`, `sim_runx_c` in `T8ExtConf.v`) exists, and `Confined` is established for the memories of every execution satisfying `Vinv` (`confined_prod`, `confined_cons`); the L1 loops (`T8Prod`, `T8Cons`) are not yet reproved on `sim_runx_c`, and the preservation of `Vinv` along `runx_ok` is not established; the write to the output port is meaningless in CompCert: it is outside T8's scope, decision of 2026-11-12 (option A; analysis: [t8-l5-port-de-sortie.en.md](t8-l5-port-de-sortie.en.md)) |
| T9 | CompCert ↔ kernel calling convention | partial | register footprint proved and compared with CompCert; preservation of `sp`, `ra`, `s0`–`s11` across a complete `ecall` proved (kernel, two processes), relative to the instance of `external_functions_sem` (not provided) and to `Dyn`, `Hdiff` and `Rz` (the first two only at the image's first user state), `Hread` being replaced by the confinement of CompCert's memories (`ecall_contract_conf_img`, proved for the producer and the consumer); the general ABI and `Asmexpand` are not covered ([t9-abi.en.md](t9-abi.en.md)) |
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
- Deliberate deviations from the ISA: `wfi` is a nop (illegal only in S mode with TW = 1, a mode the core does not have), direct `mtvec` only, no S mode, no NA4/NAPOT PMP modes nor lock bit, `mcycle`/`minstret` read 0; `sfence.vma` is illegal.
