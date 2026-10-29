# Trusted base (TCB) and known gaps — English summary

[Français](tcb.md) · **English (summary)** · [English (full)](tcb-full.en.md) — a summary of the French document [tcb.md](tcb.md), which remains the reference: it holds the full dated log of every step (commits, measurements, fresh-clone verifications), translated in full in [tcb-full.en.md](tcb-full.en.md). Status on 2026-10-28.

This document lists everything the final theorem **assumes without proving it**. A line only disappears when it is closed by a proof or an independent check, with the reference; a commit that opens or closes a gap modifies `tcb.md` in the same revision. We never write “verified end to end” without citing the list of axioms below.

## Gaps

| # | Element | Nature | Mitigation and status | State |
|---|---|---|---|---|
| T1 | Rocq's kernel and extraction | Basic trusted software | None (out of scope) | accepted |
| T2 | Faithfulness of **riscv-coq**, and of the privileged specification written in the project (traps, CSRs, interrupts, PMP), to the official RISC-V specification | A specification written by hand can be wrong | riscv-arch-test 3.9.1 on the RTL against QEMU; the specification extracted from Coq (`SpecExec.exec_step`) runs 55 riscv-arch-test tests (I with `fence-01`, M, `privilege`), 54 with QEMU's signatures, the 55th only differing by an absolute address; checked against the **official Sail model** (sail-riscv 0.16 configured like the core): same signatures on the 55 tests, same final memory on 1,000 random programs; the deviations of the specification from the ISA brought to light are listed (non-existent CSRs read without a trap, `mhpmcounter3` read as -1, `mip.MSIP` writable, `mtvec.MODE` not legalised, `fence`/`fence.i` with reserved fields illegal, 32-bit `mtval` for a 16-bit instruction, `pmpcfg` W without R kept), none exercised by the system. riscv-coq is patched twice (PMP CSRs; `fence` is a nop) | open (mitigated; deviations listed) |
| T3 | Extraction Kami → Bluespec, then `bsc` → Verilog | Not proved (also: two unproved changes to the Bluespec printer/library for the M extension, a ported printer `PP.ml`) | Regenerated chain compared with the 2020 Verilog by differential simulation; **co-simulation against the specification of the theorems** (`scripts/spec-check.sh`): demo (53,972 retirements), modified image (31 PMP faults), 1,100 random programs with CSRs, traps, interrupts, U mode and PMP (over 5 million retirements), a long demo of 10,000,000 cycles: no discrepancy; the five bare programs of Aizelin Lab and programs written in the Lab page, also against Sail. RVFI/riscv-formal not done | open (mitigated) |
| T4 | Yosys (synthesis RTL → gates) | Not proved | Bounded check of 12 cycles for `mkTop` and gate-level simulation identical to the RTL (before the M extension); with M, `eqy` did not succeed (no equivalence of `mkTop`), bounded check of 140 cycles from reset without a discrepancy (ABC bmc3, multiplier model written here), no unbounded proof; **the current processor at the gate level** (`synth_ecp5`, M, traps, PMP) runs the five bare programs of the Lab with outputs identical to the RTL, instants included (`scripts/prog-gate-sim.sh`, 2026-10-28; a simulation, not a proof) | open (mitigated) |
| T5 | nextpnr, bitstream generation, FPGA | Not proved | Place and route OK (≈ 5.8 MHz with M); the netlist of the full system is equivalent to the RTL in simulation **with a `DP16KD` model written in this repository** (Yosys 0.33's is empty); initialisation of the RAM blocks and read/write modes not confronted with silicon; no test on a board | **open, attention point** |
| T6 | Model of the MMIO peripherals (UART, timer) and memory | Specification assumptions | The Kami modules `iom` and `mm` of the theorem (`p4mm = p4st ++ iom ++ mm`) are not extracted; their hardware counterparts (FIFOs of `Top.bsv`, RAM/SPI/GPIO of `system.v`, CLINT `hw/rtl/clint.v`, serial transmitter) are written by hand | open |
| T7 | CompCert: C parser, assembly printing, GNU assembler and linker | Outside CompCert's proof | Translation validator per program (J6): the binaries contain exactly the instructions of the `.s` files; the theorems are about the bytes of the image, binaries included, not about the C code | partial |
| T8 | CompCert's `Asm` semantics **not linked** to riscv-coq | Semantic gap | J7 scope “binary of the two programs”: `UT` proved directly on the decoded machine code, without CompCert's semantics | open |
| T9 | Calling conventions (CompCert's ILP32D ABI vs what the kernel assumes) | Interface gap | Checked explicitly in J6; integer programs only (no F/D on this CPU) | open |
| T10 | Clock, power supply, physical hazards | Outside the model | None | accepted |
| T11 | **Disabled Kami pipeline proofs** in the published tree (19 proofs replaced by the axiom `cheat`, including `p4mm_correct`) | Unchecked proof | Re-enabled and repaired (`patches/kami/0001`) | **closed on 2026-10-10** |
| T12 | **4 admitted lemmas** in the processor's refinement proof (`kamiStep_sound_case_execLd`, `…_execLdZ`, `…_execSt`, `Consistency.fetch_ok`, admitted upstream in 2025) | Missing proof | Proved in `patches/bedrock2/0001` | **closed on 2026-10-10** |
| T13 | **RAM of `system.v` ≠ Kami's memory semantics** for unaligned partial writes (`sb` at offsets 1–3, `sh` at offset 2: the write enable applied to the lane instead of the data byte) | Bench/specification gap, found by the random differential test | Fixed at the source (`patches/bedrock2/0008`, applied by `scripts/j0-build.sh`) | **closed on 2026-10-25** |
| T14 | **Progress of the processor**: Kami's semantics admits steps without a rule; no theorem said the pipeline executes an instruction in finite time | Hardware liveness | `KamiProgress.proc_progress` (T14.2), relation `p4mm` ↔ `proc` exported from Kami's proofs (T14.3), the pipeline always retires an instruction within a bounded number of Kami steps (`KamiPipeProg.p4mm_progress`, at most 11 service steps once the program is loaded, T14.4), **`KHwProg.p4mm_output_progress`** (T14.5): every trace from power-on extends to a trace that writes at least `n` characters of the message, for every `n`. Out of reach: real time (Kami steps, not cycles; only the simulation measures it: never more than 8 cycles without a retirement) and the scheduler generated by `bsc` (T3) | **closed on 2026-10-27 at the level of Kami's semantics**; latency only measured |

## Rocq axioms

| Theorem | Axioms |
|---|---|
| `end2end_lightbulb` (bedrock2's lightbulb demo, after T11 and T12) | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` — no non-standard axiom, no admitted lemma (the published tree had `cheat` and 4 `Admitted`) |
| `KamiPrivEnd.p4mm_priv_sound`, `kamiStep_priv_sound` (T-priv: a step of the hardware is a step of the privileged specification) | `functional_extensionality_dep`, `eq_rect_eq` |
| `KHw.hw_system`, `KHwL.hw_system_abs`, `KHwIso.hw_system_iso`, `KHwOut.hw_output`, `KHwLive.hw_output_live`, `KHwProg.p4mm_output_progress`, `KHwProg.hw_output_progress` | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` |
| `KFinalC.system_from_reset_C` (software part, from the reset state), `KLive.system_output_live` | `propositional_extensionality`, `functional_extensionality_dep` (they come from the bedrock2 compiler) |

These are the three standard axioms of classical logic and extensionality, accepted. `scripts/kernel-build.sh` prints the `Print Assumptions` of every statement; they are to be re-read at every change of version of bedrock2, Kami or Rocq.

## Other assumptions, outside the gaps

- The memory initialised with the image: `img_mem` is the transcription of `program0..3.hex` into Coq by `scripts/hex-to-coq.py`, checked (`--check`, replayed by `scripts/demo.sh`), not proved.
- The timer wire is an **oracle**: the theorems hold whatever the timer does; `mip.MTIP` reads 0.
- Isolation between processes: no execution writes into the other's RAM (`KHwIso.hw_system_iso`); the confinement of reads and of fetch is a local lemma about the PMP (`user_load_confined`, `user_fetch_confined`), not a statement about the execution; the consumer may write the whole range `[0x6000, 0x10013000)` (its stack and the port, nothing else is wired there).
- The abstract model `KIso` assumes that an abstract user step only changes the context of the current process (`CUser`).
- Deliberate deviations from the ISA: `MPRV`/`TW` frozen, `wfi`/`sfence.vma` without effect, direct `mtvec` only, no S mode, no NA4/NAPOT PMP modes nor lock bit.

Details of each step, with dates, commits, measurements and fresh-clone verifications: [tcb-full.en.md](tcb-full.en.md) (full translation of [tcb.md](tcb.md)).
