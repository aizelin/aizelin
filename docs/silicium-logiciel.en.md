# From silicon to software: what is missing

[Français](silicium-logiciel.md) · **English**

Status as of 2026-11-27. What would it take for Aizelin to be verified **from silicon to software**, with no trusted tool or model between the text of the programs and the chip? This document proves nothing: it sorts the gaps of [tcb.en.md](tcb.en.md) (T1 to T15) by layer, says what would close them, how much is already covered and how long the rest would take. T11, T12 and T13 are closed.

## What is proven

In Rocq, with the three standard axioms and no admitted lemma: from power-on, with the real image in memory, every execution of the Kami processor `p4mm` sends to the output port only a prefix of the expected message (`KOutQD12.hw_system_Q_out_D`). Memory isolation (`KStepIG.sysinvQI_step`) is proved on the specification machine, not on the processor; output progress is proved on the interrupt-free version (`KHwProg`, tag `v0.5-t9-abi`). The proof covers the programs' machine code, the microkernel, the image and the processor as described in Kami.

What remains therefore sits **at both ends**: below the Kami processor (Verilog, gates, chip) and above the machine code (the meaning of the C, the ISA specification), plus the proof tools.

## Layer by layer

"Covered" and "Duration" (calendar time remaining) are **estimates**, not measurements; "Covered": the share of the gap already proven or independently cross-checked.

| Layer | Gap | Covered | Today | What would close it | Duration |
|---|---|---|---|---|---|
| Physics: clock, power, faults | T10 | outside proof | assumed | nothing formal; a board test | 1 to 3 weeks, board delivery included |
| Place and route, bitstream, chip | T5 | ≈ 70 % | checked for this design: routed netlist equivalent to Yosys's flip-flop by flip-flop (31,874 points), simulated over 12,000,000 cycles, bitstream read back and re-encoded identically | relate the bitstream to the routed netlist (read the bits back into cells); the meaning of the bits (Project Trellis database, reverse-engineered) would remain assumed | ≈ 1 week |
| RTL → gates synthesis | T4 | ≈ 80 % | checked for this design, step by step, from the circuit read by Yosys to the final netlist | a second reader for the `* / %` operators (the rest, `system.v` and the memories included, is cross-checked by Icarus Verilog, the memory bodies by simulation); the documentation of the RAM and multiplier blocks confronted with silicon (needs the board) | ≈ 1 week, plus the board |
| Kami → Bluespec → `bsc` → Verilog | T3 | ≈ 85 to 90 % | checked rule by rule: the 24 rules of the Verilog equal Kami's, the text is read back by a SystemVerilog semantics written in Rocq, `bsc`'s scheduler is verified (91 assertions) | prove the wiring of the comparisons; have the SystemVerilog semantics reviewed by third parties; or a proven circuit compiler (in the spirit of Kôika), which means rewriting the processor | ≈ 1 week; 1 to 2 months for the proven compiler |
| Peripherals (`system.v`) | T6 | ≈ 75 % | verified with SymbiYosys against a specification written here; a Kami model of the memory system refines `iom ++ mm` in Rocq (`hw_system_sys`) | link `system.v` ↔ that model proved at 256, 512 and 1,024 bytes of RAM; 32 KiB remains (uniformity argument, not mechanised) | not estimated; out of reach by this route (`bsc` memory) |
| ISA specification | T2 | ≈ 65 % | cross-checked: same results as Sail on 55 tests and 1,000 programs; proven equivalent to the Sail model translated into Rocq for 37 RV32IM instructions out of 57 and 8 memory accesses, CSR invariants preserved (traps, `MRET`, Zicsr) | the full step for the other families, unaligned accesses, Zicsr outside Machine mode, the `minstret` discrepancy | 2 to 4 weeks |
| C → machine code: assembler, linker | T7 | ≈ 40 % | a validator checks the two binaries | a verified assembler and linker for the subset used | 1 to 2 months |
| C → machine code: CompCert's `Asm` semantics | T8 | ≈ 60 % | the binaries are proven safe on their machine code; the producer's `main` is related end to end to CompCert's `Asm` semantics, the consumer's up to its first reception (later ones: machine side only); ten axioms, CompCert parameters or classical axioms | read the `Asm` before `Asmexpand` to cover the volatile write to the output port (changing `consumer.c` alone is not enough: [t8-l5-port-de-sortie.en.md](t8-l5-port-de-sortie.en.md)); no message loss beyond three | 1 to 2 weeks |
| C → machine code: calling convention | T9 | ≈ 60 % | register footprint proven and compared with CompCert's; `sp`, `ra`, `s0`–`s11` preserved across an `ecall` | the general ABI and `Asmexpand` ([t9-abi.en.md](t9-abi.en.md)) | 1 to 2 weeks, with T8 |
| Proof tools | T1 | 0 % | `rocqchk` accepts the whole context of the theorem | an independent second kernel: MetaRocq does not check the stack as it stands ([second-noyau.en.md](second-noyau.en.md)) | not feasible today |
| Real time | T14 | Kami 100 %; cycles ≈ 80 % | progress proven in Kami steps; on the generated Verilog, never more than 8 cycles without a retirement (induction, `top_gap_prove`); on the three-process image without interrupts, the next phase of the program is reached in at most 336,960 cycles, under the named hypotheses of `hw_char_cycles` (`Hgap_K` among them); that a character leaves on the port within that time is not proved (4,255 cycles per character measured on the two-process image) | reduce `Hgap_K` to a SymbiYosys statement on Kami's rules, tied to T3 and T6 ([t14-borne-cycles.en.md](t14-borne-cycles.en.md)) | 3 to 5 weeks |
| Constant time | T15 | ≈ 60 % | established on the frozen Verilog of `mkTop.v` and the real `system.v` (SymbiYosys, two copies), not in Rocq | a property of the programs, clock period (divider), time between processes, silicon ([temps-constant-cadrage.en.md](temps-constant-cadrage.en.md)) | 3 to 6 weeks |
| ASIC | – | – | study of the core alone; PDK cells cross-checked against their transistors (logic function; timing of 10 cells, [pdk-temps.en.md](pdk-temps.en.md)) | full system, pads, complete LVS and DRC, fabrication | 4 to 8 weeks of work, then fabrication (months) and a budget |


## Take-aways

1. **The cheapest step is physical**: the board test. It proves nothing, but it alone can reveal a defect neither the proof nor the simulation sees (pin, clock, bitstream).
2. **The deepest holes are tools**: `bsc`, Yosys, nextpnr. None is verified. The realistic way is **translation validation**: let the tool work, then prove, for this design, that its output is equivalent to its input. T3 does this rule by rule; T4 and T5 are at the stage of simulation and bounded checking.
3. **At the top, the boundary is sharp**: what is proven is the machine code. The meaning of the C is related to riscv-coq for the producer and up to the consumer's first reception (T8); the write to the output port stays outside CompCert's semantics.
4. **The ISA specification remains an assumption**, made credible by comparison with the official model and proven equivalent to it for part of the instructions (T2).

With all of this done, Rocq's kernel, the physics of the chip and the reference specification would remain: "verified from silicon to software" always means **relative to an explicit, small trusted base**.
