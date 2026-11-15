# From silicon to software: what is missing

[Français](silicium-logiciel.md) · **English**

Status as of 2026-11-10. What would it take for Aizelin to be verified **from silicon to software**, with no trusted tool or model between the text of the programs and the chip? This document proves nothing: it sorts the gaps of [tcb.en.md](tcb.en.md) (T1 to T14) by layer, says what would close them and at what cost.

## What is proven

In Rocq, with the three standard axioms and no admitted lemma: from power-on, with the real image in memory, every execution of the Kami processor `p4mm` is that of a safe, isolated system whose output is the expected message and keeps progressing (`KHw.hw_system`, `KHwIso.hw_system_iso`, `KHwOut.hw_output`, `KHwProg.p4mm_output_progress`). This covers the programs' machine code, the microkernel, the image and the processor as described in Kami.

What remains therefore sits **at both ends**: below the Kami processor (Verilog, gates, chip) and above the machine code (the meaning of the C, the ISA specification), plus the proof tools.

## Layer by layer

| Layer | Gap | Today | What would close it | Effort |
|---|---|---|---|---|
| Physics: clock, power, faults | T10 | assumed | nothing formal; a board test | a board, a few days |
| Place and route, bitstream, chip | T5 | checked for this design: routed netlist equivalent to Yosys's flip-flop by flip-flop, bitstream read back and re-encoded identically | relate the bitstream to the routed netlist (read the bits back into cells); the meaning of the bits (Project Trellis database, reverse-engineered) would remain assumed | weeks |
| RTL → gates synthesis | T4 | checked for this design, step by step, from the circuit read by Yosys to the final netlist | a second reader for the `* / %` operators (the rest, `system.v` and the memories included, is cross-checked by Icarus Verilog, the memory bodies by simulation); the documentation of the RAM and multiplier blocks confronted with silicon | weeks |
| Kami → Bluespec → `bsc` → Verilog | T3 | checked rule by rule: the 24 rules of the Verilog equal Kami's, the text is read back by a SystemVerilog semantics written in Rocq, `bsc`'s scheduler is verified | a proven circuit compiler (in the spirit of Kôika), which means rewriting the processor; or having the SystemVerilog semantics reviewed by third parties and proving the wiring of the comparisons | months |
| Peripherals (`system.v`) | T6 | verified with SymbiYosys against a specification written here; a Kami model of the memory system refines `iom ++ mm` in Rocq (`hw_system_sys`) | link `system.v` ↔ that model proved at 256, 512 and 1,024 bytes of RAM; 32 KiB remains (uniformity argument, not mechanised) | out of reach by this route (`bsc` memory) |
| ISA specification | T2 | cross-checked: same results as Sail on 55 tests and 1,000 programs | prove it equivalent to the Sail model translated into Rocq | months |
| C → machine code | T7, T8, T9 | the binaries are proven safe on their machine code, without going through CompCert | relate CompCert's `Asm` semantics to riscv-coq (T8), a verified assembler (T7); [t9-abi.en.md](t9-abi.en.md) | months, research |
| Proof tools | T1 | `rocqchk` accepts the whole context of the theorem | an independent second kernel: MetaRocq does not check the stack as it stands ([second-noyau.en.md](second-noyau.en.md)) | not feasible today |
| Real time | T14 | progress proven in Kami steps; on the generated Verilog, never more than 8 cycles without a retirement (induction, `top_gap_prove`) | a bound in instructions on the software, to bound the system's output in cycles | weeks |
| ASIC | – | study of the core alone; PDK cells cross-checked against their transistors (logic function; timing of 10 cells, [pdk-temps.en.md](pdk-temps.en.md)) | full system, pads, complete LVS and DRC, fabrication | months, and a budget |

## Take-aways

1. **The cheapest step is physical**: the board test. It proves nothing, but it alone can reveal a defect neither the proof nor the simulation sees (pin, clock, bitstream).
2. **The deepest holes are tools**: `bsc`, Yosys, nextpnr. None is verified. The realistic way is **translation validation**: let the tool work, then prove, for this design, that its output is equivalent to its input. T3 does this rule by rule; T4 and T5 are at the stage of simulation and bounded checking.
3. **At the top, the boundary is sharp**: what is proven is the machine code. Speaking of the C program requires relating CompCert to riscv-coq, a research project of its own.
4. **The ISA specification remains an assumption**, made credible by comparison with the official model.

With all of this done, Rocq's kernel, the physics of the chip and the reference specification would remain: "verified from silicon to software" always means **relative to an explicit, small trusted base**.
