# From silicon to software: what is missing

[Français](silicium-logiciel.md) · **English**

Status as of 2026-11-07. This document answers one question: what would it take for Aizelin to be verified **from silicon to software**, that is, with no trusted tool or model between the text of the programs and the chip that runs them? It proves nothing; it sorts the gaps of the trusted base ([tcb-full.en.md](tcb-full.en.md)) by layer, says what would close them and what that would cost. The identifiers T1 to T14 are those of `tcb.md`.

## What is already proven

The central part of the chain is proven in Rocq, with the three standard axioms (`propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`) and no admitted lemma: from power-on, with the real image in memory, every execution of the pipelined Kami processor `p4mm` is that of a safe, isolated system whose output is the expected message and keeps progressing (`KHw.hw_system`, `KHwIso.hw_system_iso`, `KHwOut.hw_output`, `KHwProg.p4mm_output_progress`). This covers the programs' **machine code**, the compiled **microkernel**, the **image** byte by byte and the **processor as described in Kami**.

What remains therefore sits **at both ends**: below the Kami processor (its translation into Verilog, gates, a chip) and above the machine code (the meaning of the C, the ISA specification itself), plus the proof tools.

## Layer by layer

| Layer | Gap | Today | What would close it | Estimated effort |
|---|---|---|---|---|
| Physics: clock, power, faults | T10 | accepted | nothing formal; nextpnr's timing margin and a **board test** | days (purchase postponed on 2026-11-08; cheapest board: [hw/fpga/README.en.md](../hw/fpga/README.en.md)) |
| FPGA chip, bitstream, place and route | T5 | assumed, never tried | read the bitstream back (Project Trellis) into a netlist and prove it equivalent to Yosys's netlist; or, for an ASIC, a full LVS and DRC | weeks |
| RTL → gates synthesis | T4 | mitigated: identical simulation, equivalence bounded at 140 cycles | unbounded equivalence by partitioning (stage by stage, M unit apart as in `formal-m.sh`); eqy, ABC and rIC3 did not conclude on the whole design | weeks, uncertain outcome |
| Kami → Bluespec → `bsc` → Verilog | T3 | mitigated: 24 rules checked against Kami on references whose structure is proven in Rocq, `bsc`'s scheduler verified, every stage checked against the ISA | a proven circuit compiler (in the spirit of Kôika), or a formal SystemVerilog semantics in Rocq and a translation validation of `mkTop.v` | months; rewriting the processor in the first case |
| Peripherals (`system.v`) | T6 | mitigated: RAM, CLINT, UART, decoding verified with SymbiYosys and composed with `mkTop.v` | relate the theorem's `iom`/`mm` Kami modules to `system.v` in Rocq, or extract them | weeks |
| ISA specification | T2 | assumed, cross-checked: same results as Sail on 55 tests and 1,000 programs | prove riscv-coq and the privileged specification equivalent to the Sail model translated into Rocq (Sail has a Rocq back end) | months |
| C → machine code | T7, T8, T9 | the two binaries are proven safe **on their machine code**; their link to the C goes through CompCert, not related to riscv-coq, and the GNU assembler and linker | relate CompCert's RISC-V `Asm` semantics to riscv-coq (T8), a verified assembler (T7); T9 (ABI) is reduced to that link, see [t9-abi.en.md](t9-abi.en.md) | months, research (T7, T8) |
| Proof tools | T1 | accepted | recheck the terms with an independent checker (Rocq's standalone checker, MetaCoq's) | days to weeks |
| Real time | T14 (closed in steps) | progress is proven in Kami steps, not cycles; measured in simulation (never more than 8 cycles without a retirement) | formalize `bsc`'s firing policy (every enabled rule fires) and derive a bound in cycles | weeks |

## Take-aways

1. **The cheapest step is physical**: the test on the ECP5 board. It proves nothing, but it is the only thing that can still reveal a defect neither the proof nor the simulation sees (pin, clock, bitstream).
2. **The two deepest holes are tools**: `bsc` and Yosys (T3, T4), and nextpnr (T5). None of them is verified, and replacing them with proven tools, where those exist, means rewriting part of the stack. The realistic way is **translation validation**: let the tool work, then prove, for this very design, that its output is equivalent to its input. T3 does this at the level of rules; T4 and T5 are at the stage of simulation and bounded checking.
3. **At the top, the boundary is sharp**: what is proven is the machine code. To speak of the **C program**, CompCert would have to be related to riscv-coq, a research project of its own. For these two programs, the final theorem does not need it.
4. **The ISA specification remains an assumption** (T2), made credible by comparing it with the official model. An equivalence proof with Sail in Rocq would move it from "cross-checked" to "proven equivalent to the reference model".

Even with all of these steps done, Rocq's kernel, the physics of the chip and the reference specification itself would remain: a chain "verified from silicon to software" always means **verified relative to an explicit, small trusted base**, never without assumptions.
