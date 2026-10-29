# C3: evaluation of RVFI + riscv-formal (2026-10-24) — **not done**

[Français](rvfi-evaluation.md) · **English** — translation of the French document, which remains the reference.

Evaluation by reading the regenerated Verilog (`mkTop.v`, 2026-10-16) and the riscv-formal documentation recorded in [references.md](references.en.md) (§2.1 and 2.2). Nothing was downloaded or run for riscv-formal.

## What riscv-formal requires
An RVFI port (one instruction retirement per cycle and per channel): instruction word, `pc_rdata`/`pc_wdata`, numbers and values of `rs1`/`rs2`, `rd` and its written value, memory address, masks and data, trap flag. The checks (`insn`, `pc_fwd/bwd`, `reg`, `causal`, `unique`, `ill`…) compare these retirements with a riscv-formal ISA model, in `mode bmc` (bounded) by default.

## What `mkTop` exposes
Only the memory interface: `obtain_rq_get` (69 bits, request), `send_rs_put` (32 bits, response), `EN_*`/`RDY_*`, `CLK`, `RST_N`. **No retirement information** is visible from outside. The necessary data exist inside: flat register file `proc_m4_rf` (1,024 bits), scoreboard `proc_m5_sbFlags`, stage registers (`proc_m6_pff_rv`, `proc_m7_pff_rv`, `proc_m9_pff_rv` of 237 bits, `proc_m13_priv` of 168 bits, `proc_m13_lastPc`), `proc_m10_pc`.

## Why I did not do it here
1. **The hardware has to be modified**: add RVFI outputs, either in the generated Verilog (a textual graft on an output file of `bsc`, outside the proved chain), or in the Kami/Bluespec sources (`patches/`, off limits to this session because modified in parallel by C4b, and to be put through the proof again). In both cases the RVFI port **adds to what must be trusted**: a bug in the port would give a false positive or a false negative unrelated to the processor.
2. **Decoding the 237-bit packet of the execution stage** (fields, order of register file writes under the scoreboard, deferred memory requests, A2/A3 traps with CSRs and PMP) requires reading the corresponding Kami sources; I have not done so.
3. **riscv-formal's ISA model** (base RV32IM) does not cover the CSRs, traps, interrupts and PMP of the current hardware; the checks would have to be restricted to the base instructions or the models completed.
4. **Guarantee obtained**: bounded checks (depth of a few dozen cycles) of the RTL, **not** of the netlist or the silicon. This is not T4; it complements T2/T3 (consistency of the hardware with an independent model) next to riscv-arch-test (45/45 identical to QEMU) and the differential test.

## Estimate and decision to take
RVFI port grafted onto the generated Verilog + riscv-formal harness for RV32I alone: several days, more than 2 h of computation per bounded check on this machine. To be started as a separate task, once C4b is finished (they share the same generated files), with explicit agreement before any download of riscv-formal (~2 MB, YosysHQ repository).
