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

## Update of 2026-10-29: what the Lab's bench already provides, and the loading obstacle
Reread in the Kami sources (bedrock2's vendored copy, patches applied: `Kami/Ex/ProcFetchDecode.v`, `ProcThreeStage.v`) and in Aizelin Lab's trace bench (`verif/lab/tb_lab.v`), which already reads every retirement in the internal registers of `mkTop`. Nothing was downloaded or run for riscv-formal.

- **Retirement (`rvfi_valid`, `rvfi_order`)**: the `WILL_FIRE_RL_proc_m13_*` signals of the seven retirement rules (`wbNm`, `wbNmZ`, `repLd`, `repLdZ`, `repSt`, `reqLdF`, `reqStF`), which the bench already reads; a counter gives the order.
- **Instruction and pc (`rvfi_insn`, `rvfi_pc_rdata`)**: fields `rawInst` and `curPc` of the e2w element (`proc_m9_pff_rv`, or `proc_m13_stalled` for a pending load), positions recorded in the bench's header and checked on every trace by `scripts/lab-trace.py`.
- **Registers read (`rvfi_rs1_addr`, `rvfi_rs2_addr`, `_rdata`)**: for an “Nm” instruction (computation, jump, branch, CSR), `decodeNm` reads `val1` and `val2` in the register file after checking the scoreboard (`ProcFetchDecode.v`): they are the exact values of rs1 and rs2, carried up to e2w. For a store, `val1` is the stored value (rs2) and rs1 follows from the address (`addr` minus the immediate); for a load, rs1 follows in the same way, `val1` and `val2` being empty.
- **Register written (`rvfi_rd_addr`, `rvfi_rd_wdata`)**: `dst` of e2w and the new value of the register file (`proc_m4_rf$D_IN`), as the bench does.
- **Memory (`rvfi_mem_addr`, `_wmask`, `_wdata`, `_rmask`, `_rdata`)**: `addr`, `byteEn` and `val1` of e2w for a store; for a load, the address and the bus response (`send_rs_put`) consumed by `repLd`.
- **Next pc (`rvfi_pc_wdata`)**: it is **not** in e2w, whose `nextPc` is the fetch's prediction. It is computed at write-back (`commitPc` and `commitPcP` of `ProcThreeStage.v`): the prediction if it is right, otherwise the value put in the `w2d` queue, which is `npcP` of the privileged specification for a trap. The graft must therefore read the enable and the data of that queue.
- **Trap, interrupt, mode (`rvfi_trap`, `rvfi_intr`, `rvfi_mode`)**: `reqLdF`/`reqStF` for PMP faults, `isP` of `wbNm` for precise traps (ecall, ebreak, illegal instruction, misalignment), register `proc_m13_priv` for the mode. riscv-formal's ISA models do not have this core's privileged platform: these retirements are marked `rvfi_trap` and leave the instruction checks.

**New obstacle: loading the program at reset.** The processor first copies the external memory into its instruction memory (rules `pgmInit*` of `ProcDec.v` and `ProcFetch.v`): the first retirement comes at cycle 4,105 with a program memory of 2^12 words (Lab traces), after a number of cycles proportional to that size. A bounded check of riscv-formal from reset, a few tens of cycles deep, would reach no retirement. One more graft is needed: start from a state where the loading is over (registers `pinit` and `pinitOfs` forced), with an instruction memory cut into a free input, as the program memory already was for C3's bounded check ([§2 ter of j2-synthese-ecp5.md](../j2-synthese-ecp5.en.md)). This graft and the RVFI port add to what has to be trusted (text grafted onto `bsc`'s output).

**Revised estimate.** Decoding the packet of the execute stage, the second reason for postponing on 2026-10-24, is done by the Lab's bench. What remains is the graft (RVFI port, next pc, start after loading), a simulation bench that compares the RVFI port with the Lab's trace before any formal check, then the riscv-formal harness (RV32IM instruction checks, `pc_fwd`, `pc_bwd`, `reg`, `causal`, without CSRs or traps). To do **after the merge of isa-conf**, which changes the CSRs and the Verilog, with explicit agreement before downloading riscv-formal.
