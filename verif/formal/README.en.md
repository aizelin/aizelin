# Formal verification of `system.v` (T6)

[Français](README.md) · **English**

SymbiYosys properties of the hand-written Verilog that plays the role of the processor's memory and peripherals (RAM, address decoding, CLINT, serial transmitter). Run: `scripts/formal-system.sh`; description, results and limits: [docs/t6-system-formel.en.md](../../docs/t6-system-formel.en.md).

- `ram_props.v` — the RAM is equivalent to Kami's byte memory (`memStoreBytes`/`memLoadBytes`), for every address, aligned or not; inserted into module `ram`.
- `clint_props.v` — the CLINT follows the specification in the header of `hw/rtl/clint.v`; module `clint`.
- `system_props.v` — RAM window, known MMIO registers, answer protocol; module `system`.
- `uart_props.v` — 8N1 frame, `DIV` cycles per bit, independent model; module `uart_tx`.
- `mkTop_stub.v` — stub of the processor with free outputs (every sequence of requests).
- `system.sby` — ten tasks: seven proofs (induction k = 3 or bounded check), three counter-proofs (`expect fail`).
- `fifo2_props.v` — `FIFO2.v` (`bsc`'s library, the `rqs`/`rss` queues of `Top.bsv`) is a two-slot in-order queue; guards assumed under `FIFO2_STANDALONE` only.
- `top_props.v` — the generated Verilog `mkTop.v` respects `system.v`'s protocol: never an overflowed queue, initial loading made of RAM reads, one request in flight afterwards, `mtip`; `system.v` abstracted by three assumptions.
- `top_compose.v` — replaces the assumptions about `system.v` of `top_props.v` by assertions for the composition of the real `system.v` with the real `mkTop.v` (`full_prove`); relates the "answer on its way" counter to the visible history; only hypothesis: empty queues at power-up.
- `top.sby` — twenty-nine default tasks (thirty-five with `LONG=1`) on the generated Verilog `mkTop.v` and `bsc`'s library, taken from `hw/rtl/generated` and `~/bsc-src` when they exist, otherwise from the frozen copy `gen/`: four proofs including the composition, one cover, four counter-proofs, then the tasks of the inlined stages (T3, below).
- `gen/` — frozen copy of `mkTop.v`, `mkBramInst.v` (output of `scripts/regen-verilog.sh`, `PROVENANCE.txt`) and of `FIFO2.v`, `RegFile.v` (`bsc`'s library, BSD-3): what the light CI verifies; `formal-system.sh` fails when it differs from the generated Verilog present ([gen/README.en.md](gen/README.en.md)).

M extension (gap T3, `scripts/formal-m.sh`, [docs/t3-m-formel.en.md](../../docs/t3-m-formel.en.md)):

- `MCheck.bsv` — Bluespec wrapper: the M branch of the execution expression of `Proc.bsv` with the functions of the patched `MulDiv.bsv`, compiled by `bsc`; `m_props.v` — reference written from the ISA, inserted into the compiled Verilog (`formal-system.py --m`).
- `divdef.v` — the definition of signed division used by the reference equals Verilog's signed operators (8 and 12 bits).
- `MulDivW.bsv`, `muldiv_miter.v` — patched `MulDiv.bsv` ≡ original (8 and 12 bits).
- `top_exec_props.v` — ISA reference of the whole execute stage (`lui`, `auipc`, `jal`/`jalr`, `op-imm`, `op` with M) on the copy inlined in `mkTop.v` (rule `execNm`, fields of d2e), tasks `top_exec_prove`/`top_exec_mut` of `top.sby` (without `bsc`).
- `top_dec_props.v` — ISA reference of the decoding (class, destination, I and S addresses, bytes of sb/sh/sw, register-file operands) on the rules `decodeLd`/`decodeSt`/`decodeNm` inlined in `mkTop.v`, tasks `top_dec_prove`/`top_dec_mut`.
- `top_mem_props.v` — inlined memory stage: issued request (address, op, bytes, data), stalling, loaded value extended according to funct3, ISA next pc on the answer; tasks `top_mem_prove` (199 s)/`top_mem_mut`.
- `top_fetch_props.v` — inlined fetch stage: instruction request at `pc[11:2]`, f2d {instruction, pc, BTB prediction, epoch}, answer ignored after a correction, pc correction (w2d), epoch, BTB update; tasks `top_fetch_prove`/`top_fetch_mut`.
- `top_ctl_props.v` — inlined pipeline control: bypass of loads/stores, stale-epoch instructions dropped without effect, current-epoch rules one per cycle, faults without request; tasks `top_ctl_prove`/`top_ctl_mut`.
- `top_wb_props.v` — inlined trap-free retirement (`wbNm`/`wbNmZ`): destination register, ISA next pc, correction; "trap-free" conditions written from the ISA (legality, alignment, interrupts, PMP fetch, both modes); tasks `top_wb_prove` (113 s)/`top_wb_mut`.
- `top_trap_props.v` — trap entry at retirement, against the privileged specification in Coq (`proofs/priv`): interrupts, misaligned target, `ecall`/`ebreak`, `mret`, illegal (`mepc`, `mcause`, `mtval`, `MIE`/`MPIE`/`MPP`, `mtvec`); tasks `top_trap_prove`/`top_trap_mut`.
- `top_csr_props.v` — CSR instructions at retirement, against `CsrSpec`/`PmpSpec` and the map of existing CSRs: read, filtered write, permissions, pc + 4; tasks `top_csr_prove` (32 s)/`top_csr_mut`, and `top_csr_rf1..7` (ABC, `LONG=1`, one form per task) for "the other registers do not change".
- `top_epoch_props.v` — epoch invariant by induction (with `top_props.v`): correction queue non-empty iff fEpoch ≠ eEpoch, f2d carries fEpoch, nothing during the loading; tasks `top_epoch_prove`/`top_epoch_mut`.
- `top_pmpd_props.v` — inlined data PMP (`reqLd`/`reqSt`/`reqLdF`/`reqStF`) against `PmpSpec.pmp_ok`: request issued iff fetch and access allowed, fault of cause 1/5/7 with the specification's trap entry, effective MPRV mode (lot C); tasks `top_pmpd_prove`/`top_pmpd_mut` (MPRV ignored).
- `fifo2_ns.v`, `bram_ns.v`, `sched.sby` — `bsc`'s scheduler ([docs/t3-ordonnanceur.en.md](../../docs/t3-ordonnanceur.en.md), `scripts/formal-sched-parts.sh`, one assertion per task, 91 in all): next-state functions of `FIFO2` and of the BRAM for the miter that `scripts/formal-sched.py` generates from `mkTop.v` (`mkTop_ns.v`, `sched_miter.v`); tasks `sched_prove`/`sched_mut` of the whole miter (yices does not conclude on them, kept for the record; the proof is the one of `formal-sched-parts.sh`); `gen/mkTop.order` is the logical order of `bsc -show-schedule`.
- `m.sby` — six tasks: `m_prove`, `m_mut`, `m_divdef8`, `m_divdef12`, `m_patch8`, `m_patch12` (`LONG=1`).

The blocks are under `` `ifdef FORMAL `` and inserted by `scripts/formal-system.py` before the `endmodule` of each module of the composed `system.v`; the RAM's `initial $readmemh` is removed (arbitrary initial contents).

Link to the Kami model `sysMem` (`scripts/formal-t6.sh`, [docs/t6-lien-systemv.en.md](../../docs/t6-lien-systemv.en.md)):

- `t6_top.v` — free core holding the two `FIFO2` wired as in `mkTop.v`; `t6_link_props.v` — the miter, inserted into `system` by `scripts/formal-t6.py` with three chained copies of the next-state function of the Kami model (`gen-t6/SysMem_<lg>.bsv` printed by `scripts/t6-gen.sh`, compiled by `bsc`, `scripts/t6-bsv-glue.py`, `scripts/t6-ns.py`); `t6.sby`, `t6_mut.sby` — two tasks (induction, cover) and seventeen mutants; sizes proved: 256, 512 and 1,024 bytes of RAM, mutants at 256 only.
- `top_compose.v` also carries the miter's two assumptions on the core, proved on the real `mkTop.v` (`full_prove`).
