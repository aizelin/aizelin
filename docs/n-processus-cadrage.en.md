# N processes — scoping (2026-11-25)

[Français](n-processus-cadrage.md) · **English**

Project 7: kernel and final theorems for N processes instead of 2. Scoping only: no proof is touched. Found by targeted `grep` on `main` (2e21599).

## 1. Where the "2" is hard-coded

**Already generic.** `Kernel.v`: `kernel_trap` reads `np` from memory (`cur+4`), round robin `(p+1) mod np`, 144-byte contexts at `cbase + 144·p`. `AbsKernel.v` (non-interference), `KIso.v`, `KChain*.v`: parameterised by `Params` (`pr_npn`, `Stat P`: `0 < npn`, `length doms = npn`, contexts disjoint from the stub). `kernel_trap_compiled` does not change.

**Hard-coded** (file → nature):
- `scripts/mk-image.py`: `NP, NE = 2, 2`, `PARTS = [0x2000, 0x3000]`, `SNIP = [0x60, 0x9C]`. `sw/boot/boot.s`: PMP of the producer, memory plan. `sw/user/*.ld`, `producer.c`, `consumer.c`: partitions and endpoint 0.
- `KImageStat.imgP`: `npn = 2`, `doms [0;1]`, `srcs [0;1]`, `dsts [1;0]`, `disj_ok` for `p < 2`; `KImage*`, `KImageLayout`, `KImageMem`: addresses (contexts 0x840–0x960, queues 0xA00, tables 0xA40–0xA60).
- A process identity is a pc range, cut at 0x3000: `KUCon.PcCfg`, `KernelUSys.PmpPc` and `USt3`, `KChain8.CtxAll`, `KernelPmpSnip.cfg_of_snip` / `snip_addr` (test on 0x60), `cfgP0` / `cfgP1`. 34 files in `kernel/`, `priv/`, `user/` mention 0x2000, 0x3000, `cfgP*` or 0x9C; 55 in `compcert-bridge/`.
- Per-process PMP (C4c): `KernelPmpProc`, `KernelPmpSnip` (749 lines): two 15-word routines at 0x60 and 0x9C. The free zone [0x5C, 0x100) cannot hold a third (0xD8–0x114 overlaps `trap_entry` at 0x100).
- Programs: `KernelUProd` (552 lines), `KernelUCons`, `KernelUT`, `KernelUSys`, `KernelUSysR`: one `UT_*` per binary and per address; `RamOnly c` and `OwnSt c`: stack [0x4000, 0x6000) or [0x6000, 0x8000), binary in `c`.
- Output: `KOut.v` (`img_npn = 2`, automaton A–F producer then consumer, measure `mu` of 1 to 4 phases), `KLive`, `KHwOut`, `KHwLive`.
- Final theorems: `hw_system` (`KHw`), `hw_system_iso/ni/abs/sys`, `hw_output`, `hw_output_live`, `system_from_reset_C` (`KFinalC`) are stated on `imgP`, not on an arbitrary `P`. `Stat2` (`KChain8`) also fixes the message and the two binaries.
- T8: 20 files with `HnP : pr_npn P = 2`, hypothesis `cfg_of_snip cur <> cfg_of_snip next`; `T8End.v`: "more than two processes not handled".

## 2. What must be generalised

- A process → program table (entry address, PMP routine, stack, own region) in place of pc ranges: `PcCfg`, `PmpPc`, `USt3`, `CtxAll`, `cfg_of_snip` indexed by `p`.
- PMP: the hardware has only 4 TOR entries, but the routine rewrites them at every kernel exit. They bound what one process sees (2 disjoint regions, 3 if adjacent), not N. Context word 0 holds a routine address: one routine per process (zone to move) or one routine reading its table (a context has only 3 free words: 0, 33, 34).
- Isolation: `RamOnly`, `OwnSt`, `high_of_dyn`, `NIPhase`: "the others" becomes every `q ≠ p`; one `UCon` contract per program.
- Scheduling: the round robin is already proved for any `np`; the liveness measure `mu` grows with N (up to N phases per write).
- Output: the message depends on the set of programs. For arbitrary N only isolation and scheduling can be stated; output only for a fixed family of programs.
- Real bounds on N: 32 KiB RAM (kernel and data below 0x2000, 4 KiB of code per program, 8 KiB stacks: N = 3 needs smaller stacks, N > 4 needs more RAM, hence T6 and `system.v`); contexts in [0x840, 0xA00): 3 at most without moving the queues; PMP routine zone: 2.

## 3. Steps (working days, calibrated on C4c, C6, C7: about 1 day each; T8: 10 days)

0. Tests without proof (1–2 d): `mk-image.py` at N = 3, third program in assembly (`yield` loop, domain 2 without endpoint); Verilator demo, SpecExec, Lab, QEMU, `check-image.py`; check that the PMP regions are disjoint; `Stat` of the new `imgP` by `vm_compute`; cycle bound per round.
1. Image and `Stat` at N = 3: `KImage*`, layout, moved PMP routines (3–4 d).
2. Identity by table: `PcCfg`, `PmpPc`, `CtxAll`, `cfg_of_snip`, PMP routines (4–5 d; the whole `processor` layer recompiles).
3. `UT` of the third program (1–2 d for `yield`; 4–5 d for a producer → relay → consumer chain, which also changes `consumer.c`).
4. Isolation and non-interference: `RamOnly`, `KIsoMem`, `KHwIso`, `KHwNI` (4–5 d).
5. Output: `KOut` automaton, `mu`, `KLive`, `KHwOut`, `KHwLive` (4–6 d).
6. Final theorems, T8, `tcb.md`, clean-clone verification (once or twice, 1 to 12 h each) (5–8 d).

Total for N = 3: 22–32 working days, 3–5 weeks with parallel sub-sessions. T8: 5–8 more days if the consumer is replayed over three-process rounds; otherwise the gap is named in `tcb.md`.

**Main risk.** The process identity read from the pc and the per-binary `UT_*`: one change (the table) touches about 90 files and invalidates the `processor` layer. Second risk: the output automaton and T8 assume the producer's successor is the consumer.

## 4. Recommendation

N = 3 first, with a trivial third process (`yield`): it forces the table, per-index PMP, isolation and the round robin without touching the proved binaries or the output. Write the definitions indexed by `p` (not by "0 or 1") from this step, so that arbitrary N then needs only parameters and a larger RAM. A relay (N = 3 with a real flow) comes afterwards, separately. Arbitrary N from the start is rejected: output and T8 cannot be stated for it, and the isolation gain is the same.
