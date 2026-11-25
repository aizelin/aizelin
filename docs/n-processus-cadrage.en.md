# N processes — scoping (2026-11-25)

[Français](n-processus-cadrage.md) · **English**

Project 7: kernel and final theorems for N processes instead of 2. Scoping only: no proof is touched. Found by targeted `grep` on `main` (2e21599).

## 1. Where the "2" is hard-coded
**Already generic.** `Kernel.v`: `kernel_trap` reads `np` from memory (`cur+4`), round robin `(p+1) mod np`, 144-byte contexts at `cbase + 144·p`. `AbsKernel.v` (non-interference), `KIso.v`, `KChain*.v`: parameterised by `Params` (`pr_npn`, `Stat P`: `0 < npn`, `length doms = npn`, contexts disjoint from the stub). `kernel_trap_compiled` does not change.
**Hard-coded** (file → nature): `scripts/mk-image.py`: `NP, NE = 2, 2`, `PARTS = [0x2000, 0x3000]`, `SNIP = [0x60, 0x9C]`. `sw/boot/boot.s`: PMP of the producer, memory plan. `sw/user/*.ld`, `producer.c`, `consumer.c`: partitions and endpoint 0.
- `KImageStat.imgP`: `npn = 2`, `doms [0;1]`, `srcs [0;1]`, `dsts [1;0]`, `disj_ok` for `p < 2`; `KImage*`, `KImageLayout`, `KImageMem`: addresses (contexts 0x840–0x960, queues 0xA00, tables 0xA40–0xA60).
- A process identity is a pc range, cut at 0x3000: `KUCon.PcCfg`, `KernelUSys.PmpPc` and `USt3`, `KChain8.CtxAll`, `KernelPmpSnip.cfg_of_snip` / `snip_addr` (test on 0x60), `cfgP0` / `cfgP1`. 34 files in `kernel/`, `priv/`, `user/` mention 0x2000, 0x3000, `cfgP*` or 0x9C; 55 in `compcert-bridge/`.
- Per-process PMP (C4c): `KernelPmpProc`, `KernelPmpSnip` (749 lines): two 15-word routines at 0x60 and 0x9C. The free zone [0x5C, 0x100) cannot hold a third (0xD8–0x114 overlaps `trap_entry` at 0x100).
- Programs: `KernelUProd` (552 lines), `KernelUCons`, `KernelUT`, `KernelUSys`, `KernelUSysR`: one `UT_*` per binary and per address; `RamOnly c` and `OwnSt c`: stack [0x4000, 0x6000) or [0x6000, 0x8000), binary in `c`. Output: `KOut.v` (`img_npn = 2`, automaton A–F producer then consumer, measure `mu` of 1 to 4 phases), `KLive`, `KHwOut`, `KHwLive`.
- Final theorems: `hw_system` (`KHw`), `hw_system_iso/ni/abs/sys`, `hw_output`, `hw_output_live`, `system_from_reset_C` (`KFinalC`) are stated on `imgP`, not on an arbitrary `P`. `Stat2` (`KChain8`) also fixes the message and the two binaries. T8: 20 files with `HnP : pr_npn P = 2`, hypothesis `cfg_of_snip cur <> cfg_of_snip next`; `T8End.v`: "more than two processes not handled".

## 2. What must be generalised
- A process → program table (entry address, PMP routine, stack, own region) in place of pc ranges: `PcCfg`, `PmpPc`, `USt3`, `CtxAll`, `cfg_of_snip` indexed by `p`.
- PMP: the hardware has only 4 TOR entries, but the routine rewrites them at every kernel exit. They bound what one process sees (2 disjoint regions, 3 if adjacent), not N. Context word 0 holds a routine address: one routine per process (zone to move) or one routine reading its table (a context has only 3 free words: 0, 33, 34).
- Isolation: `RamOnly`, `OwnSt`, `high_of_dyn`, `NIPhase`: "the others" becomes every `q ≠ p`; one `UCon` contract per program.
- Scheduling: the round robin is already proved for any `np`; the liveness measure `mu` grows with N (up to N phases per write). Output: the message depends on the set of programs. For arbitrary N only isolation and scheduling can be stated; output only for a fixed family of programs.
- Real bounds on N: 32 KiB RAM (kernel and data below 0x2000, 4 KiB of code per program, 8 KiB stacks: N = 3 needs smaller stacks, N > 4 needs more RAM, hence T6 and `system.v`); contexts in [0x840, 0xA00): 3 at most without moving the queues; PMP routine zone: 2.

## 3. Steps (working days, calibrated on C4c, C6, C7: about 1 day each; T8: 10 days)
0–1. Tests without proof, N = 3 layout and `Stat`: done (§5).
2. Identity by table: `PcCfg`, `PmpPc`, `CtxAll`, `cfg_of_snip`, PMP routines (4–5 d; the whole `processor` layer recompiles).
3. `UT` of the third program (1–2 d for `yield`; 4–5 d for a producer → relay → consumer chain, which also changes `consumer.c`).
4. Isolation and non-interference: `RamOnly`, `KIsoMem`, `KHwIso`, `KHwNI` (4–5 d).
5. Output: `KOut` automaton, `mu`, `KLive`, `KHwOut`, `KHwLive` (4–6 d).
6. Final theorems, T8, `tcb.md`, clean-clone verification (once or twice, 1 to 12 h each) (5–8 d).

Total for N = 3: 22–32 working days, 3–5 weeks with parallel sub-sessions. T8: 5–8 more days if the consumer is replayed over three-process rounds; otherwise the gap is named in `tcb.md`. **Main risk.** The process identity read from the pc and the per-binary `UT_*`: one change (the table) touches about 90 files and invalidates the `processor` layer. Second risk: the output automaton and T8 assume the producer's successor is the consumer.

## 4. Recommendation
N = 3 first, with a trivial third process (`yield`): it forces the table, per-index PMP, isolation and the round robin without touching the proved binaries or the output. Write the definitions indexed by `p` (not by "0 or 1") from this step, so that arbitrary N then needs only parameters and a larger RAM. A relay (N = 3 with a real flow) comes afterwards, separately. Arbitrary N from the start is rejected: output and T8 cannot be stated for it, and the isolation gain is the same.

## 5. Steps 0 and 1: results (2026-11-25, branch `n3-etape0`)
Three-process image without recompiling Coq: `mk-image.py --n3` starts from `KImageWords.v` (kernel, boot code, both programs unchanged), sets `np` to 3, adds process 2 (`sw/user/idle.s`: `ecall` loop) and changes one immediate of process 1's routine. Checks: `scripts/nproc-check.py` (the `image-emu.py` interpreter), `scripts/nproc-sim.sh` (Verilator, `isa-conf2` RTL), `proofs/kernel/KImageStat3.v` (new; no existing file modified).
- Layout: kernel, stubs, PMP routines 0 and 1: 0x0–0x7C0 (unchanged); PMP routine 2: 0x7C0–0x800; `cur`/`np` 0x800, contexts 0x840–0x9F0, queues 0xA00, tables 0xA40–0xA68, kernel stack 0x1000–0x1820. R-X code: process 2 0x1C00–0x1E00, 0 0x2000–0x3000, 1 0x3000–0x4000. RW stacks: process 0 0x4000–0x6000, 2 0x6000–0x7000, 1 0x7000–0x8000 (then the port): every user-mode store is above `lo = 0x4000`. Only change to the two existing routines: process 1's `pmpaddr2`, 0x6000 → 0x7000.
- Round robin 0, 1, 2, 0, ... over 2,144 `ecall`, output = repeated message (Verilator, 3 M cycles: 490 characters against 703 with two processes), no other trap. PMP: over all RAM, word by word and for R, W, X, each process has only its own regions (0 differences), RW regions disjoint, every successful access inside its process's region. `hostile.s` variant (14 forbidden accesses per round): 239 cause-5 and 429 cause-7 faults, nothing written outside its region, output correct (on the RTL too).
- `KImageStat3` (became `KImageStat.v` in step 2; pc2, rocq-guard, no axiom): `Stat2 imgP3` (`np = 3`), layout regions pairwise disjoint, RW PMP regions disjoint from the R-X code and above `lo`, kernel below 0x7C0. Gaps: the kernel treats an access fault as a `yield` that skips the instruction (`mepc + 4`), outside `TrapAny`; the consumer keeps RW on [0x7000, 0x10013000); `Rexec` lacks process 2's code and routine; SpecExec and QEMU not done.
Step 2 (proofs), in order:
1. Process → program table: `PcCfg`, `PmpPc`, `USt3`, `CtxAll`, `cfg_of_snip`, `snip_addr` indexed by `p` (today: pc < 0x3000 or not); `boot.s` and `KernelBoot` unchanged.
2. `RuserCode`, `RsnipK`, `Pcode` (hence `Pcode_below`, `Pcode_avoid`, `UEnv_of_Dyn`): add the code at 0x1C00 and the routine at 0x7C0; `KernelPmpSnip` (process 1: RW from 0x7000); the `processor` layer recompiles.
3. `UT` of process 2 (`yield` loop) in `KernelUSys`; `PmpPc` with three cases; `RamOnly` / `OwnSt` with three stacks.
4. `imgP` → `imgP3` in `KOut`, `KIsoMem`, `KHwIso`, `KHwNI`, `KFinalC`; `KOut` automaton for the order 0, 1, 2 and measure `mu` up to 6 phases.
5. Kernel: nothing (`kernel_trap_compiled` unchanged); T8: three-process rounds (`Hdiff`, `HnP`) or a named gap.

## 6. Step 2: status (2026-11-25, branch `n3-etape2`, checked on pc2, no `Admitted`, no new axiom)
Layout change with respect to §5: process 2 has no stack (it does not touch memory); the routine of process 1 stays the one of the two-process image (RW from 0x6000). Its PMP configuration is `cfgP2 = 0x00000D00` (entry 1 TOR R+X [0x1C00, 0x1E00), the others off), hence distinct from `cfgP0` and `cfgP1`: the process → program table is read from the pc (`CfgOfPc`, `SnipPc`: < 0x2000 → process 2, < 0x3000 → producer, otherwise consumer).
- **1. Table**: `cfgP2`, `adr0..3` and PMP lemmas for three configurations (`KernelPmpProc`); `SnipZ`, `cfg_of_snip`, `snip_addr`, `Snips` with three cases; `PmpAny`, `PmpPc`, `TrapAny`, `PcCfg`, `CtxAll`, the `UCon` class with three pc ranges. Compiled.
- **2. Code and routine**: routine `snip_head2` at 0x7C0 (`KernelPmpSnip`), `RuserCode` (+ `idle_prog` at 0x1C00), `RsnipK`, `Pcode_below/avoid`, `S_img`/`gate_img` (+ [0x1C00, 0x1E00); `pmp_p_machine_low` now holds only below 0x1C00), `UEnv` (+ code of process 2), `KImageLayout/Mem/Ex/Hex/Hex2/Boot`, `KSafeImg`, `KHwIrq`, regenerated `KImageWords.v` (`mk-image.py --n3`, `hex-to-coq.py`), `scripts/nproc-check.py` (A–D: OK, 3 M instructions). Compiled.
- **3. UT**: `KernelUIdle` / `KernelUIdleN`: three phases (start 0x1C00 up to the `ecall` of 0x1C04; resume 0x1C08 up to the `ecall` of 0x1C0C; resume 0x1C10: `j _start` then the start), `user_UT`, `user_UTN`, `user_UTR`, `user_UTRV` with nine resume points; `OwnSt` unchanged (no store for `cfgP2`, `pmp_p2_store_none`); `InReg`, `user_load_confined`, `user_fetch_confined` with three cases. Compiled.
- **4. `imgP` = three processes** (`npn = 3`, doms [0;1;2]): `KImageStat`, `KIsoMem`, `KHwIso`, `KHwNI`, `KFinalC`, `KFinal`, `KReset`, `KHwL` compiled.
- **5. Output (`KOut` and its 14 dependents)**: compiled, all 76 files of `kernel-build.sh` (`make -k` of the `kb` folder on pc2, no error, no `Admitted`). Changes:
  - Loop of process 2: `li a7, 0 ; ecall ; li a7, 0 ; ecall ; j _start` (`sw/user/idle.s`, `idle_prog`, 5 words 0x1C00–0x1C14, `idle_words`): two `ecall` sites (0x1C04 and 0x1C0C), resumes 0x1C08 and 0x1C10. Image regenerated (`mk-image.py --n3`, `hex-to-coq.py`), ranges 7168..7188 (`KImageEx`, `KHwIrq`), `XAt xa 0x1C00 5` (`UEnv`), `KImageHex` (segment 0x1C14–0x2000), `len_idle = 5`. `scripts/nproc-check.py` (A–D): OK, 600,000 instructions, 2,148 traps in round-robin.
  - `TrapSite`: `(pcE = 0x1C04 \/ pcE = 0x1C0C) /\ IdleRp r`; `USt3`: 0x1C00, 0x1C08, 0x1C10; `ValsAt` with seven conjuncts (0x1C00 or 0x1C10 → 0x1C04, 0x1C08 → 0x1C0C); `KUConImg` with nine points.
  - `KOut`: `Auto` with nine states (A–F, plus GB, GD, GF: process 2 after B, D, F, with the conditions on the contexts of processes 0, 1 and 2); `agree_*` at `3 2`, `mod 3`; measure `mu` from 1 to 6 (D 1, C 2, GB and GF 3, B and F 4, A and E 5, GD 6); GD always resumes at 0x1C08, GB at 0x1C00 and GF at 0x1C10. Bounds of `KLive`, `KBoundSys`, `KBoundDischarge`, `KSafeN`, `KHwCycles`: six phases (`6 * (17 + Bk)`) instead of four.
  - `KTwoRun.good2_stepC`: extra hypothesis `SixPc` (process 2 has no canonical action: its a1 is not fixed by the resume point); the T8 calls (`T8ConsMsgLog`, `T8KernelQ`) must provide it.
  - `Print Assumptions` of the final theorems (`system_from_reset_O`, `hw_output`, `system_output_live`, `hw_output_live`, `p4mm_output_progress`, `hw_output_sys`, `hw_system_iso`, `hw_system_ni`, `system_from_reset_C`, `output_char_cycles_final`, `hw_char_cycles`, `hw_served`, etc.): 29 théorèmes finals vérifiés, uniquement `propositional_extensionality`, `functional_extensionality_dep` et `eq_rect_eq` (aucun autre axiome).
- **T8** (`proofs/compcert-bridge`): not replayed; the hypotheses `pr_npn P = 2`, `cfg_of_snip cur <> cfg_of_snip next` and `Stat2 imgP` no longer hold on this branch, `good2_stepC` requires `SixPc`. Gap named in `docs/tcb.md`.
