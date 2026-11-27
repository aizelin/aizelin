# Non-interference with interrupts — phase 1 (2026-11-27)

[Français](irq-noninterference-cadrage.md) · **English**

Chosen direction (option b): prove isolation and output **with** timer interrupts, hence eventually remove `IrqOff`. Phase 1: observation, handler specification, target statement, proofs to reopen. No theorem or Rocq file modified; the verified image is unchanged. Follow-up: `docs/latence-irq-cadrage.en.md` (latency bound).

## Status (2026-11-27)
User decision: option (a) single shot first, then (b) periodic. Work on branch `irq-phase2`, in steps following the § 5 table; each step verified then merged into `main`.
- **Step 1 done** (built on pc2, `Print Assumptions`: "Closed under the global context", no axiom): `proofs/kernel/KTrapIrq.v` defines `kernel_trap_i` (reads `mcause` at `ctx + 132`; synchronous cause: calls the unchanged `kernel_trap`; interrupt: `mepc` untouched, no system call, round-robin) and proves `kernel_trap_i_ok`: its specification is the § 2 disjunction (`ctxs_irq`: contexts and queues unchanged, or `ctxs_trap` + `agree_abs` as for `kernel_trap`), bound `nb k' ≤ 20 + capn` (to be tightened). Added to `scripts/kernel-build.sh`. `kernel_trap` and the verified image are unchanged; `boot.s` is not modified yet (it comes with the image step).
- **Verification of `main` d051eba** in a fresh clone on pc2 (`processor` reused: `proofs/priv`, `patches`, `env` unchanged since baaf9d1): `kernel-build.sh` rc 0, 76 `.vo`, `KTrapIrq` included. Finding: the `Print Assumptions` block of `kernel-build.sh` was broken by the step 1 merge (a space lost in `KIso KChain`); fixed, block replayed (see below).
- **Step 2, additive part** (built on pc2, a single axiom: `functional_extensionality_dep`, as for `tramp_correct`): `proofs/priv/KernelTrampIrq.v` (`tramp_irq_prog`: the trampoline plus `csrw mie, zero` before the jump, 10 instructions, `jal_imm` to decrease by 4; `tramp_irq_correct`: same registers as before, `mie` ← 0) and `proofs/priv/KernelBootIrq.v` (`boot.s` arming `MTIE`/`MPIE`: the last word `csrw mstatus, zero` and the `mret` become a jump to 0xd8 to `li t0,0x80 ; csrw mie,t0 ; csrw mstatus,t0 ; mret`; `boot_irq_correct`, 26 steps, final state expressed with `exec_list`/`csr_set`). Choice: `csrw mie, zero` is unconditional (every kernel entry, not only on interrupt): same effect, one instruction without a branch. Files added to `scripts/mk-priv-bridge.sh`; nothing is wired into the image or the chain (`KImage*`, `KChain*`, `static_ok` unchanged).
- Remaining: wire the trampoline and `boot.s` into the image (`static_ok`, `KImage*`), recompilation (`KCompile`, `KChain*`), user step with `irq_entry`, `HInvI` and variants, liveness, `tcb.md`.

## 1. The current kernel treats an interrupt as a faulty `yield`
Reading: `kernel_trap` (`proofs/kernel/Kernel.v`) never reads `mcause`. It always advances the saved `mepc` (context + 128) by 4, decodes the process's `a7`/`a0` as a system call (`decode`: `Send`/`Recv` if `a7 ∈ {1, 2}`), then switches to the next process. `ctxs_trap` says so: "the process resumes 4 bytes after its `ecall`".

Simulation (`scripts/irq-noyau.sh`, `scripts/irq-noyau.py`): the real image of `KImageWords.v`, kernel, stubs and processes unchanged; only `boot.s` is modified (jump to 0xd8, in the gap left after the PMP routines, to `li t0,0x80 ; csrw mie,t0 ; csrw mstatus,t0 ; mret`: `MTIE = 1`, `MPIE = 1`). Lab bench, Verilog with a 4,096-word instruction memory (the one in `verif/formal/gen` has only 1,024: 0x2000 folds onto 0), `+mtimecmp = 0xbb8`.
- 18 interrupts in 20,000 cycles, all with cause `0x80000007`; **all 15 measured resumptions are at `mepc + 4`**: the interrupted instruction is never executed (first case: `mepc = 0x2000`, resumption `0x2004`).
- The `MTIP` wire stays high (the kernel never re-arms the comparator): every `mret` to U-mode is followed by a new interrupt before any user retirement. Each process advances one word per round without executing anything: livelock, no more output.
- Whatever `a7`/`a0` the interrupted process holds would in addition be taken for a `Send`/`Recv`.
- Conclusion: the current kernel is not safe with `MTIE` open (skipped instructions, phantom system call, no progress). This is what `IrqOff` rules out today. The modified `boot.s` also violates `static_ok` (`KHwIrq`: no executable word writes `mie`).

## 2. Interrupt handler specification
The cause is read from the context (`ctx + 132`, stored by `trap_entry`); bit 31 set = interrupt. `kernel_trap'` (bedrock2, same signature):
```
p = load4(cur); np = load4(cur + 4); c = cbase + 144 * p;
cause = load4(c + 132);
if (cause >> 31) == 0 {            // synchronous trap: unchanged
  pc = load4(c + 128); store4(c + 128, pc + 4); syscall(...)
}                                   // interrupt: mepc untouched (no +4, no system call)
p = p + 1; if p == np { p = 0 }; store4(cur, p); nextctx = cbase + 144 * p
```
- Abstract side: an interrupt is `Act p (Compute id)`; `AbsKernel.step` leaves the state unchanged and the abstract kernel already accepts any action sequence, so `noninterference` and `abs_isolation` do not change.
- Concrete side: `ctxs_irq` = like `ctxs_rel` (only the `a1` cells move; here none) **without** advancing the saved pc; `kernel_trap_ok` becomes a disjunction on bit 31 of `mcause`.
- Invariant to keep: `MPIE = 1` after every `mret` (the kernel runs with `MIE = 0`, it is never interrupted).

Timer arming (decision to take: the handler must drop the wire, otherwise the § 1 livelock):
- (a) one-shot: `csrw mie, zero` in `trap_entry` on an interrupt cause (asm, proved at ISA level like `KernelEntry`). After the first interrupt the state satisfies `IrqOff` again. Cheapest; the arrival instant is arbitrary, but there is only one.
- (b) periodic: write `mtimecmp` (CLINT, 0x02004000) from the kernel. One more MMIO event in the log (`outlog` loses "no other event": `KHwOut`/C6 reopened) and a `mtime` read (oracle input). The only option giving an unbounded number of interrupts.
Recommendation: (a) first (verifiable milestone), (b) afterwards.

## 3. Target statement
`HInvI`: `HInv` without `IrqOff`, with `MieOk` (`mie ∈ {0, MTIE}`, `msie = 0`), `MPIE = 1` outside the kernel, and `Unch`.
1. `shadow_step_I`: for every `b` (free `mtip` wire), `sat_step_irq b (run1) s0 (SysInvI ∧ Unch ∧ MieOk)`. The `irq_taken` case adds the `irq_entry` step: `mepc = pc` aligned, `mcause = 0x80000007`, M-mode, pc = `mtvec`, `MIE ← 0`.
2. `SysInvI s := runsTo XSI s (Good2 imgP)` with `XSI s Q := ∀ b, sat_step_irq b run1 s Q` (the hardware's permissive step: interrupt taken or normal instruction): every execution, whatever the wire, reaches a good state.
3. Final theorems, same shapes, `HInv` → `HInvI`: `hw_system_I`, `hw_system_abs_I`, `hw_system_iso_I`, `hw_output_I` (log = prefix of repeated "Hello from CompCert", no other event), then `hw_output_live_I`. Axioms unchanged.
4. Non-interference: two executions differing only in the `mtip` wire and in actions of domains that cannot reach `d` give the same view of `d` (local states, incoming queues), by `AbsKernel.noninterference` on the action sequence where each interrupt is a `Compute id`.
Not stated: when the interrupt is taken (latency: `latence-irq-cadrage.en.md`); no timing channel.

## 4. Proofs to reopen
| Area | Files | Work |
|---|---|---|
| Invariant | `KHw.v` (`IrqOff`, `HInv`, `shadow_step`, `irq_off_not_taken`, `hinv_step`) | `MieOk` replaces `IrqOff`; `irq_off_not_taken` becomes the `irq_taken` case |
| Shadow-step variants | `KHwL`, `KHwIso`, `KHwNI`, `KHwOut`, `KServed`, `KHwSimN`, `KHwCycles` (`xs_step_inv`, `runsToN_inv`), `KHwProg` | 9 files repeating `IrqOff`: same mechanical change (hardware layer ≈ 1,560 lines) |
| `static_ok` | `KHwIrq`, `KernelIrq`, `KernelIrqRun` (`FetchOK`, `run1_irq`) | "no write of `mie`" becomes "the only write is `boot.s`'s (`0x80`)" |
| Image | `boot.s`, `KImageWords`, `KImageHex*`, `KImageStat`, `KernelBoot*` | `boot.s` opens `MTIE`/`MPIE`: re-prove `boot_correct`/`boot_RT`, adapt segments |
| Stubs | `KernelEntry`, `KernelExit`, `KernelTramp`, `KernelSaves` | entry on interrupt (`mepc` = unretired pc, `mcause ≥ 2³¹`): lemmas already general in `mepc`/`mcause`, to check; option (a): one more instruction |
| Kernel | `Kernel.v` (`kernel_trap`, `ctxs_trap`), `KCompile`, `KChain*`, `KKernelCost`, `KBound*` | `kernel_trap'`, branch on `mcause`, cost (a few more steps), recompilation by `compiler_correct_wp` |
| User step | `KernelUT*`, `KernelUser*`, `KernelU*N`, `KChain9` (`LiveC`) | a user step may be replaced by `irq_entry`: each `runsTo` gains a case; memory confinement unchanged (no write) |
| Final theorems | `KHw`, `KHwL`, `KHwIso`, `KHwOut`, `KHwLive`, `KFinalC`, `KReset` | statements re-read, proofs follow |
| Hardware | `top_gap_props.v` (9 cycles per retirement), `irqSample` | `irqSample` already fires outside retirement; trap entry at retirement is already verified (`top_trap_props.v`) |
Out of scope: T3, T4, T6.

## 5. Estimate (working days)
| Step | Days |
|---|---|
| Decision (a)/(b), `kernel_trap'`, `ctxs_irq`, `boot.s` | 3–4 |
| `Kernel.v`, `KCompile`, `KChain*`, `KBound*` (recompilation, cost) | 6–9 |
| User step with `irq_entry` (`KernelUT*`, `KernelUser*`, `KChain9`) | 8–12 |
| `static_ok`, `boot_correct`, `KImage*` | 4–6 |
| `HInvI`, 9 variants, final theorems | 5–8 |
| Liveness (`KLive`, `KHwLive`, `KHwProg`) with a free wire | 4–6 |
| `tcb.md`, fresh clones, bilingual docs | 3–5 |
| **Total, option (a)** | **33–50** |
Option (b) adds 8–12 days (CLINT in the kernel, MMIO log). Main risk: the size of the software chain (136 files, ≈ 31,000 lines) that assumes an interrupt-free `run1` step. Second: liveness with a free wire (the process must progress despite repeated interrupts; without re-arming, the § 1 livelock).

## 6. Reproduction
```
scripts/irq-noyau.sh    # variables: CLONE, GEN (4,096-word Verilog), MTC (wire cycle, hex), CYCLES, OUT
```
