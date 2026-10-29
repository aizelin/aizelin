# J5 — Microkernel (2026-10-20)

[Français](j5-micronoyau.md) · **English** — translation of the French document, which remains the reference.

## Plan

- **J5.1** abstract specification and isolation — **done**: `proofs/kernel/AbsKernel.v`, 0 axioms (`Print Assumptions noninterference`: “Closed under the global context”).
- **J5.2** concrete specification: the kernel's state in memory (process tables, endpoint queues, trap contexts = the 144-byte area of `trap_entry`), in bedrock2's separation logic; abstraction function to `AbsKernel.State`.
- **J5.3** bedrock2 code of `kernel_trap` (system calls `send`, `recv`, `yield`); functional correctness of each call against the abstract specification (LiveVerif or a direct proof on `cmd`).
- **J5.4** instantiating `compiler_correct` for `kernel_trap`: provides the assumption `Hk` and the assumption `Hpk` of `kernel_then_exit` (linking `machine_ok` to the entry of `trap_exit`).
- **J5.5** end-to-end isolation of the kernel: composition of J5.1, J5.3 and J4.

## J5.1 — the model

A process `p` in a domain `dom p`; endpoints `e` with a sender domain `ep_src e` and a receiver domain `ep_dst e` (static configuration). State: a local state per process, a queue per endpoint. Operations of a process: `Compute f` (any local computation), `Send e` (allowed if `ep_src e = dom p`, appends its local state to the queue), `Recv e` (allowed if `ep_dst e = dom p`, takes the head into its local state). Refused operations have no effect. The scheduler is arbitrary: the theorem holds for every sequence of actions.

`flows a b`: there is an endpoint from `a` to `b`; `reach` is its reflexive transitive closure. What `d` sees (`eqv`): the local states of its processes and the queues that arrive to it.

**Theorem `noninterference`**: if two sequences of actions only differ by actions of domains that do not reach `d` (relation `Related`), and if the initial states agree on the view of all the domains that reach `d`, then the final states agree too. Classic “unwinding” proof: `local_respect` (an action of a domain that does not reach `d` changes nothing that matters) and `step_consistent` (an action of a domain that reaches `d` behaves the same in two states that agree).

**What it does not say**: the model has no timing channel, no observable scheduling, no shared memory; the local state is a single integer. It is a specification, not yet the kernel. The links with memory and code are the subject of J5.2 to J5.4.

## J5.2 — memory layout (2026-10-20)

`AbsKernel.v` gains a capacity `cap`: `Send` has no effect if the queue is full (the lemmas `local_respect`, `step_consistent` and `noninterference` are redone, still without an axiom).

`proofs/kernel/Layout.v`: memory is a function `nat -> nat` (words); the local state of process `p` is at word `p`; endpoint `e` takes `cap + 1` words from `qb e` (counter, then the messages from oldest to newest; removal **shifts** the messages, which avoids any modular arithmetic). Assumptions on `qb`: above the process table, pairwise disjoint areas. `abs` is the abstraction function; `impl` implements `Compute`, `Send`, `Recv` on memory.
- `impl_wf`: the invariant “each queue holds at most `cap` messages” is preserved;
- `impl_refines`: for every valid action (process and endpoint within bounds), `abs (impl m a)` agrees with `step (abs m) a` on the processes and endpoints within bounds.

Remaining for J5.3: implement `impl` in bedrock2 (the shifting loop of `Recv`) and link the functional memory to the compiler's separation logic.

## J5.3a — the `send` call in bedrock2 (2026-10-20)

`proofs/kernel/KSend.v`: `send(q, cap, v)` written in bedrock2 (`func!`), with its separation-logic specification and its proof `send_ok` (bedrock2 program logic with leakage, `Print Assumptions`: no axiom).
- Representation: `queue q used free` = `scalar32 q |used|` ⋆ `array scalar32 4 (q+4) used` ⋆ `array scalar32 4 (q+4+4|used|) free`; the capacity is `|used| + |free|`.
- Specification: if `free = []` the queue is unchanged and `send` returns 0; otherwise `send` returns 1 and the queue becomes `queue q (used ++ [v]) rest` (lemma `queue_push`, which only relies on `array_append`/`array_cons`).
- The leakage trace is hidden in `exists k', K = k' ++ k` (tactic `close_trace`): the specification says no more about it.

Pitfalls: `seprewrite` with a lemma that fails does not say why (“No matching clauses for match”); the `iff1` is rewritten cleanly with `apply (proj2 (Proper_sep_iff1 _ _ lemma _ _ (reflexivity _) m))`; `ring` can handle `Zmod.of_Z` for address equalities.

Remaining for J5.3: `recv` (shifting loop, loop invariant), `compute`/the dispatch `kernel_trap`, then the link between `queue` and `Layout.impl` (J5.4).

## J5.3b — the `recv` call in bedrock2 (2026-10-20)

`proofs/kernel/KRecv.v`: `recv(q)` returns `(ok, msg)`; if the queue is empty `(0, 0)`, otherwise `(1, head)`: the head message is read, the following ones are shifted by one slot by a loop `while i + 1 < c`, then the counter is decremented. `recv_ok` is proved (no axiom).
- Specification: `used = []` ⇒ queue unchanged; `used = x :: rest` ⇒ `msg = x` and the queue becomes `queue q rest (junk :: free)` (the freed word holds a leftover, hence the `junk`, irrelevant for the abstraction).
- Loop (`LeakageLoops.tailrec`, a ghost `j`): invariant “the first `j` words of the queue are `firstn j rest`, the rest is `skipn j (x :: rest)`”, measure `|rest| - j`; the step uses `array_cons` twice, `firstn_S_snoc` and `array_append`.
- Pitfalls: `tailrec` first takes the list of the types of the **ghosts** (not the locals); the number of `_` after `lt` is `3 + number of ghosts`; `Set Printing All` on an assumption `unsigned br = 0` shows that `br` is a local definition (`unfold br`); once a trace `k'` is introduced by `straightline`, `close_trace` needs `unfold k'`.

Remaining for J5: the dispatch `kernel_trap` (system call, context update), the link between the `queue` memory and the function `Layout.impl`, and the instantiation of `compiler_correct`.

## J5.3c — `syscall` in bedrock2 (2026-10-20)

`AbsKernel.v` is generalised to arbitrary values (`Context {V : Type}`): the local state of a process can be a word. `Layout.v` (functional memory) is kept but is no longer on the critical path: the concrete kernel refines `AbsKernel.step` directly in separation logic.

`proofs/kernel/KArr.v`: a generic lens on bedrock2 arrays (`array_lens`: an element and how to replace it; `array_split`, `array_setn`).

`proofs/kernel/Kernel.v`:
- `syscall(cbase, p, qbase, tdom, tsrc, tdst, ne, cap)`: reads `a7` (number), `a0` (endpoint), `a1` (value) in the context of process `p`; number 1 = `send`, 2 = `recv`; checks `e < ne` and the permission (`tsrc[e] = tdom[p]` for sending, `tdst[e] = tdom[p]` for receiving) before calling `send`/`recv` of `KSend`/`KRecv`.
- Layout: all the contexts form **a single array of words** (36 per process; local state = word 11 = `a1`); the queues form an array of `queue` elements.
- `syscall_ok` proved: the memory result refines `AbsKernel.step` applied to the decoded action (`decode`): `Send e`, `Recv e` or `Compute id`, for the 9 cases (number, bound, permission, queue full/empty).

Remaining: `kernel_trap` (advancing `mepc`, round-robin scheduling), then the `compiler_correct` link (J5.4) and the end-to-end isolation (J5.5).

## J5.3d — `kernel_trap` in bedrock2 (2026-10-20)

`kernel_trap(cur, cbase, qbase, tdom, tsrc, tdst, np, ne, cap) ~> nextctx` (in `proofs/kernel/Kernel.v`): reads the current process `p` (word at address `cur`), advances its `mepc` by 4 (context, word 32), calls `syscall`, moves to the next process round robin (`p+1`, wrapped to 0 at `np`), writes `p` into `cur` and returns the address of the next context (`cbase + 144·p`).

`kernel_trap_ok` proved (`Print Assumptions`: *Closed under the global context*, no axiom):
- trace: a suffix of the input trace, no I/O;
- memory: `cur` holds `(p+1) mod np`, the contexts and the queues are replaced by `ctxs'`, `qs'` of the same lengths, the capacity invariant preserved; **`ctxs_rel p ctxs ctxs'`** (added on 2026-10-21 for the chaining of phases): only the `a1` slot (index 11) of each context and the saved `pc` of the current process (index 32) may change, so the `ksp` word (index 35) of each context survives the kernel (specifications of `syscall` and `kernel_trap`; proofs redone in `Kernel.v`);
- `agree_abs`: the abstract state (`absOf ctxs' qs'`) coincides with `AbsKernel.step` applied to the initial abstract state and to the decoded action of process `p` (advancing `mepc` is not visible in the abstract state: lemmas `decode_setn_pc`, `absOf_setn_pc`, `agree_final`).
- arithmetic of the increment/wrap to zero: `inc_eq_iff`, `next_wrap`, `next_nowrap`.

Remaining: instantiating `compiler_correct` for `kernel_trap` and linking to `kernel_then_exit` (J5.4), end-to-end isolation (J5.5). The link with `Layout.v` is no longer needed.

## J5.4a — the compiled kernel (2026-10-20)

**Constraint discovered**: bedrock2's compiler limits the number of arguments of a function (8 registers `a0..a7`); `kernel_trap` had 9 and `compile` failed. The number of processes `np` is now read from memory: `cur` points to a block of two words (`cur` = current process, `cur+4` = `np`). `kernel_trap_ok` is redone with this precondition (still 0 axioms).

`proofs/kernel/KCompile.v`:
- `fs_kernel = &[,kernel_trap; syscall; send; recv]`; `compile` succeeds (295 instructions, required stack 57 words, `kernel_trap` at offset 848); `valid_src_funs` is `true`;
- `kernel_specs`: `spec_of_kernel_trap` in the concrete environment (chaining `send_ok`, `recv_ok`, `syscall_ok`, `kernel_trap_ok`);
- `kernel_trap_compiled` (through `compiler_correct_wp`): from a RISC-V machine whose memory satisfies the precondition of `kernel_trap` (the compiler's `machine_ok`, pc at the entry, `ra = ret_addr`, arguments in `a0..a7`), the execution reaches `ret_addr` with `a0 = nextctx`, the memory of the postcondition (contexts and queues updated, `cur` advanced), the I/O log unchanged, `machine_ok` preserved and an `agree_abs` with `AbsKernel.step`.
Axioms of `kernel_trap_compiled`: `propositional_extensionality` and `functional_extensionality_dep` (like bedrock2's `memequal` example; two of the three axioms of `docs/tcb.md`).

Remaining (J5.4b): the bridge with `kernel_then_exit`. On exit from the compiled kernel `sp` is the kernel stack whereas `trap_exit` expects `sp = ctx`: a linking instruction `mv sp, a0` is needed before `exit_prog`, then linking `machine_ok` to the assumptions `Hpk` (code of `exit_prog` in `Rexec`, words of the context readable).

## J5.4b/c — compiled kernel + exit (2026-10-20)

**Two mismatches discovered and fixed.**
1. *Instruction set*: the compiler was instantiated with `RV32I` while the processor refines `RV32IM` (`patches/bedrock2/0002`). `KCompile.v` is instantiated with `RV32IM` (`bitwidth_iset 32 RV32IM`), like `end2end`; the `runsTo` of `compiler_correct_wp` is then identified by unification with that of `kernel_then_exit`.
2. *Context register*: on exit from the compiled kernel, `sp` is the kernel stack and the context of the next process is in `a0` (return value), whereas `trap_exit` expected `sp = ctx`. `KernelExit.v`: `exit_prog_a0 = [csrw mscratch,a0 ; csrr sp,mscratch] ++ exit_prog` (37 instructions) and `trap_exit_a0_correct` (same conclusion as `trap_exit_correct`, `mscratch` written twice with `ctx`); `KernelRoundtrip.v`: `ExitFinalA` and `kernel_then_exit_a0`.

**Bridges `machine_ok` → `CodeAt`/`XAt`** (`proofs/kernel/KLink.v`): `program_CodeAt` (a `program` in separation logic, without `InvalidInstruction`, gives `CodeAt`: loading the encoding through `load_Z_of_sep`, `verify` through `invert_ptsto_instr`) and `program_XAt` (the footprint of `program` included in the `xaddrs` gives `XAt`).

**Theorem** (`proofs/kernel/KEnd.v`) `kernel_roundtrip`: for the memory of `kernel_trap` (precondition of `kernel_trap_ok`), a compiler `machine_ok` where `Rexec = program RV32IM ret_addr exit_prog_a0` (the exit code is stored at the kernel's return address), `hw_ok h1`, `cbase` aligned and the context table without overflow, and the global safety `RT … PostU`: every execution from the initial machine (pc at the entry of `kernel_trap`, `ra = ret_addr`) reaches a state where `KPost` holds (postcondition of `kernel_trap_compiled`, including `agree_abs` with `AbsKernel.step` and `a0 = ctx` of the next process) then, 37 steps later, the exit state `ExitFinalA` (pc = restored `mepc`, mode = MPP, registers restored from the memory left by the kernel) from which the continuation remains safe.
Axioms of `kernel_roundtrip` (`Print Assumptions`): `propositional_extensionality` and `functional_extensionality_dep`.

**Assumptions not proved here** (they remain assumptions of the theorem): `RT … PostU` (global safety in “elimination” style, as for `kernel_then_exit`), `machine_ok` at the kernel's entry, and `hw_ok` (no assumption on the PMP in M mode any more since 2026-10-20: see `KernelRT2.RT_after_base`). Building them for the real state after `trap_entry` (execution of the entry stub, `jal` to `kernel_trap`) is the work of J5.5.

**Build**: `scripts/kernel-build.sh` compiles `proofs/kernel/*.v` (in the order `AbsKernel KArr KSend KRecv Kernel KIso KCompile KLink KEnd`) against a tree where `make processor` is done; it prints the axioms.

## J5.5 — end-to-end isolation (2026-10-20)

`proofs/kernel/KIso.v`, **0 axioms** (`Print Assumptions`: *Closed under the global context*).

**Concrete execution model.** State `CS = (ctxs, qs, cur)`. Two kinds of steps:
- `CUser`: the current process computes in user mode; only its 36-word context block changes, which reads in the abstract as `Compute` on its local state (word 11);
- `CTrap`: the kernel handles a trap; the precondition of this step is exactly the postcondition of `kernel_trap_ok` (`agree_abs` with `AbsKernel.step` on the decoded action) and `cur` becomes `(cur+1) mod np`.
`KEnd.KPost_cstep` (0 axioms) shows that the postcondition `KPost` of the compiled kernel (`kernel_roundtrip`) is a `CTrap` step.

**Results.** `sim_step`/`sim_run`: every well-formed (`wf`) concrete execution is simulated by the abstract execution (`run` of `AbsKernel`), on the valid indices; `run_congr` (agreements propagate through `step_congr`); and

`isolation_concrete`: two concrete executions whose sequences of actions are `Related d` (they only differ by domains that do not reach `d`) and whose initial states agree (`eqv_reach d`) give, at the end, the same local-state words (a1) for all the processes of `d` and the same queues whose receiver is `d`.

**What the theorem does not cover (remaining assumptions/models)**:
1. `CUser` is a *modelling assumption*: the user execution only touches the context block of its process (and its own memory). The proof requires composing `trap_entry` (saving into the process's block), the PMP (memory of the other processes inaccessible in U mode) and the behaviour of the user programs (J6/J7: CompCert); **Update (2026-10-20, J6)**: this assumption is now proved at machine level by `KChain4.user_phase_cycle` (confinement by the PMP of every RV32IM execution in U mode, `docs/j6-programmes-utilisateur.md`), under its explicit assumptions (safety, memory layout, user CSR instruction without an unhandled trap).
2. chaining the `CTrap` steps of the model with the machine executions of `kernel_roundtrip` (the memory state after `trap_exit` and `mret` gives back a `CS`, including `mscratch`, `mepc`) is not written: each step is justified individually but the induction over the whole machine execution remains to be done (done since: the chaining of phases, `KChain9`/`KChain10`, see [j8-theoreme-final.en.md](j8-theoreme-final.en.md));
3. the assumptions of `kernel_roundtrip` (`RT … PostU`, `machine_ok` at entry) (discharged since in the final theorem);
4. the abstract action of a process only depends on a7/a0/a1: isolation is about these words and the queues, not about the other registers nor the user memory (memory isolation since: `KHwIso.hw_system_iso`, C4).
