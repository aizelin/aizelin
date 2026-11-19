# T8 L6: closure

[Français](t8-cloture.md) · **English**

State of branch `t8-compcert-riscv-coq` (nothing in `main`). Last green full replay: head `3c4a99b` (main PC, fresh clone, 2026-11-19, `T8ProdReset`, `T8KernelQ`, `T8ConsQ` and `T8ConsEmpty` included), see [t8-plan.en.md](t8-plan.en.md) ("Last replay"). Since `6999e2a`: `T8ProdQueue3` and `T8ConsSimEnd` are added; `T8ConsSimRounds`, `T8EcallFirstCons`, `T8EcallFirstConsFull`, `T8LinkConsC1`, `T8LinkConsC2` and `T8LinkConsC3` are modified (`segment_main_cons` exports `s'`). Axiom audit and counts by name: same file.

## Final statements

| Statement | Content | Hypotheses |
|---|---|---|
| `T8Validate` and `T8Producer`/`T8Consumer` (449 theorems) | each program's CompCert AST of `main` reads back in the shipped binary (the `.elf` bytes); any one-bit alteration is refused; printed `.s` text ≡ AST | none beyond the axioms |
| `T8ProdSimEnd.producer_end_to_end` | from the post-reset state (`DynBoot`, `UHi`, `hw_okM`, `StRet` of `boot_head`), the kernel installs the producer and, for every `n`, after `6 + 15 n` CompCert steps the simulation `SIMS` with the riscv-coq execution holds at every `ecall` resume | `Hp`, `Hm0`, `Hinst`, start state |
| `T8ConsSimEnd.consumer_end_to_end` | consumer start-up and rounds (`PRSC`, `NM`, `SIMX`), **conditional on `Hq`**: `Hq` is universal over the `ECONC` states and false from the first real resume (`T8ConsQ.consumer_first_recv_not_nm`); the statement is true ex falso (`T8ConsEmpty.consumer_Hq_vide`: under `Hq`, the real start-up reaches `False`). the statement is then true ex falso. **It establishes nothing about the image's consumer execution; restricting `Hq` does not save it**; it is not an "end-to-end consumer" | `Hp`, `Hm0`, `Hinst`, start state, **`Hq` (universal, false as a proposition)** |
| `T8ProdQueue2.producer_queue2` | for `n <= 3`, after `n` rounds of the `producer_end_to_end` execution, the log of bytes entered into kernel queue 0 is `sentb n` (byte `i` of `msg`, `n+1` sends) and `SIMS` holds | those of `producer_end_to_end` |
| `T8ProdQueue3.producer_queue_sub` | for every `n`, queue 0 is a subsequence of the sends: a **weak** statement (`SubL [] l` is true), it does not exclude losing every message; the exact result is `producer_queue2`, `n <= 3` | same |

## Named hypotheses: true or false in the real execution

| Name | Content | In the real execution |
|---|---|---|
| `Hp : Archi.ptr64 = false` | abstract CompCert parameter set to the 32-bit target | true (RV32) |
| `Hm0 : Genv.init_mem prog = Some m0` | the AST's memory initialization succeeds | true, **proved**: `T8Prod.init_mem_ex`, `T8Cons.init_mem_ex` (`Genv.init_mem_exists`) |
| `Hinst : external_functions_sem = T8Sem.sys_sem` | chosen semantics of external calls (`sys_send`, `sys_recv`, `sys_yield`) = the `ecall` contract; `sys_sem_properties` is proved, hence compatible with CompCert's `external_functions_properties` | a modelling choice, not a fact of the execution: the theorem holds for this semantics |
| start state (`hw_okM`, `DynBoot`, `UHi`, `StRet`) | machine state after reset and `boot_head` | established for the real image by `KReset.dynboot_hex2` (`DynBoot`, `UHi`, `KImageHex.R_img`); `StRet … s0` has the same shape as in `KFinalC.system_runs_hex_C` (`boot_RT` gives the `StRet`); no T8 "from reset" corollary instantiates it (see the plan) |
| **`Hq`** | every `sys_recv` of the consumer returns `0xFFFFFFFF` | **false** as soon as a message is queued; only the consumer's start-up and segments are established without `Hq`; its rounds are under `Hq` |
| message path | the consumer writes the received byte by `sw` from an integer address to `0x1001200c`: no CompCert semantics (`T8Cons.sw_vint_stuck`, `consumer_msg_prefix`) | **not covered**; a gap, not a hypothesis |
| queue not full, `n > 3` | queue capacity is 4; on a full queue the kernel drops the send with no return code and the producer does not test it | `producer_queue2` is proved only for `n <= 3`; for `n > 3` only the subsequence is proved (loss is possible, neither established nor excluded) |

`StartLog` is the `n = 0` case of `producer_queue2`. `RoundJoint`, with no capacity guard, is false for a full queue (`round_joint`, `T8ProdQueue2`, requires `length lg < 4`): it and the old `producer_queue` statement are **removed** from the code.

`T8ProdReset.producer_end_to_end_reset`: `producer_end_to_end` from the image's reset (`KReset.mach_img2 regs`). Exact precondition: `hw_okM h`, `regs_initialized regs`, `StRet … s0` on `img_mem` (that of `KFinalC.system_runs_hex_C`), `Hp`, `Hm0`, `Hinst`; `DynBoot` and `UHi` come from `KReset.dynboot_hex2`. Same ten axioms. Compiled by the sub-session, replayed in full (head `3c4a99b`).

## Axioms

`Print Assumptions` listings of the `3c4a99b` replay: `Archi.ptr64`, `Asm.high_half`, `Asm.low_half`, `Events.external_functions_sem`, `Events.inline_assembly_sem` (CompCert parameters), `functional_extensionality_dep`, `classic`, `propositional_extensionality`, `sig_not_dec`, `sig_forall_dec` (classical; the last two come from Flocq); no other. The detail (where each enters, effect on the theorem) is in the "Rocq axioms" section of [tcb.en.md](tcb.en.md). `rocqchk` (head `016b1b0`): `rc=0`; it also lists the loaded context (`Int63` primitives, `proof_irrelevance`, bedrock2 and riscv-coq axioms) with no check of how that maps to T8's theorems.

## What T8 does not cover

- The output port `0x1001200c` (option A of L5, project owner's decision, 2026-11-12): only the byte check (`T8Validate`) reaches it; option B would not close it either ([t8-l5-port-de-sortie.md](t8-l5-port-de-sortie.en.md)).
- The consumer's real execution beyond start-up (`Hq`, above), and its message path, hence the link between what the kernel puts in the queue and what the consumer reads.
- That messages are not lost for `n > 3`.
- Only `main` of each program is simulated (the `sys_*` stubs are not compiled C); `Ploadsymbol_high` is not simulated; the absence of inline assembly is not replayed by a theorem; the dumper's fidelity (Aizelin patch of `ccomp -sdump`) is checked only by the AST/`.s` cross-check and the 42 compilations.
- Liveness (the program makes progress) and timing: T8 only speaks of step equivalence.

## Lines to carry over at merge

- `tcb.en.md`, T8 row: take both tables; do not write "closed" while `Hq` and the message path are not lifted.
- `README.md`, limits: "the meaning of the user programs' C is tied to riscv-coq for the producer; for the consumer, only start-up and segments are; its rounds are under `Hq`".

**Consumer: `Hq` false from the first resume (2026-11-19).**`T8ConsQ.consumer_first_recv_not_nm` (with `T8KernelQ.kernel_switch_first_user_q`, queue 0 = `[msgw 0]` at the consumer's first user state): from the image's start state (`hw_okM`, `DynBoot`, `UHi`, `StRet`), every execution reaches the consumer's first resume (`PRSC … 0x3068 0x3030`, `ECONC 0x3064 0x3030`) with `~ NM` (the first `sys_recv` returns `msgw 0`, not `0xFFFFFFFF`). **Consequence: `Hq` is false from the first real resume, so `consumer_end_to_end` is empty for every real execution** (true ex falso: its hypotheses contradict each other). It establishes nothing beyond start-up; restricting `Hq` to the resumes actually reached does not save the statement, since the first one is already reached with `~ NM`. The real consumer is therefore tied to CompCert only up to its first `sys_recv` (segments, `PRSC`, `ECONC`); the message path stays out of scope. Compiled (sub-session and locally; six standard axioms, none of the CompCert parameters), replayed in full (head `3c4a99b`).

**Witness for `StRet … s0`.** `forall s0, StRet …` has no witness in T8: `producer_end_to_end_reset` does not show that an `s0` exists. The witness is on the kernel side: `KFinalC.system_runs_hex_C` (relying on `boot_RT`) obtains `StRet … s0` from running `boot_head` from `mach_img2 regs`; no T8 statement recomposes it, and we have not checked that it applies as is. The statement is therefore conditional on that `s0`.

**Consumer: message path, first receive (`n = 0`) (2026-11-20, branch `t8-cons-msg`).** `T8ConsMsgFinalL.consumer_msg_final_log`: under `Hp`, `Hm0`, `hw_okM h`, `DynBoot`, `UHi`, an empty start log (`getLog mb = []`) and `StRet … s0` (no witness in T8, see above), every execution from `s0` reaches the resume at `0x3068` that follows the first `sys_recv`, with `a1 = msgw 0 = kb 0` (not `0xFFFFFFFF`): `PRSC`, `SIMSCm` (CompCert's state, `T8ConsMsgSim`) and `PostCm` at the `sw` (CompCert runs the consumer up to just before the `sw` to `0x1001200c`, where it is stuck: `sw_vint_stuck`), `x12 = kb 0 << 16`; the machine's log at that resume is `outlog 0` (`T8ConsMsgLog`, `T8ConsMsgLogR`: the `ecall` round and the user phase preserve the log); the execution then reaches the `yield` `ecall` trap (`0x3074`) with the log `outlog 1`: the `sw` wrote `msgw 0 << 16` to the port (`T8ConsMsgOut`, PMP: `gate_mmio`), in the log form of `KHwOut.hw_output`. Non-vacuous: the first receive is reached with `a1 = msgw 0` (`T8KernelQ`, `T8ConsQ`). Building blocks: `T8ConsMsgSeg` (7 kernel steps, from the resume to just before the `sw`), `T8ConsMsgSim`/`SimW` (CompCert side), `T8ConsMsgFirst`, `T8ConsMsgFinal`. Axioms (union of the `Print Assumptions`): the same ten as the rest of T8 for the final theorem, and no other; `T8ConsMsgSeg` and `T8ConsMsgOut` use only `functional_extensionality_dep`. **Limits.** (1) `n = 0` only: CompCert is stuck at the `sw` (a `Vint` address), so no round after the first receive with a message can be related to it without changing the image (L5 option B, not retained); `consumer_end_to_end` stays empty; removing the first `n` bytes from the kernel queue is not modelled for `n ≥ 1`. (2) The log is tied to the form `outlog 0` / `outlog 1`, not to a complete system execution (`HInvO` of `KHwOut`) beyond this first write. (3) The start assumes an empty log and `StRet … s0` (witness on the kernel side, not recomposed). Status: compiled locally (head of `t8-cons-msg`), not replayed in full.

**Reading `consumer_msg_final_log`, conjunct by conjunct** (`T8ConsMsgFinalL`, `T8ConsMsgSim`, `T8ConsRound`, `KernelUT`/`KernelPhase`).
- `∃ m mc h2, s0 = G0 m mc h2`: `s0`, the state given by `StRet`, is the machine state at the end of the boot, before any user process.
- `runsTo XS s0 (fun s3 => …)`: every execution of the system (kernel and user, non-deterministic relation `XS`) reaches a state `s3` satisfying what follows.
- `PRSC cs 0x3068 0x3030 s3`: `s3` is a user state of process 1 (the consumer), `pc = 0x3068` (the instruction after the `sys_recv` `ecall`), `x1 = 0x3030`, with the image's invariants (`Dyn`, `PMP`, process memory, `AbsRun`: conforming to the scheduler's abstract automaton).
- `a1 = ZToReg (unsigned (kb 0))`: the received byte is the first byte of `msg` (`msgw 0`), and it differs from `0xFFFFFFFF` (no message).
- `RXD Hp m0 0 R` and `SIMSCm Hp m0 R (kb 0) s3`: CompCert (`Asm` semantics, initial memory `m0`) reaches from its initial state the state `R` (4 steps, `PC = main + 4`, just after its first `sys_recv` call); the machine's reduced state at this resume is related (`srel`, `mrel`, `Rz`) to CompCert's state where `a0 = v = kb 0`.
- `PostCm … (sw_state …)` and `x12 = kb 0 << 16`: five instructions later (`addi`, untaken `beq`, `lui`, `addi`, `slli`), the machine state stays related to CompCert's, just before the `sw` to `0x1001200c`; CompCert has no continuation after it (`sw_vint_stuck`).
- `s3 = mkMPrivMachine … User` and `getLog m2 = outlog 0`: at the resume the machine is in user mode and no byte has been written to the port yet.
- `UT s3 (TrapAt 0x3074 (CYieldRp ∧ a1 = 268509196) (UEnv cfgP1 · · h22) (outlog 1) h22)`: **every** execution of the machine from `s3` takes only safe user-mode steps (`UStep`: no stuck state, no fault) and reaches a state `t` that is a trap arrival (`TrapState`: switch to machine mode, `pc = trap_target`) taken by the `sys_yield` `ecall` at `0x3074`, with `a7 = 0`, `x1 = 0x304c`, `a1 = 0x1001200c`, a memory and executable addresses satisfying `UEnv cfgP1` (the consumer's code and PMP), and a log **equal** to `outlog 1`, that is, a single 4-byte MMIO write of the value `msgw 0 << 16` at `0x1001200c`, added to the empty log.
- **What the last conjunct does not say**: nothing about what the kernel does after the trap (the `yield` handling is not followed); no bound on steps or time; nothing about the consumer's registers and memory at the trap beyond `UEnv` and `CYieldRp`; that the byte actually reaches the output device (the log is the machine model's, tied to `KHwOut.hw_output` only by the shape `outlog k`, not by a full system execution); nothing for later bytes (`n ≥ 1`).
