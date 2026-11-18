# T8 L6: closure

[Français](t8-cloture.md) · **English**

State of branch `t8-compcert-riscv-coq` (nothing in `main`). Last green full replay: head `6999e2a` (pc2, 2026-11-18); the additions of `2a3c64b` (`T8ProdQueue3`, `T8ConsSimEnd`) are compiled locally, their replay is tracked in [t8-plan.en.md](t8-plan.en.md) ("Last replay"). Axiom audit and counts by name: same file.

## Final statements

| Statement | Content | Hypotheses |
|---|---|---|
| `T8Validate` and `T8Producer`/`T8Consumer` (449 theorems) | each program's CompCert AST of `main` reads back in the shipped binary (the `.elf` bytes); any one-bit alteration is refused; printed `.s` text ≡ AST | none beyond the axioms |
| `T8ProdSimEnd.producer_end_to_end` | from the post-reset state (`DynBoot`, `UHi`, `hw_okM`, `StRet` of `boot_head`), the kernel installs the producer and, for every `n`, after `6 + 15 n` CompCert steps the simulation `SIMS` with the riscv-coq execution holds at every `ecall` resume | `Hp`, `Hm0`, `Hinst`, start state |
| `T8ConsSimEnd.consumer_end_to_end` | same for the consumer, **on the no-message path** (`PRSC`, `NM`, `SIMX`) | `Hp`, `Hm0`, `Hinst`, start state, **`Hq` (false)** |
| `T8ProdQueue2.producer_queue2` | for `n <= 3`, after `n` rounds of the `producer_end_to_end` execution, the log of bytes entered into kernel queue 0 is `sentb n` (byte `i` of `msg`, `n+1` sends) and `SIMS` holds | those of `producer_end_to_end` |
| `T8ProdQueue3.producer_queue_sub` | for every `n`, queue 0 is a subsequence of the sends | same |

## Named hypotheses: true or false in the real execution

| Name | Content | In the real execution |
|---|---|---|
| `Hp : Archi.ptr64 = false` | abstract CompCert parameter set to the 32-bit target | true (RV32) |
| `Hm0 : Genv.init_mem prog = Some m0` | the AST's memory initialization succeeds | true by computation on the AST; not replayed as a T8 theorem: to check at review |
| `Hinst : external_functions_sem = T8Sem.sys_sem` | chosen semantics of external calls (`sys_send`, `sys_recv`, `sys_yield`) = the `ecall` contract; `sys_sem_properties` is proved, hence compatible with CompCert's `external_functions_properties` | a modelling choice, not a fact of the execution: the theorem holds for this semantics |
| start state (`hw_okM`, `DynBoot`, `UHi`, `StRet`) | machine state after reset and `boot_head` | established for the real image by A2's proofs (`boot_RT`, `system_from_reset`); not recomposed in T8 |
| **`Hq`** | every `sys_recv` of the consumer returns `0xFFFFFFFF` | **false** as soon as a message is queued; the consumer is covered only on the no-message path |
| message path | the consumer writes the received byte by `sw` from an integer address to `0x1001200c`: no CompCert semantics (`T8Cons.sw_vint_stuck`, `consumer_msg_prefix`) | **not covered**; a gap, not a hypothesis |
| queue not full, `n > 3` | queue capacity is 4; on a full queue the kernel drops the send with no return code and the producer does not test it | `producer_queue2` is proved only for `n <= 3`; for `n > 3` only the subsequence is proved (loss is possible, neither established nor excluded) |

`RoundJoint` and `StartLog` (hypotheses of `T8ProdQueue.producer_queue`) are proved (`T8ProdQueueS`, `T8ProdQueue2`); the old statement stays in place.

## Axioms

`Print Assumptions` listings of the `6999e2a` replay: `Archi.ptr64`, `Asm.high_half`, `Asm.low_half`, `Events.external_functions_sem`, `Events.inline_assembly_sem` (CompCert parameters), `functional_extensionality_dep`, `classic`, `propositional_extensionality`, `sig_not_dec`, `sig_forall_dec` (classical; the last two come from Flocq); no other. The detail (where each enters, effect on the theorem) is in the "Rocq axioms" section of [tcb.en.md](tcb.en.md). `rocqchk` (head `016b1b0`): `rc=0`; it also lists the loaded context (`Int63` primitives, `proof_irrelevance`, bedrock2 and riscv-coq axioms) with no check of how that maps to T8's theorems.

## What T8 does not cover

- The output port `0x1001200c` (option A of L5, project owner's decision, 2026-11-12): only the byte check (`T8Validate`) reaches it; option B would not close it either ([t8-l5-port-de-sortie.md](t8-l5-port-de-sortie.en.md)).
- The consumer's message path, hence the link between what the kernel puts in the queue and what the consumer reads.
- That messages are not lost for `n > 3`.
- Only `main` of each program is simulated (the `sys_*` stubs are not compiled C); `Ploadsymbol_high` is not simulated; the absence of inline assembly is not replayed by a theorem; the dumper's fidelity (Aizelin patch of `ccomp -sdump`) is checked only by the AST/`.s` cross-check and the 42 compilations.
- Liveness (the program makes progress) and timing: T8 only speaks of step equivalence.

## Lines to carry over at merge

- `tcb.en.md`, T8 row: take both tables; do not write "closed" while `Hq` and the message path are not lifted.
- `README.md`, limits: "the meaning of the user programs' C is tied to riscv-coq for the producer; the consumer only on the no-message path".
