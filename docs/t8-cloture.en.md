# T8 L6: closure, named hypotheses at merge

[Français](t8-cloture.md) · **English**

Draft (branch `t8-compcert-riscv-coq`, nothing in `main`). What remains a named hypothesis when T8 is merged; to be read against the axiom audit in [t8-plan.en.md](t8-plan.en.md).

## Named hypotheses

| Name | Content | Where |
|---|---|---|
| `Hq` | every consumer `sys_recv` returns `0xFFFFFFFF`: **false** in the real execution as soon as a message is queued; the consumer is only covered on the no-message path, which does not write to the output port | `T8ConsSimEnd.consumer_end_to_end`, `T8ConsRound.consumer_rounds_nm` |
| Message path | after a send, the consumer takes the "message received" path: `sw` of an integer address to `0x1001200c`, with no CompCert semantics (`consumer_msg_prefix`, `T8Cons.sw_vint_stuck`) | `T8Cons`, `T8SemC` |
| Output port | `0x1001200c` outside T8's scope (L5 option A, project owner's decision, 2026-11-12); only the byte check (`T8Validate`) covers it; option B would not close it either (`Nonempty` permission block, `exec_store` stuck; the volatile event exists only before `Asmexpand`) | [t8-l5-port-de-sortie.en.md](t8-l5-port-de-sortie.en.md) |
| CompCert parameters | `T8SemC` conditional on `external_functions_sem = sys_sem` and `Archi.ptr64 = false`; `Asm.high_half`, `low_half`, `inline_assembly_sem` | `T8SemC`, `T8SemCW` |
| Kernel/simulation composition | done for the producer and for the no-message consumer (gluing `ecall_contract_conf` to the CompCert confinement at each `ecall`, identifying `s_e` with the simulation state); the message path remains | `T8ProdSimEnd.producer_end_to_end`, `T8ConsSimEnd.consumer_end_to_end` |
| `RoundJoint`, `StartLog` | kernel queue ↔ producer messages: one round seen together (`round_full_conA` + `round_sim`, `a1 = wk (nxt k)`, queue not full); log `[wk 0]` after the first `ecall` (hypotheses of `producer_queue`, proved in `T8ProdQueueS` and `T8ProdQueue2`; the "queue not full" clause remains: `producer_queue2` is proved only for `n <= 3`) | `T8ProdQueue`, `T8ProdQueue3` |

## Lines to carry over at merge

- `tcb.md`, T8 row: take the table above; do not write "closed" while the kernel/simulation composition and `Hq` are open.
- `README.md`, limits section: "the meaning of the user programs' C is linked to riscv-coq for the producer; the consumer only on the no-message path".

- Message loss: on a full queue the kernel drops the send with no return code and the producer does not test the result; loss is possible for `n > 3` (neither excluded nor established), `producer_queue_sub` only proves the queue stays a subsequence of the sends.
