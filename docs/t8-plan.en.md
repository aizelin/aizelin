# T8 — completion plan (2026-11-11)

[Français](t8-plan.md) · **English**

State: [t8-compcert-riscv-coq-cadrage.en.md](t8-compcert-riscv-coq-cadrage.en.md) (translation validation, simulation of every instruction form of the two programs, `sim_run` composition, external calls against `ecall` relative to `ecall_contract`). Branch `t8-compcert-riscv-coq`, replay: `scripts/t8-validate.sh`.

## Work packages

| WP | Content | Depends on | Branch | Done when | Estimate |
|---|---|---|---|---|---|
| L1 | external step in `run_ok` (done: `T8Run2.v`, `sim_runx`); instantiate on a concrete execution of the producer — **done up to the return of the first `sys_send`** (`T8Prod.v`, `producer_run_sim`, branch `t8-concrete-run`: genv, `Genv.init_mem` memory, binary image, `sp = 0x6000`, operands proved on the actual values); first loop turn up to the return of `sys_yield` done (`producer_run_sim2`); remaining: the next turns, the consumer (`sys_recv`), the `sys_*` routine bytes against `stubv` (3–5 weeks at most for both whole programs) | — | `t8-compcert-riscv-coq` | `producer_run_sim` up to the return of the first call: done; whole programs: open | 1–2 weeks left |
| L2 | `ecall_contract` from the kernel theorems (`KernelUSys`, `ctxs_trap`, C4 isolation) — **done up to two hypotheses** (`Hsp`: `sp` on resumption; `Hmem`: user memory preserved); remaining: prove `Hsp` (1–2 weeks) and `Hmem` (2–3 weeks), chain the phases in `runsTo` (1–2 weeks) | L3 | `t8-compcert-riscv-coq` | `ecall_contract_from_kernel` without `Hsp` or `Hmem` | 4–7 weeks |
| L3 | the reduced interpretation (`ia`, `step`) is a restriction of MinimalMMIO / PrivPlatform's (`run1`) for registers, `pc`, memory and `translate` — **done** (`T8Real.v`, no axiom); remaining: instruction fetch in `run1`, the converse for the ten forms and the metric variants (6–8 days) | — | `t8-compcert-riscv-coq` | `step` ⇔ `run1` form by form | 1–2 weeks |
| L4 | CompCert's AST instead of the `.s` text: `-sdump` (`AsmToJSON.ml` is empty) made real by a patch applied by `scripts/setup-compcert.sh`; the generator reads the AST — **done** (no difference with the printer on the two programs); the dumper remains unverified | CompCert built | `t8-compcert-riscv-coq` | — | done |
| L5 | output port `0x1001200c` (meaningless in CompCert): exclude from the scope or declare as a volatile symbol | agreement | — | written decision; the "volatile symbol" option changes the consumer binary (`KernelUCons`, `KImageWords`, `kernel-build`) | 1 day to decide |
| L6 | closing: merge branches, `tcb.md` and README, replay in a fresh clone | L1–L4 | `t8-compcert-riscv-coq` | `Print Assumptions` listed, `check-docs.py` green, tag | 2–3 days |

## Organisation

- "Kernel" session: L3 then L2 (same kernel build, only one at a time on WSL memory).
- "AST" session: L4 (CompCert build only).
- Main session: L1, L5 (decision), L6.
- Each session works in its own WSL clone (`~/risc-v-t8-<wp>`), on its branch cut from `t8-compcert-riscv-coq`, does not touch other sessions' clones (`~/risc-v-fresh*` read-only), pushes its branch only. Shared files (`T8Sim.v`, `T8Ext.v`, `scripts/t8-validate.sh`) change only by additions, noted in the commit message; the main session merges.
- `scripts/t8-validate.sh` stays green at each commit; each WP updates `tcb-journal.md` (and its English version) for what it establishes and leaves.
- Hand-over notes: one file per WP in the shared notes folder.
