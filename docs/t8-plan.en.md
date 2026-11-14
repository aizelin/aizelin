# T8 — completion plan (2026-11-11)

[Français](t8-plan.md) · **English**

State: [t8-compcert-riscv-coq-cadrage.en.md](t8-compcert-riscv-coq-cadrage.en.md) (translation validation, simulation of every instruction form of the two programs, `sim_run` composition, external calls against `ecall` relative to `ecall_contract`). Branch `t8-compcert-riscv-coq`, replay: `scripts/t8-validate.sh`.

## Work packages

| WP | Content | Depends on | Branch | Done when | Estimate |
|---|---|---|---|---|---|
| L1 | external step in `run_ok` (done: `T8Run2.v`, `sim_runx`); instantiate on a concrete execution of the producer — **done up to the return of the first `sys_send`** (`T8Prod.v`, `producer_run_sim`, branch `t8-concrete-run`: genv, `Genv.init_mem` memory, binary image, `sp = 0x6000`, operands proved on the actual values); producer: all loop turns (`producer_run_loop`), `sys_*` routine bytes decoded against `void_code`/`recv_code`; consumer: no-message path up to the return of `sys_yield` (`T8Cons.v`, `consumer_run_sim`); consumer: all turns of the no-message path (`consumer_run_loop`, which assumes an empty queue at every receive); forms without simulation: `mul*`/`div*`/`rem*`, `lb`/`lh`/`lhu`/`lw`, `sb`/`sh`, `Ploadsymbol_high`, `Pbtbl`; remaining: the message branch (write to the port, decision L5) | — | `t8-compcert-riscv-coq` | `producer_run_sim` up to the return of the first call: done; whole programs: open | 1–2 weeks left |
| L2 | `ecall_contract` from the kernel theorems (`KernelUSys`, `ctxs_trap`, C4 isolation) — **done for the image, two processes** (`T8KernelSp.v`: `ecall_contract_img`, without `Hsp` or `Hmem`, kernel proofs untouched); `Hdom` lifted; remaining: `Hread` (bytes CompCert reads in `p`'s stack and in code/rodata, a hypothesis on the program), (`Dyn` and `Hdiff` are discharged for the image's first user state, `ecall_exec_boot`; not linked to the starting state of the concrete runs of `T8Prod`/`T8Cons`), the link of `w` to the other process's message, more than two processes | L3 | `t8-compcert-riscv-coq` | `ecall_contract_from_kernel` without `Hsp` or `Hmem` — **done** | done; 1–2 weeks remain |
| L3 | the reduced interpretation (`ia`, `step`) is a restriction of MinimalMMIO / PrivPlatform's (`run1`) for registers, `pc`, memory and `translate` — **done** (`T8Real.v`, no axiom); converse `step` ⇒ `stepG` done for the ten forms; remaining: redoing the per-form lemmas (`stepG_*`, `leak_*`) for the metric monad by computation (1 day); that the leakage program only reads registers is proved for the ten forms; `run1_restriction` (full cycle) is done | — | `t8-compcert-riscv-coq` | `step` ⇔ `run1` form by form | 1–2 weeks |
| L4 | CompCert's AST instead of the `.s` text: `-sdump` (`AsmToJSON.ml` is empty) made real by a patch applied by `scripts/setup-compcert.sh`; the generator reads the AST — **done** (no difference with the printer on the two programs); the dumper remains unverified | CompCert built | `t8-compcert-riscv-coq` | — | done |
| L5 | output port `0x1001200c` (meaningless in CompCert) — **decided 2026-11-12 (project owner): option A, the port stays outside T8's scope**, gap recorded in `tcb.md`. Analysis of the two options kept in [t8-l5-port-de-sortie.en.md](t8-l5-port-de-sortie.en.md) (B = volatile symbol: changes the consumer binary, not pursued); idea noted for later, not started: read the Asm before `Asmexpand` (`Pbuiltin EF_vstore`) to cover the volatile write ; `sw_vint_stuck` (`T8Cons.v`) proves the write through an integer address is stuck in `Asm.exec_instr` | — | — | written decision | done |
| L6 | closing: merge branches, `tcb.md` and README, replay in a fresh clone | L1–L4 | `t8-compcert-riscv-coq` | `Print Assumptions` listed, `check-docs.py` green, tag | done on d7e24fc (see below); the final head is to be replayed after the last lots |

## Organisation

- "Kernel" session: L3 then L2 (same kernel build, only one at a time on WSL memory).
- "AST" session: L4 (CompCert build only).
- Main session: L1, L5 (decision), L6.
- Each session works in its own WSL clone (`~/risc-v-t8-<wp>`), on its branch cut from `t8-compcert-riscv-coq`, does not touch other sessions' clones (`~/risc-v-fresh*` read-only), pushes its branch only. Shared files (`T8Sim.v`, `T8Ext.v`, `scripts/t8-validate.sh`) change only by additions, noted in the commit message; the main session merges.
- `scripts/t8-validate.sh` stays green at each commit; each WP updates `tcb-journal.md` (and its English version) for what it establishes and leaves.
- Hand-over notes: one file per WP in the shared notes folder.

## Replay from a fresh clone (branch `t8-concrete-run`, 0f9ccd8, 2026-11-12)

Checked: `git clone -b t8-concrete-run`, then `CCDIR=~/compcert-ast OUT=~/t8-run-fresh-out KB=~/final-main3-kb bash scripts/t8-validate.sh ~/final-main3/deps/bedrock2` → exit code 0, no unexpected axiom (T8Prod, T8Cons, T8Sem included). Exact prerequisites:

- opam switch `riscv-verified` (`env/versions.env`, Rocq 9.2);
- CompCert 3.17 built with the AST patch (`scripts/setup-compcert.sh`, `patches/compcert/0001-riscv-asmtojson.patch`), directory given by `CCDIR` (here `~/compcert-ast`, holding compiled `lib`, `common`, `riscV`, `backend`, `flocq`);
- bedrock2 built by `scripts/j0-build.sh` (`deps/coqutil`, `deps/riscv-coq`, `processor`, `compiler`, `LiveVerif`, `deps/kami`), directory passed as argument (here `~/final-main3/deps/bedrock2`);
- for T8Kernel: the kernel `.vo` files built by `scripts/kernel-build.sh` in the SAME universe as that bedrock2 (`KB`, here `~/final-main3-kb`, must contain `KChain9.vo`); without `KB`, T8Kernel is not compiled and the script says so;
- `riscv64-unknown-elf` binutils, `python3`, WSL with at least 8 GB free (T8Prod and T8Cons compile quickly, the kernel build does not).

## L1, second half: concrete execution of the two programs — status (branch `t8-concrete-run`, 2026-11-12)

**Proved** (`T8Prod.v`, `T8Cons.v`, `T8Sem.v`, `T8Cons.sw_vint_stuck`):
- producer: from the entry of `main`, for any number `k` of loop turns, `producer_run_loop` concludes a `runx_ok` execution of `Asm.exec_instr` (final state `S'`, memory `mD`) and the riscv-coq simulation under `srel`/`mrel`; `producer_run_sim` and `producer_run_sim2` are its first two stages (12 and 20 steps);
- consumer: `consumer_run_loop`, same statement for the "no message" path (`sys_recv` returns `0xFFFFFFFF`, the branch is taken), for any `k`; `consumer_run_sim` is its first turn (11 steps);
- bytes of the `sys_*` routines decoded against `void_code` / `recv_code`; `sys_sem` satisfies `extcall_properties`; under `external_functions_sem = sys_sem`, `producer_run_loop_sys` and `consumer_run_loop_sys` have no `external_call` hypothesis left;
- the `sw` of the "message received" path (integer address to port `0x1001200c`) is stuck in `Asm.exec_instr`: `sw_vint_stuck`.

**Loops on the confined contract** (`T8ProdInv.v`, `T8ConsInv.v`, `T8SemC.v`, added 2026-11-13):
- `T8ProdInv.InvP` / `T8ConsInv.InvC`: `Vinv` of the memory and, according to the program counter, the number of the next block (5 then 6 for the producer, 4 then 5 for the consumer; `ra` in `main` at a non-zero index); for the consumer, `X11` is an integer at indices 9 to 11;
- `Hinv_prod` (22 instructions of `code_main`) and `Hinv_cons` (15 instructions): the invariant is preserved by every `Next` step of `exec_instr`; `inv_ret`: it is preserved by the two external steps. The consumer's `sw` at index 11 has no `Next` step (integer address): that case is vacuous;
- `producer_run_loop_sys_c` and `consumer_run_loop_sys_c`: the same executions as `*_loop_sys`, now related to riscv-coq by `T8ExtConf.sim_runx_c`; the segments (`stepsSegsC`) carry the CompCert memory at their point, and each memory is `Confined` for the process region (`OwnSt cfgP0`/`cfgP1` ∪ `CodeReg`), by `confined_prod`/`confined_cons`.

**Remaining hypotheses** (stated, not proved in these files):
- the start state is "`main` called by a caller" (`sp` and `ra` chosen in caller blocks), not `Asm.initial_state`; `Archi.ptr64 = false`;
- `external_functions_sem = sys_sem` (CompCert `Parameter`, instantiated at extraction);
- the behaviour of riscv-coq's `ecall` (`wf`) is given per segment and related to `ecall_contract` by lot L2 (`t8-kernel-link`), not here;
- the trace of `sys_send` is empty and CompCert events are not related to kernel messages.

**Out of scope, owner's decision (option A of L5)**: the consumer's "message received" branch (write to the port) has no CompCert execution; option B (volatile port, modified consumer binary) is not done.

**Replay prerequisite**: `scripts/t8-validate.sh` requires a CompCert built with the extended dumper patch (`patches/compcert/`, constructors `Psw_a`, `Plw`…); a CompCert built with the old patch yields a different AST and makes `T8Prod.v` fail.

## Fresh-clone replay of the merged head (d7e24fc, 2026-11-12)

`B=~/final-main3/deps/bedrock2 KB=~/final-main3-kb CCDIR=~/compcert-dump scripts/t8-rejeu-neuf.sh t8-compcert-riscv-coq`: exit 0, 23 min, 423 theorems, 6 counter-tests refused, dumper coverage and test programs included; logs in `rejeu.log`, `axiomes.txt`, `resume.md` of the work directory. Distinct axioms reported: `Archi.ptr64`, `Asm.high_half`/`low_half`, `Events.external_functions_sem`, `inline_assembly_sem` (CompCert Parameters), `classic`, `sig_not_dec`, `sig_forall_dec`, `functional_extensionality_dep`, `propositional_extensionality`; no `Admitted`.

Added prerequisite: `CCDIR` must be built with `patches/compcert/0001-riscv-asmtojson.patch` of the replayed revision. A CompCert built with an older patch (a single `Psw_a` in `AsmToJSON.ml`) prints `Psw` instead of `Psw_a`, and `T8Prod.v` fails.

## Continuation of L1: word (`lw`) and sub-word loads — plan (2026-11-12)

Functions compiled by `ccomp -O1` reload `ra` with `lw`: until `lw` is simulated, no real program other than the two user programs enters the validation (`scripts/t8-forms-census.sh`). Steps, in order:
1. `mrel`: add the clause for 32-bit words that are pointers (`Mem.load Mint32 m b o = Some (Vptr bv ov)` ⇒ the flat word at `addr b o` equals `addr bv ov`); re-prove it in `sim_sw`, `sim_sw_ptr`, `sim_sw_undef`, `sim_allocframe`, `sim_add_ptr` and in the proofs of `T8Prod.v` / `T8Cons.v` that build `mrel0` and `mrel` after each store;
2. `T8Sim.ia`: `LoadWord` case (four flat bytes, little-endian); `T8Real.v`: `Grd`, `prim_loadword` (modelled on `prim_storeword`), size-4 PMP guard, `stepG_lw`, `leak_lw`;
3. `T8Mem.sim_lw` (`Vint` result through `mrel`'s bytes, `Vptr` result through the new clause), `memops_ok`, `sim_instr_all`; `lh`, `lhu`, `lb` then `sb`, `sh` on the same scheme;
4. M extension (`mul`, `mulh*`, `div*`, `rem*`);
5. put one of the `tests/t8/` programs into the validation, with its counter-tests (flip of each code bit).
None of this is done; `expand`, `isize` and the generator for these forms come from branch `t8-dumper`.

## Fresh-clone replay of the merged head (10b17d8, 2026-11-13)

Same command as above, on `t8-compcert-riscv-coq` after merging `t8-kernel-link` (`T8Rz`, `T8RzStep`, `T8Conf`), `t8-concrete-run` and `t8-dumper`: exit 0, 34 min of compute, 423 translation-validation theorems, same distinct axioms. Not covered: the later commits of the work branches (`consumer_msg_prefix`, memory and M forms, confined contract plugged into `stepsE`).

## Fresh-clone replay of head ecaaa06 (2026-11-13)

`scripts/t8-rejeu-neuf.sh` via `~/bl.sh 8`, `CCDIR=~/compcert-dump`: exit 0, 445 theorems, 518 axiom reports; distinct axioms unchanged. `T8ExtConf`, `T8Conf` and `T8ConfRun` are compiled and reported. Remaining: `Rz` along the segments (`T8RzRun`), the proof of `EcallLink`, the end-to-end theorem, memory and M forms.

## Remaining before the review for `main` (2026-11-13)

Established and replayed in a fresh clone (344ad62): translation validation (dumped AST = bytes), per-instruction simulation of the forms of both programs, `sim_run`/`sim_runx` composition, restriction of the real interpretation (L3), the kernel's contract (L2, confined: `ecall_contract_conf_img`), the per-memory contract `ecall_contract_at` and `sim_runx_c` (`T8ExtConf.v`), `Confined` under `Vinv` (`T8Conf`, `T8ConfRun`), concrete executions (L1), decision L5 = A.

To do (proofs):
1. Done (2026-11-13, `t8-concrete-run`): L1 loops on `sim_runx_c` — `T8ProdInv.v`, `T8ConsInv.v` (invariants `InvP`/`InvC`, preservation along `runx_ok`), `T8SemC.v` (`producer_run_loop_sys_c`, `consumer_run_loop_sys_c`, `Confined` memories).
2. `Rz` along the segments (`T8RzRun.v`, `Rz_stepsEc`) — `t8-kernel-link`.
3. Proof of `EcallLink` (`T8End.v`): the reduced state reached by `sim_runx_c` at the point of an `ecall` is related to the trap machine — `t8-kernel-link`.
4. End-to-end theorem composing L1 (`sim_runx_c`), L3 (`run_restriction`) and L2 (`ecall_end_to_end_conf`), explicit hypotheses and axiom report — `t8-kernel-link`.
5. Forms without simulation: `mul*`/`div*`/`rem*`, `lb`/`lh`/`lhu`/`lw`, `sb`/`sh`, `Ploadsymbol_high`; `Pbtbl` not validated — `t8-concrete-run` (`T8Link`, `T8Step`, `T8Mem`) and `t8-ast-dump` (`T8Forms.v`).

Out of scope or hypotheses that remain (to be stated in `tcb.md`): output port `0x1001200c` (option A; `consumer_msg_prefix` stops at the `sw`); correspondence between CompCert events and kernel messages, not started; the `AsmToJSON` dumper, extracted `Asmexpand`, printer, `as`/`ld` not verified; `external_functions_sem = sys_sem` (Parameter), `Archi.ptr64 = false`, start state `sp = 0x6000`, `ra = 0x200c` different from `Asm.initial_state`; two processes.

To do (closing): fresh-clone replay of the final head (`~/bl.sh 8 scripts/t8-rejeu-neuf.sh`, `CCDIR` built with the current patch); `tcb.md` and README aligned with the statements; merge `main` into the branch before the final merge (the branches are not rebased on it); tag.

Additions to the list (independent review, 2026-11-13):
6. Link between the kernel image and the binaries of `T8Prod`/`T8Cons`: `Dyn`/`Hdiff` are discharged at the image's first user state, with no link to the compiled binaries (`T8End`, point (a)) — `t8-kernel-link`.
7. Chaining several `ecall`s: follow `Hdiff` and the queues `qs` from one round to the next (`T8End`, point 7); the end-to-end theorem (4) cannot be stated for loops without it — `t8-kernel-link`.
8. Scheduling hypothesis "empty queue at every receive" (`consumer_run_loop`, `T8End` point 5), to be listed among the hypotheses that remain.

## Status on 2026-11-13 (evening)

Done: `T8RzSeg.v` (`StepRz` for every form of `expand`), `T8RzRun2.v` (`sim_runx_cz`: `Rz` at every `ecall` of the segments). `EcallLink` is not proved; what it still needs, counted by `t8-kernel-link`: (a) `Rm DomU s0 m0` between the starting reduced state of `T8Prod`/`T8Cons` and the image's first user state (image bytes against `T8Producer.img`, `sp = 0x6000`); (b) `run1_restriction` instruction by instruction along the segment; (c) determinism of the real machine without MMIO to identify `m` of `ecall_exec_img`; (d) `Dyn` tied to the concrete starting state. The end-to-end theorem depends on them; several days of work.

Lot (a) of `EcallLink`, progress: `T8LinkStart.v` (bytes of both binaries = the kernel image's RAM, no axiom), `T8LinkCrt0.v` (the crt0 `auipc ; addi ; jal` leads from `pc` = base to the `pc`, `ra`, `sp` of `T8Prod.s0` / `T8Cons.s0`), `T8LinkStart2.v` (`prod_start`, `cons_start`: after the crt0, `srel` and `mrel` of the execution of `main` hold for any reduced state with `pc` = base and the binary's bytes). Remaining of lot (a): `Rm DomU s m0` for the real machine's first user state (registers of `m0`, binary bytes in its memory), which depends on `Dyn` (lot d); the first user state is not `mach_img` (boot state at `pc` = 0).

## Replay of head 345b300 (2026-11-13, evening)

`scripts/t8-validate.sh` via `~/bl.sh 3`, `CCDIR=~/compcert-dump`, `KB=~/final-main3-kb`: exit 0; 449 theorems of the validation chain, 155 axiom reports for T8Real/T8Kernel and the links (`T8RzSeg`, `T8RzRun2`, `T8LinkStart` to `T8LinkStart3`); the distinct axioms are unchanged. Added to the script since, not replayed yet: `T8LinkStart4` (`prod_link_dyn`, `cons_link_dyn`) and `T8LinkStart5` (`first_user_prod_link`: the image's first user state after `boot.s` gives the producer's starting relations). Lot (a) and lot (d) for the first state: done. Remaining: (b) the code invariant and `run1_restriction` along the segment, (c) determinism, the consumer's start after a context switch, chaining of the rounds.

## Lot (b) of `EcallLink`: breakdown (2026-11-13, night)

MinimalMMIO's `interpret_action` is a function (post applied once, `fail` for failure): determinism (c) reduces to reading `mcomp_sat` on that function, with no new lemma on the six primitives. The work of (b) is: (b1) `interp_X`: for each of the six primitives, `getXAddrs` is preserved, except for `StoreWord` where it becomes `invalidateWrittenXAddrs 4 x`; (b2) `run_restriction_X`: the same induction as `run_restriction` with preservation of `CodeX` (every code address stays executable); (b3) the store guard stronger than `Dom`: the written address is not in `CodeReg` (`DomU` contains `CodeReg`); it comes from `Confined` and `valid_pointer` on the CompCert side, the hard point; (b4) `run1_restriction_code`, then the segment by recursion, from `reduce m` (T8LinkStart3/4/5) to the `ecall`. `invalidate_keep` (`T8LinkSeg.v`) covers the store arithmetic of (b1).

## Replay of head ab5e594 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`, `CCDIR=~/compcert-dump`, `KB=~/final-main3-kb`: translation validation OK; 449 theorems of the chain, 166 axiom reports (T8Real, T8Kernel and the links: `T8LinkStart` to `T8LinkStart5`, `T8ProdInv`, `T8ConsInv`, `T8SemC`); no new axiom. Not covered: `T8LinkDet`, `T8LinkDetM`, `T8ConfW`.

## Replay of head 84ac6ef (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`: translation validation OK; 449 theorems of the chain, 171 axiom reports (`T8LinkSeg` included); no new axiom. Since then `T8LinkSegG`, `T8StoreOther`, `T8ConfW`, `T8ProdInvW`, `T8ConsInvW`, `T8LinkDet`/`M`/`R` and `T8LinkW` were added to the script (sub-session validations exit 0 on their states, replay of the merged head queued). Lot (b): `CodeX CB`, `run1_restriction_code`, `stepGS`/`leakS` (31 forms), `store_wr` and `ownst_not_code` (CompCert's writes are in the stack, outside the code) are proved; remaining: the segment by recursion, then the bridge to the privileged machine (`T8LinkPriv`).

## Replay of head f84adc8 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`: translation validation OK; 449 theorems of the chain, 216 axiom reports for T8Real/T8Kernel and the links (including `T8LinkSeg`, `T8LinkSegG`, `T8StoreOther`, `T8ConfW`, `T8ProdInvW`, `T8ConsInvW`, `T8LinkDet`/`M`/`R`, `T8LinkW`); no new axiom. Not covered: `T8SemCW`, `T8LinkPriv`.

## Replay of head 9bfc9e1 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`: translation validation OK; 449 theorems of the chain, 226 axiom reports (T8Real, T8Kernel and the links, including `T8SemCW` and `T8LinkPriv` to `T8LinkPriv5`); no new axiom. Since then `T8LinkPrivG`/`G2` (`stepGP`/`leakP`, 31 forms), `T8LinkPriv6` (`xs_runN_unique`), `T8PmpStack` (`pmp_gate_stack`), `T8LinkSegProd` (`segment_crt0`) were added to the script; replay of the head queued. Remaining for `EcallLink`: code preservation on the privileged machine (`Hcons`, t8-kernel-link), the store-free version of `det_run1_priv` (`Hcode` of the crt0), then assembling the segment of `main` and chaining the rounds.

## Replay of head 8431f26 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`: translation validation OK; 449 theorems of the chain, 295 axiom reports (T8Real, T8Kernel and the links, including `T8LinkPrivG`/`G2`, `T8LinkPriv6`, `T8PmpStack`, `T8LinkSegProd`); no new axiom. Since then `T8LinkPriv7`/`8` (store-free steps: `same_base`), `T8LinkSegProd2` (`segment_crt0_free`); replay of the head queued. `segment_crt0_free`: the crt0 on the privileged machine with no invariant, hypotheses = facts about the initial machine (decoded words, `load_Z`, `isXAddr4`, fetch gate); still to derive from `UEnv` (`prod_crt0_priv`).

## Replay of head 29ef2d8 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`: translation validation OK; 449 theorems of the chain, 303 axiom reports (including `T8LinkPriv7`/`8`, `T8LinkSegProd2`: `segment_crt0_free`); no new axiom. Since then `T8LinkSegProd3`/`4` (`prod_crt0_priv`), `T8LinkSegCons` (`cons_crt0_priv`), `T8LinkSegMain`/`2`/`3` (entry path of `main`: `main_path_prod`, `code_inv`, PMP gates of the `Lbu`, `uenv_prod_fetch`); replay of the head queued. Remaining: `store_cons` (the three prologue `sw` preserve `code_inv`), generic `Hcons` for the loops (t8-kernel-link), then assembling `EcallLink`.

## What separates the current state from a proved `EcallLink` (2026-11-14)

Done: start (`T8LinkStart1`–`5`, `first_user_prod_link`), crt0 on the privileged machine with no invariant (`prod_crt0_priv`, `cons_crt0_priv`), deterministic steps (`T8LinkDet*`, `T8LinkPriv*`, `xs_runN_unique`), `stepGP`/`leakP` forms, PMP gates of code and stack, `WConfined`/`NoWP`, `store_wr`, `Rz` along segments (`sim_runx_cz`), entry of `main` (`main_path_prod`, `uenv_prod_fetch`).

Remaining, in order:
1. `store_cons`: the three prologue `sw` preserve `code_inv` (t8-concrete-run, in progress); generic `interpret_priv_X` (`Hcons`) for the loops (t8-kernel-link).
2. `segment_main_prod`: `xs_runN_unique` instantiated on the 13 steps of `main` up to the first `ecall`, with the `CodeAtP` / gate hypotheses derived from `UEnv`.
3. Identifying the reduced state: the one of the CompCert simulation (`sim_runx_cz`, by `T8Sim.step`) is that of the privileged segment (`T8Sim.step` is a function: a uniqueness lemma to write).
4. Link `runsTo XS` ↔ deterministic execution: the trap machine quantified by `ecall_exec_img` is the one reached after the segment (the `ecall` step itself is the trap); lemma to write.
5. `EcallLink s m`: `Rm DomU s m` (point 3 and `Rpm`) and `Rz s` (`sim_runx_cz`), for the trap machine `m`; then `EcallLink s' m2` after the resume (`Dyn` of the next round).
6. The consumer's start after a context switch and the chaining of rounds (`NextRound`, `Hdiff`, queues `qs`).
7. End-to-end theorem: compose `sim_runx_cz`, `ecall_end_to_end_at`, `EcallLink`; axiom report; `tcb.md` updated (the named hypothesis `EcallLink` disappears for the first `ecall`, remains for the following ones until 6 is done).

## Replay of head cc21aee (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`: translation validation OK; 449 theorems of the chain, 318 axiom reports (including `T8LinkSegProd3`/`4`, `T8LinkSegCons`, `T8LinkSegMain`/`2`/`3`); no new axiom. Since then `T8StepUniq`, `T8RunsToDet` (`runsTo_det_exact`/`_next`), `T8LinkPriv9` (`det_run1_priv_sw`), `T8LinkPriv10` (`xs_runN_unique_s`, `detsteps_runN`), `T8LinkSegMain4`/`5` (`code_inv_sw`): not all in the script yet; replay of the head to run once they are wired in. Identifying the trap machine: `phaseS` gives the state `t` after trap entry and `TrapState h0 u t`; `T8TrapUniq` (in progress) derives `m ≈ u`. Watch point: `T8Sim.adv` sets `npc = pc` while the real machine has `nextPc = pc + 4` at the start of a cycle; `EcallLink` probably has to be stated on `start s`.

## Replay of head 80fb1af (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`: translation validation OK; 449 theorems of the chain, 329 axiom reports (including `T8StepUniq`, `T8RunsToDet`, `T8TrapUniq`, `T8EcallLinkAsm`, `EcallLink` on `start s`); no new axiom. Since then `T8TrapEntry`, `T8EcallStep`, `T8LinkPriv9`–`11`, `T8LinkSegMain4`–`7`; replay of the head queued.

## `ecall_link_prod` (T8EcallLinkFinal.v) and what follows (2026-11-14)

`ecall_link_prod` proves, for the producer's first `ecall`: if the user segment is a deterministic execution of `n` steps of the privileged machine (`DetSteps XS n mp u`, all states before `u` in User mode, `Rpm DomU (of_hw h0) User (start s) u`), if the instruction at `u`'s `pc` is an executable `ecall` (`ufetchable`, aligned `pc`), if `UT mp Q` with `Q` true only in Machine mode and giving a trap machine `m` (`TrapState`, alignment, `nextPc = pc + 4`) — hypotheses read off the conclusion of `phaseS` —, and if `Rz s`, then there are `t`, `m` with `Q t`, `TrapState h0 m t` and `EcallLink s m` (`Rm DomU (start s) m ∧ Rz s`). The three hypotheses on `Q` are read in `phaseS`; the segment hypothesis comes from `segment_main_prod` (in progress: the three `sw`, then the assembly); `Rz s` comes from `sim_runx_cz`.

Lemmas remaining after the first `ecall`:
- A1 `ecall_resume_prod`: from the resume machine `m2` of `ecall_exec_img`, build `s'` with `EcallLink s' m2` (by `reduce_Rm` on `m2`, `npc` adjusted, `Rz`) and derive the `ecall` contract premise of `stepsEc` (`ecall_contract_at`) for that `s'`.
- A2 `resume_code`: `code_inv` and `UEnv` at the resume (`ExecOut`: same code bytes; `Dyn` from `NextRound`) to chain the producer's next segment.
- B1 `kernel_switch_first_user`: extract from the proof of `ecall_exec` (the other process's phase) the consumer's first user state: `Dyn imgP (Wd 1) …`, `pc = 0x3000`, `UEnv`.
- B2 `segment_main_cons`: from 0x3018 to the first `ecall` (`sys_recv`), like `segment_main_prod`; B3 `ecall_link_cons`.
- C1 chaining of rounds: `NextRound`, `Hdiff` (`diff_inv_hdiff`), queues `qs`, `AbsRun` preserved from one round to the next; C2 correspondence between CompCert events and the kernel's messages (`Wspec`, `sys_recv`), not started.
- D end-to-end theorem (point 7 of the earlier list).

## Replay of head f174ba5 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`: translation validation OK; 449 theorems of the chain, 340 axiom reports (including `T8TrapEntry`, `T8EcallStep`, `T8LinkPriv9`–`11`, `T8LinkSegMain4`–`7`); no new axiom. Since then `T8EcallLinkFinal` (`ecall_link_prod`), `T8EcallResume` (`ecall_resume_prod`); replay of the head queued.

## Replay of head 2371460 (2026-11-14)

`scripts/t8-validate.sh` via `~/bl.sh 3`: translation validation OK; 449 theorems of the chain, 342 axiom reports (including `T8EcallLinkAsm`, `T8EcallLinkFinal`: `ecall_link_prod`, `T8EcallResume`: `ecall_resume_prod`, `T8End` corrected on `start s`); no new axiom. Since then `T8ResumeFacts`, `T8LinkSegMain8`–`11` (`segment_main_prod`: from `UEnv` to the `ecall` of `sys_send` in 16 steps, `ModeChain User`, `code_inv`), `T8LinkSegModes`/`C`; wired into the script, replay of the head queued.
