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

## Continuation of L1: word (`lw`) and sub-word loads — plan (2026-11-12)

Functions compiled by `ccomp -O1` reload `ra` with `lw`: until `lw` is simulated, no real program other than the two user programs enters the validation (`scripts/t8-forms-census.sh`). Steps, in order:
1. `mrel`: add the clause for 32-bit words that are pointers (`Mem.load Mint32 m b o = Some (Vptr bv ov)` ⇒ the flat word at `addr b o` equals `addr bv ov`); re-prove it in `sim_sw`, `sim_sw_ptr`, `sim_sw_undef`, `sim_allocframe`, `sim_add_ptr` and in the proofs of `T8Prod.v` / `T8Cons.v` that build `mrel0` and `mrel` after each store;
2. `T8Sim.ia`: `LoadWord` case (four flat bytes, little-endian); `T8Real.v`: `Grd`, `prim_loadword` (modelled on `prim_storeword`), size-4 PMP guard, `stepG_lw`, `leak_lw`;
3. `T8Mem.sim_lw` (`Vint` result through `mrel`'s bytes, `Vptr` result through the new clause), `memops_ok`, `sim_instr_all`; `lh`, `lhu`, `lb` then `sb`, `sh` on the same scheme;
4. M extension (`mul`, `mulh*`, `div*`, `rem*`);
5. put one of the `tests/t8/` programs into the validation, with its counter-tests (flip of each code bit).
None of this is done; `expand`, `isize` and the generator for these forms come from branch `t8-dumper`.

## What `EcallLink` rests on (2026-11-14)

`EcallLink s m := (∃ n, Rm DomU (mkst (regs s) (pc s) n) m) ∧ Rz s` (`T8End.v`; `n` is free: the contract reads only the registers, the `pc` and the reduced memory, and trap entry loses `npc`). `Rz s`: `x0` and the reduced state's slots `32`..`MB` are 0 (bookkeeping of the reduced state, nothing about architectural registers). The 16 steps of the segment are a `run1` execution with no asynchronous interrupt (`UStep`/`UT`), and `segment_main_prod` is about the binary `prod_prog`, not CompCert's Asm (that link is the translation validation).
- **Start** (`T8LinkStart`–`T8LinkStart5`, `T8LinkCrt0`): the bytes of both binaries are those of the image's RAM; the crt0 leads to `T8Prod.s0`/`T8Cons.s0`; under `UEnv`, `Rm DomU (reduce b) b`, `Rz` and `srel`/`mrel` of `main`; `first_user_prod_link` from `boot.s`.
- **Deterministic execution on the privileged machine**: `T8StepUniq`, `T8RunsToDet` (`runsTo_det_exact`/`_next`), `T8LinkDet`/`M`/`R`, `T8LinkPriv`–`T8LinkPriv11` (`xs_runN_unique(_s)`: abstract recursion, state-dependent `Hcons` not instantiated (the segments chain `det_run1_priv_ns`/`sw`); `detsteps_runN(_ustep)` is on the path), `stepGP`/`leakP` for 31 forms (`T8LinkPrivG`/`G2`), PMP gates (`T8PmpStack`, `T8LinkSegMain2`).
- **Producer segment**: `prod_crt0_priv` (crt0, three steps), `main_prefix_prod`/`main_rest_prod`/`segment_main_prod` (`T8LinkSegMain4`–`11`: from `UEnv` to the `ecall` of `sys_send` in 16 steps, `ModeChain User`, `code_inv`), `WConfined`/`NoWP` (`T8ConfW`, `T8ProdInvW`, `T8SemCW`); consumer: `cons_crt0_priv` (`T8LinkSegCons`).
- **Trap and resume**: `ecall_step` (`T8EcallStep`), `trapstate_same` (`T8TrapUniq`), `trap_entry_phase` (`T8TrapEntry`), `ecall_link_trap` (`T8EcallLinkAsm`), `ecall_link_prod` (`T8EcallLinkFinal`, conditional: see below), `ecall_resume_prod` (only builds `s' = reduce m2` with `EcallLink s' m2` under `Hk`, the contract, a hypothesis) and `resume_facts` (`Dyn`, `UEnv`, `DomU`, `nextPc` of the resume) — not composed (`T8EcallResume`, `T8ResumeFacts`); `kernel_switch_first_user` (`T8KernelSp`: the consumer's first user state, `pc = 0x3000`).

`ecall_link_prod` concludes `EcallLink s m` for the producer's first `ecall` under: a deterministic path of `n` steps of the privileged machine (intermediate states in User mode, `Rpm DomU (of_hw h0) User (start s) u`, executable `ecall` at `u`'s aligned `pc`), `UT mp Q` with `Q` true only in Machine mode and giving a trap machine `m` (`TrapState`, alignment, `nextPc = pc + 4`) — but `TrapState` does not constrain the source machine's `nextPc`: this clause is NOT provided by `phaseS`, and `ecall_link_prod` is a conditional link that the rest of the chain bypasses (`ecall1_link_core`, which uses the site machine `mu`) — and `Rz s` (`sim_runx_cz`). "The producer's first `ecall`" comes from the instantiations (`segment_main_prod`), not from the statement.

## Remaining (2026-11-14)

**Resume note (`t8-kernel-link`, 2026-11-14)**: compiled in isolation (full script replay in progress at the PC shutdown): `ecall_link_prod_u` (`T8EcallLinkFinal`), `ecall_exec_t`/`_img` (`T8KernelSpU`, copy of the body of `ecall_exec`; `T8KernelSpT` is `t8-concrete-run`'s version), `ecall_end_to_end_conf_t` (`T8EndT`), `ecall_prod_contract` (`T8EcallProd`: `EcallLink s m` and the kernel contract for the same trap machine, segment as hypothesis); validated by a full replay of the previous head: `cons_start_priv`, weakened `EcallLink`, `T8TrapEntry`, `T8EcallStep`. Next lemma: plug `ecall_prod_contract` into `segment_main_prod` (the producer segment's output: `DetSteps`, User modes, `Rpm`, `ufetchable`), then `EcallLink s' m2` at resume (`ecall_resume_prod` + `resume_facts`) and the chaining of rounds. Build logs: `~/t8k-validate*/rocq/*.log` and `/tmp/val2*.log` (local WSL, lost at shutdown), scratch scripts in the session's work folder; recompile `T8KernelSpU`/`T8EndT`/`T8EcallProd` first (`bash scripts/t8-validate.sh`, `CCDIR=~/compcert-dump`).

1. **The producer's first `ecall` — three lemmas left**: (i) start envelope `T8EcallFirstProdBoot` (`ecall_exec_boot` → `UEnv_of_Dyn` → `phaseS` → `ecall1_link_core`) — `t8-concrete-run`; (ii) weaken `EcallLink` so that it does not demand `nextPc m = pc m + 4` of the machine `m` of `ecall_exec` (`Rm_of_trap` gives `Rm` with `m`'s `npc`; alignment comes from `TrapSite`) and rewrite `ecall_end_to_end_conf`/`_at`, `ecall_resume_prod` accordingly — `t8-kernel-link`; (iii) assembly `ecall1_link_boot`: `EcallLink s' m_exec` for the `m` of `ecall_exec_boot`. Already done: `segment_main_prod` (with `Rz`), `ufetchable_ecall_prod`, `ecall1_link_core` (`EcallLink s' mu` for the site's machine, with `s'` existential: not identified with the `s` of `sim_runx_cz` nor the kernel's `m`, a lot remaining before `ecall_end_to_end_at`), `Rm_of_trap`. As long as `EcallLink` demands `nextPc m = pc m + 4`, the premises `EcallLink s m` of `ecall_end_to_end_at` are not shown satisfiable for `ecall_exec`'s `m` (same defect for `m2`: `nextPc m2 = pc m2 + 4` is in `NextRound`, not in the contract's postcondition); `ecall_link_prod` is to be restated or deprecated once `EcallLink` is weakened.
2. **Consumer**: `cons_start_priv` done (`T8ConsStart.v`: `UEnv cfgP1`, `pc = 0x3000` from `kernel_switch_first_user`, then `cons_crt0_priv`); `segment_main_cons` (from `0x3018` to the first `ecall`, `sys_recv`) and `ecall_link_cons` — `t8-concrete-run`.
3. **After the `ecall`**: plug `ecall_resume_prod` and `resume_facts` into the resume of `stepsEc`; `UEnv` at the resume with the PMP configuration of `h22` (`cfgP0`/`cfgP1` by process).
4. **Rounds**: `NextRound`, `Hdiff` (`diff_inv_hdiff`), queues `qs`, `AbsRun` preserved from one round to the next; correspondence between CompCert events and the kernel's messages (`Wspec`, `sys_recv`), not started.
5. **End to end**: compose `sim_runx_cz`, `ecall_end_to_end_at`, `EcallLink`; axiom report; `tcb.md` updated.
6. Forms without simulation: `mul*`/`div*`/`rem*`, `lb`/`lh`/`lhu`/`lw`, `sb`/`sh`, `Ploadsymbol_high`; `Pbtbl` not validated.

**Hypotheses that remain**: the consumer's "message received" path has no CompCert semantics (`consumer_msg_prefix`, `sw_vint_stuck`) and the consumer loop chooses an execution where every `sys_recv` returns `0xFFFFFFFF` (not a hypothesis of the theorem, but that execution is incompatible with a producer sending on the same endpoint: it does not hold for the real execution after the first send); the values returned by the `ecall` are existential in the loop theorems (`wf` not exposed); `mrel`/`Confined` only track `Vint` bytes (pointers not tracked) and the starting state's `Rz` is not plugged into the loops; the loops' contract is `ecall_contract_at`, abstract, and its discharge by the kernel is done for no complete `ecall`; output port `0x1001200c` out of scope (option A); the `AsmToJSON` dumper, extracted `Asmexpand`, printer, `as`/`ld` not verified; `external_functions_sem = sys_sem` (Parameter), `Archi.ptr64 = false`, start state `sp = 0x6000`, `ra = 0x200c` different from `Asm.initial_state`; two processes.

**Closing**: fresh-clone replay of the final head (`~/bl.sh 8 scripts/t8-rejeu-neuf.sh`, `CCDIR` built with the current patch); `tcb.md` and README aligned; merge `main` into the branch before the final merge; tag.

## Replay prerequisites

`scripts/t8-validate.sh`: opam switch `riscv-verified` (`env/versions.env`, Rocq 9.2); CompCert 3.17 built with `patches/compcert/0001-riscv-asmtojson.patch` of the replayed revision (`CCDIR`, here `~/compcert-dump`; after the patch run `make -f Makefile.extr depend` before `make`, otherwise `AsmToJSON` does not see `Json`); bedrock2 built by `scripts/j0-build.sh` (argument, here `~/final-main3/deps/bedrock2`); the kernel's `.vo` from `scripts/kernel-build.sh` in the same universe (`KB`, must contain `KChain9.vo`; here `~/final-main3-kb`); binutils `riscv64-unknown-elf`, `python3`, 3 GB reserved by `~/bl.sh 3` (the full replay takes about an hour). A CompCert built with an older patch produces `Psw` instead of `Psw_a` and makes `T8Prod.v` fail. The file order of the script's compile loop follows the dependencies (`T8LinkSegModes` before `T8LinkSegMain6`).

## Last replay

Head `5412437` (second PC, `~/bl.sh 6`, `CCDIR=~/compcert-dump`, `KB=~/kb-pc2`): translation validation OK, 449 theorems of the chain, 356 axiom reports (`T8ResumeFacts`, `T8LinkSegMain6`–`11`, `T8LinkSegModes`/`C`, `T8EcallResume`, `T8EcallLinkFinal` included), no new axiom. Files that arrived since (`T8LinkSegRz`, `T8LinkSegMain12`, `T8EcallFirstProd`, `T8EcallFirstProdBoot`, `T8EcallFirstProdBootEnv`, `T8LinkConsB`, `T8LinkConsC1`–`3`, `T8EcallFirstCons`) are not covered yet (the local replay val35 failed at `T8Assump2`: `mp_as_sP` not found, incomplete imports, fixed in 356ca73; replay on pc2 in progress); the replay history is in [tcb-journal.en.md](tcb-journal.en.md).

## Merge of `main` (171e44d): trial branch `t8-main-merge`

`main` changed the kernel (`KChain8`–`10` generic over `UCon`, strengthened `ValsAt`, `KUCon`, `KTwoRun`, `proofs/priv/KernelUserNI`). The merge is done and pushed on branch **`t8-main-merge`** (d25f3f4: conflicts in `tcb.md`, the journal and the scripts resolved keeping the T8 version); `t8-compcert-riscv-coq` is left alone until `T8Kernel*` compiles against the new kernel. Computation in progress on the second PC (`~/t8mm.log`: `processor`, `kernel-build.sh`, then `t8-validate.sh`, `KB=~/t8mm-kb`). Sessions porting `T8Kernel*`, `T8KernelSp` or `T8EcallLink*` to the new kernel do it on `t8-main-merge` (`git fetch origin t8-main-merge`); they also carry over the deliveries of `t8-compcert-riscv-coq` there.

## Division of work (2026-11-14): identifying the trap machine

`T8EcallFirstProdFinal.ecall1_link_final` (`t8-concrete-run`, with `T8KernelSpT.ecall_exec_t`, `T8ExecOutCongr`, `T8StepsFun`) gives, from the hypotheses of `ecall_exec_boot`, the same machine `mu` for `EcallLink s' mu` and for `ExecOut`: the kernel's contract applies with `m := mu`, with no `nextPc` of the existential `m`. It replaces `ecall_link_prod` and makes `ecall_link_prod_u` and a second `T8KernelSpT.v` obsolete: `t8-kernel-link` does not write them; she pushes `cons_start_priv` and the weakened `EcallLink` (if still useful for the resume) and ports her files onto `t8-main-merge`. Remaining according to `t8-concrete-run`: (a) identify `s'` with the reduced state of `sim_runx_cz` (existential `Ls`: export the explicit chain and `steps_fun`, or strengthen the runner); (b) the resume state (`EcallLink s1 m2`); (c) the consumer's envelope once `cons_start_priv` is there.
