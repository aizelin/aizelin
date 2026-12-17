# T9 — the calling convention between CompCert programs and the kernel (2026-11-08)

[Français](t9-abi.md) · **English** — translation of the French document, which remains the reference.

T9 (`docs/tcb.md`): “equivalence of calling conventions (CompCert's ILP32D ABI vs what the kernel assumes)”. This document says exactly what T9 covers, what is established and by what, and what remains. Scoped on 2026-11-08 (reading of the repository and of CompCert, replayable probes, independent review of the plans) and carried out the same day.

## 1. What T9 is about

The two user programs (`sw/user/producer.c`, `consumer.c`) are compiled by CompCert, which assumes a calling convention: integer arguments in `a0`–`a7` then on the stack, result in `a0`, `sp` and registers `s0`–`s11` preserved by every call, external calls included. These programs call the kernel only through three hand-written assembly functions (`sw/user/sys.s`: `sys_send`, `sys_recv`, `sys_yield`) that perform an `ecall`: number in `a7`, endpoint in `a0`, value in `a1`. The kernel (compiled by bedrock2, with its own convention) is never called as a function by user code: only the `ecall` boundary is involved, and bedrock2's convention does not cross it.

**T9 is the hypothesis of no theorem.** `hw_system` rests on the bytes of the two binaries, and `UT` is proved on decoded machine words, without CompCert's semantics. T9 only conditions the link between the C and the binary, which goes through CompCert's semantics and is therefore not separable from T8.

| Gap | What it is | Where |
|---|---|---|
| T7 | the unverified toolchain between CompCert's theorem and the bytes: `Asmexpand.ml` (stack frames, aggregate copies), assembly printing (`TargetPrinter.ml`), GNU `as` and `ld` | checked for `as` and `ld` only (`Validate.v`, `check-progs.sh`, `KImageHex`); `TargetPrinter.ml` and `Asmexpand.ml` are not verified |
| T8 | CompCert's `Asm` semantics is not linked to riscv-coq: block memory vs flat RAM, instance of `external_functions_sem`, events, floating-point registers, MMIO write through an integer-to-pointer cast | scope “binary of the two programs” (J7) |
| **T9** | the interface contract at the external-call boundary, registers side (the stack is the process's own, see §3) | this document |

Rule of thumb: a statement that cites `Asm.v`, `external_functions_sem` or `Mem` is T8; a statement about `sys.s`, `crt0.s` or the words of `prod_prog`/`cons_prog` is T9; a statement about `as`, `ld`, `Asmexpand` or `TargetPrinter` is T7.

## 2. What is established

| CompCert requirement | What establishes it | Nature |
|---|---|---|
| Arguments in `a0`, `a1`…, result in `a0` | `AbiCompCert.compcert_arguments`: CompCert's `loc_arguments`/`loc_result` for the three signatures are `[a0; a1]`, `[a0]`, `[]` and `a0`; `result_register_a0`: only `sys_recv` writes `a0` | Coq (depends on `Archi.ptr64`, a CompCert `Parameter`, `false` for rv32-linux) |
| `sp` and `s0`–`s11` preserved by the call | user-code side: `AbiCompCert.stubs_avoid_preserved` (the three calls write neither `sp` nor any register CompCert's `is_callee_save` declares saved; the list is COMPUTED from CompCert, `callee_saved_is_compcert`); CompCert's own external-call model is checked: `undef_keeps_sp_and_saved` (its `undef_caller_save_regs` keeps `sp` and these registers), `undef_destroys_stub_registers` (it makes `x1`, `x3`, `x4`, `x10`, `x11`, `x17`, `x31` undefined), `preg_of_names` (`Rn` is `IR Xn`); kernel side: `trap_entry_correct`, `trap_exit_correct`, `Kernel.ctxs_trap` (the stub saves and restores `x1`, `x3..x31` and `sp`; only `a1` and the stored `pc` change) | Coq (statements that name `Asm` or `loc_arguments` depend on `Archi.ptr64`, a CompCert `Parameter`) |
| Registers written = registers destroyed by the call | `AbiCompCert.stubs_write_destroyed`: everything the calls write (`a0`, `a1`, `a7`) is in `destroyed_at_call` | Coq |
| Return `PC <- RA` | every call ends with `ret` (`KernelAbi.stubs_end_in_ret`) and does not write `ra` (`stubs_keep_saved`) | Coq, no axiom |
| No memory access by the calls | `KernelAbi.stubs_no_mem`; the kernel's memory isolation of the processes is C4 (`KHwIso`) | Coq, no axiom |
| Code footprint | `KernelAbi.stubs_write_only`, `prod_abi`, `cons_abi`, `abi_contract`: the stubs are pinned by their exact content; they write only `a0`, `a1`, `a7`; `gp`/`tp` never read or written; `sp` written only by `crt0` and `main`'s prologue; producer: only `s0` among the saved registers, consumer: none; `main` has no `jalr` | Coq, no axiom |
| Independence from the other registers | `KernelUSys.user_UT`: true for any content of the registers other than `ra` and `s0` | Coq (existing) |
| No floating-point instruction | `KernelAbi`: any instruction outside the 11-form fragment makes the check fail; `decode RV32IM` returns “invalid” for an F/D word (`DecodeValid.v`); `build-user.sh`: `-fno-fpu` and guards by mnemonic AND by encoding | Coq + build check |
| Same code under `ilp32` and `ilp32d` | `scripts/check-abi-ident.sh`: `producer.bin` and `consumer.bin` identical; and `-fno-fpu` does not change CompCert's assembly | replayable check |
| More than 8 arguments, `long long`, structures | `scripts/t9-sondes.sh`: ten integer arguments (the 9th and 10th, of values 9 and 10, stored at `0(sp)` and `4(sp)`) and `long long` like gcc `-mabi=ilp32`; structures by value refused by CompCert (with `-fstruct-passing` it passes them by pointer, which its source marks “Wrong”: `cparser/Machine.ml`, target `rv32`) | observations on CompCert 3.17, not proofs |

### CompCert side (since T8, [framing](t8-compcert-riscv-coq-cadrage.en.md))

The rows above compare the code with CompCert's conventions; T8 also proves the consequence at the level of registers and memory, in riscv-coq's state relation:

| Statement | File | What it establishes | Relative to |
|---|---|---|---|
| `sim_ext_void`, `sim_ext_recv` | `T8Ext.v` | if the states are related at the call point, for every arrival state of the `ecall` allowed by `ecall_contract`, the execution of the routine (`li a7,k ; ecall ; ret`, plus `mv a0,a1` for `sys_recv`) leads to a state related to that of `exec_step_external`: `Vint`/`Vptr` registers preserved, result in `a0`, `pc` = return address, memory | the instance of `external_functions_sem`: unchanged memory and `sys_recv`'s result = value of `a1` (hypotheses `Hext`, `Hw`) |
| `sim_runx` | `T8Run2.v` | composition of ordinary steps and external calls into a sequence of riscv-coq instructions, for every `ecall` behaviour allowed by `ecall_contract` | the same |
| `producer_run_sim`, `producer_run_loop`; `consumer_run_sim`, `consumer_run_loop` | `T8Prod.v`, `T8Cons.v` | instance on the producer's `main` (start-up, then `k` loop rounds for every `k`, `sys_send` and `sys_yield` calls) and on the consumer along the no-message path (`sys_recv` returns `NO_MSG`, `sys_yield`), memory of `Genv.init_mem` | one `external_call` with unchanged memory per call, result `Vundef` or `Vint 0xFFFFFFFF`; the bytes of the routines, checked by computation (`stub_*_ok`) |
| `ecall_contract_img`, `ecall_exec_img`, `ecall_contract_conf_img` | `T8Kernel.v`, `T8KernelSp.v` | the kernel satisfies `ecall_contract`: at resumption all registers 0..31 except `a1` are those of the `ecall` (hence `sp`, `ra`, `s0`–`s11`), `pc + 4`, the program's memory preserved | the image, three processes; conditional on `Dyn`, `Hdiff`, `Hread` and `Rz` (`Hdom` lifted; `Dyn` and `Hdiff` discharged at the image's first user state by `ecall_exec_boot`); `ecall_contract_conf_img` restricts the contract to `Confined` memories (bytes readable in `p`'s stack or the code) and no longer has `Hread`; without `Hsp` or `Hmem` |

With `ecall_contract` as the interface, the preservation of `sp` and of the saved registers across a system call is thus established over three links (routine code, kernel, relation with CompCert's state), under these reservations. This is not a proof of CompCert's calling convention in general: `AbiCompCert` remains the statement about its definitions, and `external_functions_sem` is not instantiated.

The proof path is therefore: bytes of the binary → `prod_words` (`scripts/check-progs.sh`) → `prod_prog` (`prod_encodes`, Coq) → footprint (`KernelAbi`) → comparison with CompCert (`AbiCompCert`).

## 3. What is not established

- **CompCert's half is partly established, relative to hypotheses (§ 2, “CompCert side”), and not closed.** Missing: the instance of `Events.external_functions_sem` for the three calls (a CompCert `Parameter`: unchanged memory and the result of `sys_recv` equal to the value the kernel puts in `a1` are hypotheses of the statements, not proved); the link between CompCert's events and the kernel's messages; `Hread` and `Rz` of `ecall_contract_img` (every byte CompCert reads is in `p`'s stack, the code or the rodata; the reduced state's cells outside the registers are zero), not discharged for the two programs, and `Dyn` and `Hdiff`, discharged only at the image's first user state (`ecall_exec_boot`), without the image's binaries being established identical to those CompCert compiles for `T8Prod`/`T8Cons`; more than three processes; the consumer's branch that receives a message: it ends on the write to the output port, outside the scope (decision L5, option A). Detail and cost: [t8-compcert-riscv-coq-cadrage.en.md](t8-compcert-riscv-coq-cadrage.en.md) § 4 and 6.
- **The footprint is syntactic.** `rw` reads the destination register from the fields of each instruction (eleven forms); it is a transcription of the execution semantics, cross-checked by the `KernelUT.UT_*` lemmas (next state `setReg rd v regs`), not proved against `Execute.execute` in general. `Ecall` is given there as the kernel's contract (it reads `a7`, `a0`, `a1` and writes `a1`), a hypothesis taken from `Kernel.ctxs_trap`, not a property proved here.
- **`main` never returns** for these two binaries: the restoration of callee-saved registers is not established, it is vacuous. The contract is “the system calls modify neither `sp` nor `s0`–`s11`”; the producer's `main` modifies `s0` but never returns.
- **The preservation of `sp` across a complete `ecall`** (process p, then the two others, then resumption of p) now has a statement: `T8KernelSp.ecall_exec_img` (the machine at p's resumption carries the `save_regs` registers except `a1`, the same `sp`, `pc + 4`, the same memory above `pr_lo P` outside the other process's stack) and `ecall_contract_img`, which derives `ecall_contract` from it (all registers 0..31 except `a1` unchanged, hence `sp`, `ra` and `s0`–`s11`). The resumed `sp` is `ctxs[36 q + 2]`, equal to that of `ctxs` before the trap and then to `sp` at the `ecall`. Scope: the kernel image, three processes, under the invariants of `KSafeGWS`/`Dyn` (`PmpAny`, `UHi`, `CtxAll`, `AbsRun`…) and the hypotheses `Dyn`, `Hdiff`, `Hread`, `Rz` (`Hdom` is lifted); without `Hsp` or `Hmem`. The 6–14 day estimate of this bullet in the previous version of this document is obsolete.
- **The link with the kernel's argument registers is by number**: `Kernel.decode` reads `a7`, `a0`, `a1` (indices 17, 10, 11), CompCert gives `R10`, `R11`; no single statement links the two, and the signatures in `AbiCompCert` are transcribed from `syscall.h`.
- **The stack is partly established**: the calls do not access memory (`stubs_no_mem`), `main`'s stack is in the process's partition (C4 isolation), the frame allocation (`Pallocframe` against `mv x30,x2 ; addi x2,x2,-N ; sw x30,ofs(x2)`) is simulated (`T8Mem.sim_allocframe`) and executed on the producer's `main` (`T8Prod`). Still outside the proof: `Asmexpand.ml`, which produces these instructions (T7; `t8-validate.sh` checks on the two binaries that they are those of the dumped Asm), `Pfreeframe` (never executed: `main` does not return), the placement of the producer's stack in the simulation (`0x6000 - 16`), a choice of the file not explicitly linked to the kernel's.
- **Each new program needs its own check**: no general ABI is proved.
- The version announced by `ccomp` is 3.17 while `setup-compcert.sh` pins tag v3.18. The assembler, the linker and `Asmexpand.ml` are T7. CompCert's license remains non-commercial in its free version.

## 4. Replaying

```bash
scripts/build-user.sh            # CompCert -fno-fpu, F/D guards, gp/tp, ELF flags
scripts/test-guards-fp.sh        # guard self-test, without CompCert (also in the light CI)
scripts/check-abi-ident.sh       # same binaries under ilp32 and ilp32d, same assembly with -fno-fpu
scripts/t9-sondes.sh             # CompCert observations against gcc ilp32
scripts/check-progs.sh           # Coq words = binary
scripts/abi-compcert.sh          # AbiCompCert.v against CompCert's definitions
```

`KernelAbi.v` is compiled with `proofs/priv` by `scripts/j0-build.sh` (list in `scripts/mk-priv-bridge.sh`); its axioms are reported by `scripts/kernel-build.sh`.

## 5. What remains open for T9

1. **The instance of `Events.external_functions_sem`** for `sys_send`, `sys_recv`, `sys_yield`: a CompCert `Parameter`, provided at extraction only. The statements assume it by hypothesis (`external_call` with unchanged memory, result `Vundef` for `sys_send`/`sys_yield`, `Vint` of the received value for `sys_recv`).
2. **The link between CompCert's events and the kernel's messages**: the value `w` the `ecall` puts in `a1` is given by `Wspec` (`ecall_contract_img_event`: head of the endpoint's queue for a receive, otherwise `a1` unchanged), which supplies the `Hw` of `sim_ext_recv`; it remains for the instance of `external_functions_sem` of `sys_recv` to return this value, and the queue holding the other program's messages is the abstract kernel's semantics, not linked to CompCert's events.
3. **Confinement, `Rz` and the composition**: `Hread` cannot be discharged as such (`ecall_contract` quantifies over every CompCert memory related to the reduced state, including one that places a block on the kernel's memory); `ecall_contract_conf_img` replaces it with `Confined`, proved for the execution memories of the producer and of the consumer (`confined_prod`, `confined_cons`, `T8Conf.v`); the `T8Ext` contract remains to be restricted likewise so that `stepsE` uses it. `Rz` is preserved by one step for the register-writing forms, `lbu`, `sw`, `jal`, `jalr 0` and proved for the starting states `T8Prod.s0` and `T8Cons.s0` (`T8Rz.v`, `T8RzStep.v`); its preservation along the loops up to the first `ecall` is not. The rest: `Hdom` is lifted (the user RAM, the code and the rodata are in memory in both machines) and `Hcov` in part; `Hdiff` reduces to `DiffInv`, proved for the image and preserved from one round to the next, but `Hread` (every byte CompCert reads is in `p`'s stack, the code or the rodata) and `Rz` are discharged for neither program. The composition of CompCert's concrete execution, the kernel contract and the restriction to riscv-coq is not stated end to end (`T8End.v` lists what does not fit: the reduced state at the trap, `Hread` for `T8Prod.mD`, the scheduling of the no-message path).
4. **More than three processes**: the image and the statements have three processes (`KImageStat.img_npn`).
5. **The consumer's branch with a message**, which writes to the output port `0x1001200c`: a `Vint` address for CompCert, outside what T8 links ([t8-l5-port-de-sortie.en.md](t8-l5-port-de-sortie.en.md)).
6. **`Asmexpand.ml`, `TargetPrinter.ml`, GNU `as` and `ld`** (T7): T8 checks their result on the two binaries (`expand`, dumped AST), it does not prove them; the dumper is not verified either.
7. **`main` never returns**: the restoration of callee-saved registers remains vacuous (`Pfreeframe` never executed).
8. **The stack placement** of the simulation (producer `0x6000 - 16`, consumer `0x8000`) is a choice of the files, not explicitly linked to the kernel's in the concrete statements.
9. **The general ABI**: no statement about more than 8 arguments, `long long` or structures beyond the probes of `scripts/t9-sondes.sh`; each new program needs its own check.
10. **Argument registers by number**: `Kernel.decode` reads `a7`, `a0`, `a1` (indices 17, 10, 11); the signatures in `AbiCompCert` are transcribed from `syscall.h`.
11. **Values other than `Vint`, `Vptr`, `Vundef`** (floats, `Vlong`) are not in the state relation: irrelevant for these programs, where the absence of floating-point instructions is checked.

**What is provable first** (estimated cost, not measured):

- Point 10 (registers by number): `Kernel.decode` reads indices 17, 10 and 11 of the context, `rnum X17`, `rnum X10`, `rnum X11` equal those numbers and `void_code`/`recv_code` write `a7` and `a1`: the agreement is literal; a lemma naming it, in the context of `T8Kernel.v`, takes half a day.
- CompCert instruction forms without simulation (relevant to the general ABI, point 9): the M extension (`mul`, `mulh`, `mulhu`, `div`, `divu`, `rem`, `remu`), 8- and 16-bit loads and stores and the 32-bit load, `Ploadsymbol_high`; `Pbtbl` is not validated either. The computations, shifts, conditional branches (`T8Link.v`) and the jumps `jr`/`jalr`/`tail` (`T8Forms.v`) are. Loads and stores require extending `mrel` to pointer bytes (restoring `ra` reads a pointer back): of the order of a week; the M extension, two to three days (`Utility.highBits`, `Zmod.squot` against `Int.mulhs`, `Int.divs`).
- Points 1 to 3 and 6: of the order of weeks each, see the framing (steps c and d).
- Points 4, 5, 7, 8 and 11: no statement to prove (out of scope, vacuous or a file choice).
