# T9 — the calling convention between CompCert programs and the kernel (2026-11-08)

[Français](t9-abi.md) · **English** — translation of the French document, which remains the reference.

T9 (`docs/tcb.md`): “equivalence of calling conventions (CompCert's ILP32D ABI vs what the kernel assumes)”. This document says exactly what T9 covers, what is established and by what, and what remains. Scoped on 2026-11-08 (reading of the repository and of CompCert, replayable probes, independent review of the plans) and carried out the same day.

## 1. What T9 is about

The two user programs (`sw/user/producer.c`, `consumer.c`) are compiled by CompCert, which assumes a calling convention: integer arguments in `a0`–`a7` then on the stack, result in `a0`, `sp` and registers `s0`–`s11` preserved by every call, external calls included. These programs call the kernel only through three hand-written assembly functions (`sw/user/sys.s`: `sys_send`, `sys_recv`, `sys_yield`) that perform an `ecall`: number in `a7`, endpoint in `a0`, value in `a1`. The kernel (compiled by bedrock2, with its own convention) is never called as a function by the user: only the `ecall` boundary is involved, and bedrock2's convention does not cross it.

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

The proof path is therefore: bytes of the binary → `prod_words` (`scripts/check-progs.sh`) → `prod_prog` (`prod_encodes`, Coq) → footprint (`KernelAbi`) → comparison with CompCert (`AbiCompCert`).

## 3. What is not established

- **CompCert's half is T8.** Closing T9 “in CompCert's sense” requires instantiating `Events.external_functions_sem` for the three calls, linking the `exec_step_external` contract to the `ecall` stack plus kernel, and bringing CompCert's block memory model closer to the flat RAM: several months, see `docs/silicium-logiciel.md`.
- **The footprint is syntactic.** `rw` reads the destination register from the fields of each instruction (eleven forms); it is a transcription of the execution semantics, cross-checked by the `KernelUT.UT_*` lemmas (next state `setReg rd v regs`), not proved against `Execute.execute` in general. `Ecall` is given there as the kernel's contract (it reads `a7`, `a0`, `a1` and writes `a1`), a hypothesis taken from `Kernel.ctxs_trap`, not a property proved here.
- **`main` never returns** for these two binaries: the restoration of callee-saved registers is not established, it is vacuous. The contract is “the system calls modify neither `sp` nor `s0`–`s11`”; the producer's `main` modifies `s0` but never returns.
- **The preservation of `sp` across a complete `ecall`** (process p, then the other process, then resumption of p) has no dedicated statement (for `ra` and `s0` the composition over a round exists: `KChain8.CtxAll`, needed by `user_UT`): the pieces exist (`trap_entry_correct`, `trap_exit_correct`, `ctxs_trap`) but their composition over a round is not a named theorem. Estimated at 6–14 days (it would reopen `KChain6`/`8`/`9`, a `kernel-build` of about 1 h 05 per attempt), it changes no theorem: not done.
- **The link with the kernel's argument registers is by number**: `Kernel.decode` reads `a7`, `a0`, `a1` (indices 17, 10, 11), CompCert gives `R10`, `R11`; no single statement links the two, and the signatures in `AbiCompCert` are transcribed from `syscall.h`.
- **The stack is not established**: the calls do not access memory (`stubs_no_mem`), `main`'s stack is in the process's partition (C4 isolation), but its frames are CompCert's (`Asmexpand.ml`, T7 and T8).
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
