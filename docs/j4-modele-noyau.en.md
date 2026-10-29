# J4 — Execution model of the kernel (design, 2026-10-19)

[Français](j4-modele-noyau.md) · **English** — translation of the French document, which remains the reference.

Goal of the milestone ([PLAN.md](../PLAN.en.md)): a specification of the kernel running in M mode, interrupts masked, on the privileged platform (`proofs/priv/PrivPlatform.v`), and stubs `trap_entry` / `trap_exit` proved at ISA level, composable with `compiler.Pipeline.compiler_correct`.

## 1. Findings from reading

- **What we already have.** `sat_step` (a step of `run1` on the privileged platform, trap included), `run1_priv` (a privileged step: CSR, `mret`, illegal word → `psem_ins`), `Transfer.v` (`transfer`, `NAP`: a non-privileged instruction reduces to `MetricMinimalMMIO`), `mcomp_sat_embed` (a safe computation on `MetricMinimalMMIO` is safe on the privileged platform if the PMP allows everything: M mode, `pmpcfg0 = 0`).
- **What bedrock2 provides** (`compiler/RunInstruction.v`): `run_Addi`, `run_Lw`, `run_Sw`, `run_Jal`, `run_Jalr0`… on `MetricMinimalMMIO`. The instructions of the stub that do not touch CSRs (saving and restoring registers, calling the kernel) reduce to them through `Transfer.v`; only `csrrw`/`csrr` and `mret` go through `psem_ins`.
- **What is missing**: a notion of “n steps” on the privileged platform (only `sat_step` exists), a predicate for a program in memory for this platform, and a context convention.

## 2. Decisions

| # | Decision | Reason |
|---|---|---|
| **K1** | The kernel runs in M mode with `MIE = 0` (interrupts masked) and the PMP off while it runs; only U mode is constrained by the PMP | The kernel compiled by bedrock2 is then a computation of `MetricMinimalMMIO`: `compiler_correct` and `mcomp_sat_embed` apply as they are |
| **K2** | Context convention: in U mode, `mscratch` holds the address of the context area of the current process; in M mode it holds 0 | A single instruction (`csrrw sp, mscratch, sp`) swaps the user stack and the context pointer, without a free register |
| **K3** | `trap_entry` (at the address of `mtvec`, direct mode): swaps `sp`/`mscratch`, saves `x1..x31` (except `sp`) and the user `sp`, `mepc`, `mcause`, `mtval` in the context area, loads the kernel stack, calls `kernel_trap` | Classic form, about 40 instructions, without a branch |
| **K4** | `trap_exit`: restores `mepc`, the registers, puts `mscratch` back on the context, `mret` | Symmetric to K3 |
| **K5** | Statements on the privileged platform, not on Kami: the theorem T-priv already links the hardware to it | No new hardware proof in J4 |
| **K6** | A non-privileged instruction is executed through `Transfer.v` + `RunInstruction.v`; a CSR instruction through `run1_priv` | Maximum reuse |

## 3. Steps

- **J4.0** design (this file).
- **J4.1** `proofs/priv/KernelModel.v`: `steps n` (n steps of `run1`, without a trap), predicate `prog_at` (a program of instructions at an aligned address, in `getXAddrs`), progress lemmas: a non-privileged instruction and a `csrrw` instruction advance by one step with the expected effect.
- **J4.2** `trap_entry`: definition of the instructions (`Encode`), lemma `trap_entry_correct`.
- **J4.3** `trap_exit`: definition and lemma `trap_exit_correct` (state restored, mode ← MPP, pc ← mepc).
- **J4.4** composition with the compiled `kernel_trap`: a statement “entry, call, exit” under the assumptions of `compiler_correct`.
- Fallback criterion: if `steps` on the privileged platform proves too heavy, state the stubs on `MetricMinimalMMIO` with abstract CSR primitives (a gap to record in `docs/tcb.md`).

## 4. Progress and correction of method (2026-10-19)

- **“Elimination” form.** The project's theorems have the form “if the computation is safe on the platform, then…” (`run1_priv`); safety is an assumption of the top-level statement (like that of `compiler_correct`). The stubs will therefore be stated in this form: the converses of `elim_*` are not needed (the decision of the initial step J4.1 is dropped).
- **Done.** `proofs/priv/KernelModel.v`: `runs`, `runs_add`, `runs_step_embed`. `proofs/priv/KernelCsr.v`: `psem_csrrw_mscratch` (exact effect of `csrrw rd, mscratch, rs` in M mode) and `step_csrrw_mscratch` (if the step is safe, the postcondition holds on the computed state).
- **Remaining for J4.2.** (1) The ordinary step (`lw`, `sw`, `addi`, `jal`) in elimination form: bedrock2's lemmas (`RunInstruction.v`) are in the direct direction, with `valid_machine` and `program` of the compiler's separation logic; to derive an elimination from them we need (a) a non-vacuity lemma for `free.interp` and (b) the conjunction of two postconditions (`interpret_action_and`, already in `Transfer.v`). (2) The `csrr` steps of `mepc`, `mcause`, `mtval` and `mret`: same lemmas as `step_csrrw_mscratch` with other CSRs. (3) Assembling the ~45 steps of `trap_entry`.

## 5. Ordinary steps (2026-10-19, evening)

`proofs/priv/KernelStep.v` (compiled by bedrock2's `make` as `processor.KernelStep`, copied by `scripts/mk-priv-bridge.sh`) gives, **without converses and without going through bedrock2**, the exact effect of a step for:

| Lemma | Instruction | Own assumptions |
|---|---|---|
| `step_addi` | `addi rd, rs, imm` | none (apart from fetch) |
| `step_lw` | `lw rd, imm(rs)` | PMP gate true, word readable at the address |
| `step_sw` | `sw rs2, imm(rs1)` | PMP gate true, 4-byte write succeeds; invalidates the written `xaddrs` |
| `step_csrrw_mscratch` (`KernelCsr.v`) | `csrrw rd, mscratch, rs` | M mode, `hw_ok` |

Method: `run1_prefix` reduces `run1` to `tail_of ins`; the tail is eliminated by the `elim_*` lemmas of `CsrSpec.v` plus `elim_loadWord_exec` and `elim_storeWord_exec` (new, going through `priv_step_gate_ok`). Pitfall: the machine must be opened (`destruct m`) before eliminating, otherwise `getRegs (withLeakageEvent …)` does not reduce; and `apply elim_getRegister in H` can unfold `Execute.execute` by conversion (count the `rewrite sat_bind` by hand). `runs_to_sat` + `runs_addi` show the connection with `runs` (n steps without a trap).

**Remaining for `trap_entry`**: the `csrrs`/`csrr` variants for `mepc`, `mcause`, `mtval` (copies of `step_csrrw_mscratch`), `jal` (call of the kernel); the forms `runs_lw`/`runs_sw`/`runs_csrrw` (same scheme as `runs_addi`); assembling the sequence of instructions with its memory conditions (distinct addresses in the context area, successful writes, instructions not overwritten). This is better done with a single “computed step” function than by a hand proof of ~45 steps: that is the subject of the next step.

## 6. Chaining (2026-10-19, night)

- Done: `step_jal` (`KernelStep.v`), `step_csrr` (reading a CSR of class “five” in M mode, `KernelCsr.v`), and `KernelRuns.v`: `runs_lw`, `runs_sw`, `runs_jal`, `runs_csrr`, `runs_csrrw_mscratch` (and `runs_addi` in `KernelStep.v`), all of the form “`runs (S k)` from the current state ⇒ `runs k` from the computed state”. The six files `Kernel*.v` are copied by `scripts/mk-priv-bridge.sh` and compiled by bedrock2's `make` (`processor.Kernel*`).
- **Remaining for `trap_entry`**: (1) decoding the fetched instruction: riscv-coq's `decode_encode` + `encode_range` give `decode RV32IM (unsigned (of_Z _ (encode i))) = i` if `verify i RV32IM` (model: `go_fetch_inst` of `compiler/GoFlatToRiscv.v`); (2) memory: a write succeeds if the address is in the context area (`Memory.store_bytes`), and it leaves the code and the words already saved intact (riscv-coq's `load_store_bytes_*` lemmas); (3) the program `trap_entry` (≈ 45 instructions) and its statement: registers saved in the context area, `mscratch` and `sp`, `mepc`/`mcause`/`mtval` copied, M mode, pc = `kernel_trap`. The chaining is done by a tactic that applies the right `runs_*`.

## 7. `trap_entry` proved (2026-10-19, night)

**Done** (all compiled by bedrock2's `make` as `processor.Kernel*`, copied by `scripts/mk-priv-bridge.sh`, no `Admitted`):

| File | Contents |
|---|---|
| `KernelMem.v` | `far a b` (two disjoint 4-byte words), `store4_ok`, `load4_store4_same`, `load4_store4_far`, `load_Z_unchecked_far`, `isXAddr4_invalidate_far`: writing 4 bytes changes neither the reads nor the `xaddrs` of a distant word |
| `KernelTrip.v` | `Trip n P Q` (n steps from P, safe, arriving in Q and the continuation `runs k` holds), `Trip_seq`, `St pc regs mem xa h` (exact state in M mode), and the triples `Trip_lw/sw/jal/csrr/csrrw_mscratch` |
| `KernelSaves.v` | `Trip_saves`: by induction on the list, a sequence of `sw base, r, o` stores each register at `ctx + o` and touches neither the code nor distant words |
| `KernelEntry.v` | `entry_prog` (42 instructions) and `trap_entry_correct` |

**Statement of `trap_entry_correct`** (assumptions: code in memory and executable, `ctx = mscratch` aligned, a 144-byte context area readable and disjoint from the code, an aligned `jal` jump): there exist `regs'`, `mem'`, `xa'`, `h'` and `ksp` such that `Trip 42` leads from the entry state to a state with pc `kernel_trap`, with
- `h' = hs_mscratch h0 0` (M mode: `mscratch = 0`, convention K2), the other CSRs unchanged;
- `ra = pc_jal + 4`, `sp` = the kernel stack read at `ctx + 140`, `t0` = `mtval`; every other register is the one at entry;
- `ctx + 4r` holds the register `xr` at entry (r = 1, 3..31), `ctx + 8` the user `sp`, `ctx + 128/132/136` `mepc/mcause/mtval`;
- memory and `xaddrs` unchanged away from the written words (`Unch`).

Axiom: `Print Assumptions trap_entry_correct` only gives `functional_extensionality_dep`.

**Pitfalls met**: (1) `lia` does not know congruences (`x mod 4 = 0` ⊢ `4 ≤ y − x`): go through `Z.mod_divide`; (2) `repeat split` goes down under `forall`/`→`; (3) a `subst` of an equality `getReg regs b = ctx` removes `ctx`; (4) `set … in *` makes the variables opaque to `rewrite`; (5) the `with*` functions of `RiscvMachine` are written by pattern matching: open the machine (`destruct m`) before projecting.

**Remaining**: J4.3 `trap_exit` (`mret`: `mepc`, registers, mode), J4.4 composition with the compiled kernel (`compiler_correct`, going from the `Trip` form to bedrock2's separation logic).

## 8. `trap_exit` proved (2026-10-19, night)

New files: `KernelLoads.v` (`Trip_loads`: a sequence of `lw` from the context area, memory unchanged), `KernelExit.v` (`exit_prog`, 35 instructions, and `trap_exit_correct`). Additions: `psem_csrrw`/`step_csrrw`/`psem_mret`/`step_mret` (`KernelCsr.v`), `runs_csrrw`/`runs_mret` (`KernelRuns.v`), `Trip_csrrw`/`Trip_mret`/`StRet` (`KernelTrip.v`).

Program: `lw t0,128(sp) ; csrw mepc,t0 ; csrw mscratch,sp ; lw xr,4r(sp)` (r = 1, 3..31) ; `lw sp,8(sp) ; mret`. Assumptions: `sp = ctx` aligned, context area readable, code in memory and executable. Conclusion: `Trip 35` leads to the state `StRet` (pc = restored `mepc`, mode = `MPP`, CSRs = `mret_hw h'`) with `h' = hs_mscratch (hs_mepc h0 (land z128 (-4))) ctx`, `sp` = word at `ctx+8`, and every `xr` = word at `ctx+4r`. Only axiom: `functional_extensionality_dep`.

Pitfall: this environment's `lia` does not handle `/`; use `Z.div_mod_to_equations; lia`. Assumptions `u32 x` (conjunctions) must be unfolded and destructed before `lia`.

**Remaining**: J4.4, the composition entry → compiled kernel → exit (`compiler_correct`), which requires linking `Trip`/`St` to bedrock2's separation logic.

## 9. J4.4: composition with the compiled kernel (2026-10-19, night)

**Underlying difficulty.** `compiler_correct` gives a conclusion of *introduction* type (`runsTo`: every execution of the kernel is safe and reaches `Pk`), whereas the stubs are proved in *elimination* form (if the execution is safe, then the state is such). Combining them requires a notion of reachability on the privileged platform and two bridge lemmas.

**Done** (`KernelRT.v`, reworked `KernelTrip.v`, `KernelRoundtrip.v`):
- `RT s post` = bedrock2's `runsTo` on the privileged platform; `RT_step_inv` (a step is safe if `post` is false), `RT_embed` (a bedrock2 `runsTo` gives an `RT`, permissive PMP; for the kernel, `RT_after_base` of `KernelRT2.v` is used, without an assumption on the PMP);
- `interpret_priv_and` / `mcomp_sat_priv_and`: the conjunction of two safeties without a trap is a safety;
- `RT_after_embed`: if the kernel reaches `Pk` and the continuation is safe until `PostU` (non-Machine mode), then the continuation is safe from every `Pk` state reached;
- `Trip n P Q` is now stated on `RT`: from `P`, if every execution is safe and reaches `Post` (never in Machine mode), then n steps later we are in `Q` and the continuation is still safe. The old form (on `runs`) is called `TripE`; `Trip_of_E` goes from one to the other. `trap_entry_correct`, `trap_exit_correct` are unchanged in their statement and hold for the new form;
- `kernel_then_exit`: if `runsTo b1 Pk` (the kernel), if every `Pk` state is a valid entry of `trap_exit`, if `RT s1 PostU` (global safety assumption), then every execution reaches a return state of the kernel from which, 35 steps later, the exit state exists with the properties of `trap_exit_correct` and the continuation remains safe. Only axiom: `functional_extensionality_dep`.

**Pitfall.** A conclusion `RT s0 Post` would be introduction, hence impossible to derive from assumptions in elimination form: the theorems conclude “∃ exit state, and the continuation remains safe”.

**Remaining for J5**: instantiate `Hk` with `compiler_correct` for the real kernel (bedrock2's `runsTo` is identified with that of `RT_embed` by `exact`), and link `Hpk` to the compiler's `machine_ok` (separation logic).
