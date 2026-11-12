# The official Sail model in Rocq: scoping and first step

[Français](spec-sail-preuve-cadrage.md) · **English**

2026-11-10, branch `sail-preuve`. Gap addressed: **T1/T2** of [tcb.en.md](tcb.en.md). The specification used by the
theorems was only cross-checked against the official Sail model by tests ([spec-sail.en.md](spec-sail.en.md)); this
work compares it with the model by proof. First step done: the RV32IM computational instructions (§3).

## 1. The routes

Facts collected on 2026-11-10 on the work machine (WSL2, Ubuntu 24.04).

| Route | Available here | What it would prove | What would stay assumed |
|---|---|---|---|
| **(a) Rocq output of Sail** (`sail --rocq`) and an equivalence proof inside Rocq | Yes. sail-riscv 0.16 has a `build_rocq_rv32d` target; it requires Sail 0.20.3 (`cmake/sail_required_version.txt`), installable with opam (switch `sail`, OCaml 4.14.2) together with `rocq-sail-stdpp` 0.20.3, stdpp 1.13.0, Rocq 9.2.0, the version pinned in `env/versions.env` | For each covered instruction, for any register values: the execution of the Sail model and that of `exec_free` (the theorems' specification) give the same destination register value, and change nothing else | The Sail → Rocq translator; `riscv_extras.v` (hand-written functions, read and not assumed, §3); stdpp; that the Sail model is the ISA; everything the step does not cover |
| **(b) SMT solver** (Sail → SMT, isla) | Partly. `sail_smt_backend` 0.20.3 is installed but only checks properties written in Sail (`$property`); isla is not in opam and there is no Rust toolchain (`cargo` missing); z3 4.8.12 is there | A per-instruction equivalence over all operands, but between two SMT formulas | A translator from the Rocq specification to SMT, to be written and outside the kernel: it would add to the trusted base what (a) avoids. Not attempted |
| **(c) Exhaustive cross-check per class** | Yes | Two-register 32-bit operations have 2^64 inputs: exhaustiveness is out of reach; a grid of boundary values adds to the 1,000 random programs without proving anything more | Everything outside the grid |

**Choice: (a).** Both specifications and the proof live in the same kernel (T1 unchanged), with no intermediate
translator added.

Obstacles met, removed in [`patches/sail-riscv/0001-sortie-rocq.patch`](../patches/sail-riscv/0001-sortie-rocq.patch)
and [`scripts/sail-rocq-fix.py`](../scripts/sail-rocq-fix.py): the official Rocq target of 0.16 fails with Sail
0.20.3, in order of appearance.
- Two bookkeeping registers of type `option((index, enumeration))` (`written_event_index` of the HPM counters,
  `written_trigger_index` of Sdtrig): "Unsupported register type". Replaced by two registers of simple types.
  This split adds a guard `0 <= idx < num_triggers` to `update_triggers` (Sdtrig): the model behaves differently for
  an out-of-range index, in an extension absent from the core configuration. No computational instruction is
  touched.
- `tdiv_int` and `tmod_int` missing from `rocq-sail-stdpp`: the model declares them `rocq: "Z.quot"` / `"Z.rem"`, a
  key that Sail 0.20.3 ignores. Defined in `riscv_extras.v`.
- Four `autocast`s without a resolved implicit argument (`least_significant_one`, etc.); the global `let`
  `trig_reset_val`, monadic because it depends on the configuration (turned into a `Parameter`); the function
  `run_hart_active` (full step, triggers) that this output does not type: the output is cut just before it.
  None of them takes part in the instructions of §3 (`Print Assumptions`: no axiom of the model).

Output: a 106,507-line `rv32d.v` (the end of the model being cut), compiled in about 4 minutes.

## 2. Method

- [`SailRun.v`](../proofs/sail/SailRun.v): interpreter of Sail's free monad over a state of all the registers of
  the model (read, write). Any other effect (memory, failure) makes the interpreter fail: a theorem about `run`
  therefore also establishes that the instruction has no other effect.
- The model is generated with the core's configuration (`scripts/sail-config.py`: I, M, Zicsr, Zifencei, M and U
  modes, as for the simulator of [spec-sail.en.md](spec-sail.en.md)): absent extensions are constants of the model
  equal to false.
- [`SailExec.v`](../proofs/sail/SailExec.v): `run (execute_X …)` computed for each family; the model's `execute`
  dispatcher sends each constructor to its clause.
- [`SailSpec.v`](../proofs/sail/SailSpec.v): `exec_free (Execute.execute …)` computed for the same instructions.
  Each lemma is proved by conversion with the riscv-coq text: a wrong transcription does not compile.
- [`SailArith.v`](../proofs/sail/SailArith.v), [`SailArithMD.v`](../proofs/sail/SailArithMD.v): bridges between the
  stdpp bit vectors (Sail) and `Zmod (2^32)` (riscv-coq), operation by operation; corner cases of division and
  remainder included (`-2^31 / -1`, division by 0).
- [`SailEquiv.v`](../proofs/sail/SailEquiv.v): state relation `rel` (same values of `x1`..`x31` and of the pc) and
  seven `equiv_*` theorems.

## 3. What the first step proves

For every Sail state `st` and privileged-platform state `s` with `rel st s`, and every value of the instruction
fields: `run (execute_X …) st` succeeds (`RETIRE_SUCCESS`), `exec_free` returns a normal outcome, and the final
states are still related. Each instruction writes its destination register only.

| Theorem | Instructions |
|---|---|
| `equiv_RTYPE` | ADD, SUB, SLL, SLT, SLTU, XOR, SRL, SRA, OR, AND |
| `equiv_ITYPE` | ADDI, SLTI, SLTIU, XORI, ORI, ANDI (12-bit immediate read as signed) |
| `equiv_SHIFTIOP` | SLLI, SRLI, SRAI, for a 6-bit field below 32 |
| `equiv_UTYPE` | LUI, AUIPC |
| `equiv_MUL` | MUL, MULH, MULHSU, MULHU |
| `equiv_DIV`, `equiv_REM` | DIV, DIVU, REM, REMU |

Axiom: `functional_extensionality_dep`, the one of `exec_free` ([spec-executable.en.md](spec-executable.en.md)).
`Print Assumptions` of the seven theorems prints it.

**Counter-check.** `scripts/sail-proof.sh` falsifies the Rocq output of the model (the ADD case of
`execute_RTYPE` computes a subtraction) and checks that `SailExec.v` rejects it;
[`SailMutant.v`](../proofs/sail/SailMutant.v) refutes, at the level of the statement, a specification where ADD
subtracts and one where SLT compares unsigned.

**Reproduce** (bedrock2 dependencies built, opam switch `sail`):

```bash
scripts/sail-proof.sh
```

## 4. What the first step does not cover

- **Decoding**: the link between a 32-bit word and the instruction (`decode` of riscv-coq, `encdec` of Sail); the
  `spec_*` functions of `SailEquiv.v` say which riscv-coq instruction corresponds to which Sail instruction (same
  registers, same signed integer immediate), the decoder playing no part.
- Instructions with effects other than registers: jumps and branches, loads and stores, `fence`, CSRs and privileged
  instructions (`ecall`, `mret`, `wfi`…), traps, PMP, instruction fetch, interrupts, and the full step (`step`,
  outside the compiled output).
- Effects other than register reads and writes: the interpreter refuses them, it does not model them.
- The width of the shift field: riscv-coq takes the whole 6-bit field, Sail only its low five bits; equivalence is
  claimed only for a field below 32, which the riscv-coq decoder also enforces (`shamtHiTest` in `Decode.v`, read,
  not proved here).
- The faithfulness of Sail to the ISA and that of the Sail → Rocq translator (route (a)), and `riscv_extras.v`:
  shifts (`shiftl`, `shiftr`, `arith_shiftr`) are defined by hand there; the bridges unfold them and compare them
  to `Zmod`.

## 4 bis. Decoding: attempt and measured obstacle

Sail's decoder (`encdec_backwards`) is a cascade of about 700 guards tested in order, some of them monadic
(`currentlyEnabled`). What is done and checked:
- [`SailBits.v`](../proofs/sail/SailBits.v), [`SailBitsZ.v`](../proofs/sail/SailBitsZ.v): a word is known through a
  mask and a value; a guard `eq_vec (subrange_vec_dec w hi lo) K` (Sail) or `Z.eqb (bitSlice inst lo hi) K`
  (riscv-coq) is decided false if a known bit contradicts `K`, true if all its bits are known and equal.
- [`SailDecode.v`](../proofs/sail/SailDecode.v): skipping a clause (`skip_block`), taking a clause (`take_block`),
  absent extensions reduced to `returnM false`, `encdec_reg_backwards x = returnM (Regidx x)`.
- With these tools, walking the cascade for a SUB word (words known by `0xFE00707F`/`0x40000033`) reaches the
  wanted clause in a few seconds. On eleven classes examined (ADD, SUB, SLL, SLT, SRL, MUL, ADDI, ORI, SLLI, LUI,
  AUIPC), two overlaps: the `NTL` pseudo-instruction (`add x0, x0, x2..x5`) over ADD and Zicbop's `PREFETCH`
  (`ori` with `rd = x0`) over ORI. They decode as something other than ADD or ORI only if Zihintntl or Zicbop is
  present; the core's configuration excludes them, Sail's default configuration does not.

**Measurements.** The complete SUB case (cascade walk, clause taking, `Qed`) compiles in 94 s and 2.7 GB. A first
attempt had failed (unresolved existential variable in `take_block`), then compilations were silently killed when
other compilations of the repository saturated the machine's 12 GB: the proof term size is not the problem. On the
riscv-coq side, the 29 lemmas `rdec_*` (`SailDecodeZLemmas.v`, generated by `scripts/sail-gen-decode-z.py`) are
verified: for any integer known by a mask and a value, `decode RV32IM` returns the expected instruction (13 min).
On the Sail side, `scripts/sail-gen-decode.py` generates the 29 lemmas `dec_*` and `scripts/sail-gen-full.py` the
29 theorems chaining decoding, execution and `rel`; they have not been compiled (machine memory taken by other
compilations) and are not in the repository. The field bridges (`SailDecodeBridge.v`) are verified.

## 5. What remains

Costs in working days, same method.

| Remaining | Estimate |
|---|---|
| RV32IM decoding (32-bit word ↔ instruction, per encoding class) | 1 to 2 weeks |
| Jumps and branches, with the misaligned-target trap (extends the Sail state to `mtvec`, `mepc`, `mcause`, 64-bit `mstatus`…) | 1 to 2 weeks |
| Loads and stores (`MemRead`/`MemWrite` effects, Sail's memory map and PMA against `MinimalMMIO`) | 2 to 3 weeks |
| Zicsr, privileged instructions, traps and PMP (Sail's CSR read/write functions, field legalisation) | 4 to 8 weeks |
| Full step: fetch, interrupts (the `step` of the Rocq output has to be made typable) | 2 to 3 weeks |

In all: about three months. The useful stopping point is decoding (complete RV32IM, without memory accesses and
CSRs), which makes step 1 applicable to a 32-bit word.
