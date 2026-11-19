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

**Decoding then execution.** For each of the 29 instructions, `SailFull_<X>.v` proves `full_<X>`: for any 32-bit word
`w` whose fixed bits are those of the instruction (a mask and a value) and any related states, `encdec_backwards`
then `execute` (Sail model) and `decode RV32IM` then `exec_free` (specification) succeed and leave related states;
the M instructions assume `misa` has the core's value. Sail's decoding is proved by `SailDec_<X>.v` (`dec_<X>`:
`encdec_backwards w` returns the instruction and does not change the state), riscv-coq's by `SailDecodeZLemmas.v`
(`rdec_<X>`), the field bridges by `SailDecodeBridge.v`. The files `SailDec_*.v` and `SailFull_*.v` are generated by
`scripts/sail-gen-decode.py` and `scripts/sail-gen-full.py`; `sail-proof.sh` checks that the repository holds exactly
their output. `Print Assumptions` of the `full_*`: the 68 uninterpreted functions of the model (`rv32d.*`, exact list in `proofs/sail/axiomes-modele.txt` compared by `sail-proof.sh`: floating
point, memory), which the other branches of `execute` mention without the proof using them, and
`functional_extensionality_dep`. The `NTL` (Zihintntl) and `PREFETCH` (Zicbop) clauses, which overlap ADD and ORI,
are discarded because those extensions are absent from the core's configuration.

**Counter-check.** `scripts/sail-proof.sh` falsifies the Rocq output of the model (the ADD case of
`execute_RTYPE` computes a subtraction) and checks that `SailExec.v` rejects it;
[`SailMutant.v`](../proofs/sail/SailMutant.v) refutes, at the level of the statement, a specification where ADD
subtracts and one where SLT compares unsigned.

**Reproduce** (bedrock2 dependencies built, opam switch `sail`):

```bash
scripts/sail-proof.sh
```

**Single-pass replay in a fresh clone.** `scripts/sail-replay-neuf.sh SOURCE REV BED CACHE OUTPUT [JOBS]` clones the head to replay into a new directory
(no `.vo` and no proof log), takes from the cache of an earlier replay only steps 1 to 3 of `sail-proof.sh` (Sail sources, Rocq output, libraries,
compiled model), then runs `scripts/sail-proof.sh` once with `JOBS=N`: the modules are built in parallel by `scripts/sail-pbuild.py` within that same
invocation (`ulimit -c 0`, at most 10 GB virtual per module), then the checks run. The last line of the journal `OUTPUT/replay.log` is `EXIT=<code> elapsed=<s>`.
This replay, not one completed over several resumptions, is the one that counts for the review. Run once on head 98e5f55 (§5 quinquies).

**Memory.** `SailInvMsCsr.v` exceeded 10 GB resident ("out of memory" at 12 GB virtual): `wr_ms_keep` unfolded five nested `PrivRegs` writers over twenty-one fields with `cbv`/`cbn`, and `repeat split` tested each equality by conversion. The writers' projections are now generated lemmas (`SailMsFields.v`, base `msk`, `scripts/sail-gen-ms-fields.py`): the file compiles in 5 s and 0.6 GB. The pc2 replays of the evening (2026-11-17) that included it therefore failed on this file; earlier full replays had compiled it without a memory cap (peak not recorded). The evening's parallel prebuilds omitted the `SailDec_*` and `SailFull_*` modules (script loops) and prove nothing about them. Rule: `ulimit -c 0` before any compilation (a core dump of a Rocq killed for lack of memory takes several GB in `Temp\wsl-crashes`); `sail-proof.sh` does it.

## 4. What the first step does not cover

- **Decoding** of other words: illegal instructions, compressed words, absent extensions, other encodings. It is
  proved only for the 29 computational instructions, on words whose fixed bits are those of the instruction.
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

## 4 bis. Decoding: method and measurements

Sail's decoder (`encdec_backwards`) is a cascade of about 700 guards tested in order, some of them monadic
(`currentlyEnabled`).
- [`SailBits.v`](../proofs/sail/SailBits.v), [`SailBitsZ.v`](../proofs/sail/SailBitsZ.v): a word is known through a
  mask and a value; a guard `eq_vec (subrange_vec_dec w hi lo) K` (Sail) or `Z.eqb (bitSlice inst lo hi) K`
  (riscv-coq) is decided false if a known bit contradicts `K`, true if all its bits are known and equal.
- [`SailDecode.v`](../proofs/sail/SailDecode.v): skipping a clause (`skip_block`), taking a clause (`take_block`),
  absent extensions reduced to `returnM false`, `encdec_reg_backwards x = returnM (Regidx x)`. Three cases need their
  own treatment: the `NTL` and `PREFETCH` clauses (guards undecided when the registers are unknown, value `None`
  because the extension is absent), the activation of M and the multiplication operation, bit 25 of the shift field
  (guard of SLLI, SRLI, SRAI on RV32).
- Two real overlaps: the `NTL` pseudo-instruction (`add x0, x0, x2..x5`) over ADD and Zicbop's `PREFETCH` (`ori` with
  `rd = x0`) over ORI. They decode as something other than ADD or ORI only if Zihintntl or Zicbop is present; the
  core's configuration excludes them, Sail's default configuration does not.

**Measurements.** A lemma `dec_<X>` compiles in 2 to 5 minutes depending on machine load (cascade of 20 to 40 guards,
2.7 GB), the 29 in a little over an hour, one file per instruction; the 29 `full_<X>` in a few seconds each. The
riscv-coq lemmas `rdec_*`: 13 minutes in all. Two false leads had suggested a prohibitive proof-term size: an
unresolved existential variable in `take_block`, then compilations silently killed when other compilations of the
repository saturated the machine's 12 GB. A single file of 29 lemmas does not finish in a reasonable time (over 90
minutes): hence one file per instruction.

## 4 ter. The two hypotheses of the jumps

- **Target aligned on 4 bytes.** This is the exact no-trap condition: the Sail model raises an exception if bit 1 of
  the target is set (C extension absent) and asserts that bit 0 is zero; the specification raises an exception if
  `remu target 4 ≠ 0`. The theorems describe the no-trap case; trap entry (`mepc`, `mcause`, `mtval`, `mstatus`,
  `pc ← mtvec`) is compared in neither direction. Lifting it needs the CSR state in the relation and Sail's trap
  functions (the "traps and privileged" family of §5).
- **`snpc = spc + 4`.** The fetch sets the next pc to the pc plus 4 before execution; the relation `rel2` does not
  guarantee it. Proving it needs the full step (the `step` of the Rocq output, not typable, §5).

## 4 quater. Loads and stores: what the path goes through

Measured in the Rocq output on 2026-11-13. `execute_LOAD` calls `vmem_read`, which goes through:
`get_transformed_data_addr` (14 lines), `vmem_read_addr` (114), `translateAddr` (101: effective privilege, MPRV, `satp`),
`checked_mem_read` (80, with an `untilMT` loop for misaligned accesses and `split_misaligned`),
`check_pma_with_pmp_priority` (PMA over the region list, then PMP) and `pmpCheck` (67, walk over the 16 entries).
The interpreter `run` currently refuses `MemRead` and `MemWrite`: it needs a byte memory and to handle these effects,
then, on the specification side, `pmp_gate` and `MinimalMMIO` (RAM and ten MMIO registers) must be compared. Minimal
hypotheses considered for a first target (`LW`/`SW`): M mode, `satp` in `Bare`, no active PMP entry, aligned address in
RAM. This path is started function by function; the 2 to 3 week estimate of §5 stands.

Lemmas done (one per Sail function traversed, `SailMemPmp.v`, no axiom):
- `runG_foreach_pure`: a `foreach_ZM_up'` loop whose every turn returns the same value without changing the state
  changes nothing (the sixteen-turn loop of `pmpCheck` is a case).
- `run_pmpMatchAddr_off`: if the entry's `A` field is `OFF`, `pmpMatchAddr` returns `PMP_NoMatch`, state unchanged.
- `run_pmpReadAddrReg`: reading a PMP address register (granularity 0 of the core configuration).
- `run_pmpCheck_off`: **exact restrictions**: privilege `Machine`; entries 0 to 15 of `pmpcfg_n` have their `A` field
  at `OFF` (no active entry); conclusion: `None` (access allowed), state unchanged. The user case, active entries and
  locked entries are not handled.

- `SailRegTac.v` (tactics `rd`, `rdb`, `wr`, `wrb`, `rsteps`, `ifc`, tests in `SailRegTacTest.v`): reading and writing an
  arbitrary register in `run`, including under the model's `M (mword n)` ascription (rewriting by a lemma fails,
  `change` succeeds).
- `run_translateAddr_M` (`SailMemTrans.v`): **exact restrictions**: `Load Data` access, `Machine` privilege; no
  hypothesis on the state; conclusion: physical address = virtual address extended to 34 bits, attribute `PBMT_PMA`,
  state unchanged. Intermediates: `run_svukte_M` (`is_svukte_qualified` false, after `run_senvcfg_ok`), `run_tvs_M`.
  The `Store Data` case follows the same proof and is not yet stated.
- `run_mag_aligned`, `run_pmaCheck_load` (`SailMemPma.v`, no axiom): **exact restrictions**: `Load Data`, page attribute
  `PBMT_PMA`, non-reserved access, address aligned on the width, region found by `matching_pma_region` in `pma_regions`
  and readable; conclusion: access information `CannotSplit`, granule 0, state unchanged. The content of `pma_regions`
  for the core configuration (RAM) remains to be linked.
- `run_within_mmio_readable_none` (`SailMemRead.v`, no axiom): **exact restriction**: `st htif_tohost_base = None`;
  conclusion: `within_mmio_readable` returns false (the core has neither CLINT nor SIG), state unchanged.
- `SailRunMem.v` (no axiom): the interpreter `runm`, which adds the `MemRead` effect to `runG` (byte memory,
  little-endian value); `runG_to_runm` lifts every lemma already proved. `MemWrite` always succeeds (answer `inl (Some true)`) and updates the memory (`memwrite`, little-endian); other effects are refused.
  **`runm` is an interpretation choice** for `MemRead` (flat memory, reads always succeed), not a property of the model: in
  the Rocq output the answer is left to the environment. The first target (LW, M mode, `MPRV` = 0, no active PMP) is not
  the real system case (U mode, active PMP).
- `SailBytes.v` (`uint_update_sub`, `uint_from_bytes4`) and `SailMemRam.v` (`runm_read_ram4_uint`, no axiom):
  **exact restrictions**: `read_ram Read_plain (Load Data)`, width 4 bytes; conclusion: read succeeds, state unchanged,
  value = little-endian word of the four memory bytes at the address.
- `SailMemChecked.v` (`runm_checked_mem_read4`, no axiom): **exact restrictions**: `checked_mem_read (Load Data)
  PBMT_PMA Machine paddr 4 false false false false`; all sixteen `pmpcfg` with A = OFF; readable PMA region covering
  `paddr` over four bytes; `paddr` four-byte aligned; `htif_tohost_base = None`. Conclusion: read succeeds, state
  unchanged, `Ok (autocast data, default_meta)` with `uint data` = little-endian word of the four bytes at `paddr`.
- `SailMemWrite.v` (`uint_to_bytes4`, `runm_write_ram4`, no axiom): **exact restrictions**: `write_ram Write_plain (Store Data)`, 4 bytes; conclusion: success, registers unchanged, the memory receives the four bytes of `data` little-endian (`memwrite`). First link of the SW write path.
- `SailMemTransS.v` (`run_translateAddr_MS`, only model axiom: `plat_term_write`, as `run_translateAddr_M`), `SailMemPmaS.v` (`run_pmaCheck_store`, `run_within_mmio_writable_none`, no axiom) and `SailMemCheckedW.v` (`runm_checked_mem_write4`, `runm_mem_write_ea4`, `runm_mem_write_value4`, only model axiom: `plat_term_write`): **exact restrictions**: `Store Data`, Machine, `PBMT_PMA`, 4 aligned bytes, all sixteen `pmpcfg` with A = OFF, writable PMA region, `htif_tohost_base = None`; conclusion: success, `Ok true` / `Ok tt`, registers unchanged, the memory receives the four bytes little-endian (`memwrite`).
- `SailDec_LW.v`, `SailDec_SW.v` (`dec_LW`, `dec_SW`, generated by `sail-gen-decode.py --mem`, no axiom): for every word known by (mask `0x707F`, value `0x2003` / `0x2023`), `encdec_backwards` returns `LOAD (imm, rs1, rd, false, 4)` / `STORE (imm, rs2, rs1, 4)` (fields = slices of the word) without changing the state. The six other accesses (`SailDec_LB/LH/LBU/LHU/SB/SH.v`) and `SailDecodeZMem.v` (`rdec_*`) do the same for the specification's decoding; `SailFullMem.v` (`full_LB … full_SW`, generated by `sail-gen-full-mem.py`) chains decoding and execution of the eight accesses, with the hypotheses of the `equiv_*`.
- `SailSpecMem.v` (`exec_loadw`, no axiom): specification side, if `pmp_gate Execute` accepts the 4-byte address and `load_bytes 4` returns `v`, the free execution "read rs1, translate, load a word, write rd" is normal, with `rd := g v`, memory, CSRs and mode unchanged (only the metrics change). Specification brick of LW's equivalence; the memory relation (`runm` ↔ specification memory), `exec_storew` and the `equiv_LW`/`equiv_SW` theorems remain to be done.
- `SailMemRam1.v` (`uint_from_bytes1`, `runm_read_ram1_uint`, no axiom): like `runm_read_ram4_uint` for one byte (LB/LBU); the other widths (2 bytes, stores) remain to be done.
- `SailMemRam2.v` (`bytes2_z`, `uint_from_bytes2`, `runm_read_ram2_uint`, no axiom): like `runm_read_ram4_uint` for two bytes (LH/LHU).
- `SailMemChecked1.v`, `SailMemChecked2.v` (`runm_checked_mem_read1`, `runm_checked_mem_read2`, no logical axiom): `runm_checked_mem_read4` for one and two bytes (same hypotheses, address aligned on the width); files obtained from the 4-byte lemma by substituting the width.
- `SailMemAccess1.v`, `SailMemAccess2.v` (`runm_vmem_read1`, `runm_vmem_read2` and the chain leading to them, only model axiom: `plat_term_write`): the `SailMemAccess.v` chain for one and two bytes (same hypotheses, address aligned on the width); for LB/LBU/LH/LHU only `execute_LOAD` (sign or zero extension) and the equivalence remain.
- `SailMemLoad1.v`, `SailMemLoad2.v` (`runm_execute_LOAD1`, `runm_execute_LOAD2`, only model axiom: `plat_term_write`): `execute_LOAD imm rs1 rd u n` for n = 1, 2 (LB/LBU, LH/LHU) succeeds in `runm`, memory unchanged, `rd := extend_value u data`; same hypotheses as `runm_vmem_read1/2`. Remaining: specification side (`loadByte`, `loadHalf`), value relation (`int8ToReg`, `int16ToReg`, …) and the equivalences.
- `SailSpecMem1.v`, `SailSpecMem2.v` (`exec_load1`, `exec_load2`, no axiom) and `SailEquivLoad1.v`, `SailEquivLoad2.v` (`equiv_LOAD1`, `equiv_LOAD2`, then **`equiv_LB`, `equiv_LBU`, `equiv_LH`, `equiv_LHU`**; axioms: `functional_extensionality_dep` and the model functions `plat_term_write`, `load_reservation`): execution equivalence of LB/LBU/LH/LHU between `runm (execute_LOAD imm rs1 rd u n)` and `exec_free (Execute.execute (Lb/Lbu/Lh/Lhu …))`, with `rel` and `mrel`, under the same narrow restrictions as LW (M mode, `MPRV` = 0, inactive PMP, address aligned on the width, readable PMA, `htif_tohost_base = None`); sign and zero extensions proved (`ext_signed1/2`, `ext_unsigned1/2`). Decoding of these four instructions not done yet.
- `SailMemWrite1.v`, `SailMemWrite2.v`, `SailMemCheckedW1.v`, `SailMemCheckedW2.v`, `SailMemAccessW1.v`, `SailMemAccessW2.v` (writes of one and two bytes: `runm_write_ram1/2`, `runm_checked_mem_write1/2`, `runm_mem_write_ea/value1/2`, `runm_vmem_write*1/2`, **`runm_execute_STORE1`, `runm_execute_STORE2`**; axioms: `plat_term_write`, `match_reservation`), `SailSpecStore1.v`, `SailSpecStore2.v` (`exec_storeb`, `exec_storeh`, no axiom), `SailMemRelW.v` (`mrel_store1`, `mrel_store2`, no axiom) and `SailEquivStore1.v`, `SailEquivStore2.v` (**`equiv_SB`, `equiv_SH`**; axioms: `functional_extensionality_dep`, `plat_term_write`, `match_reservation`): execution equivalence of SB/SH under the same narrow restrictions as SW (M mode, `MPRV` = 0, inactive PMP, address aligned on the width, writable PMA, `htif_tohost_base = None`); the byte written is `uint rs2 mod 2^(8n)` on both sides. Decoding of these two instructions not done yet.
- `SailMemPmpX.v` (`runX`, `runX_bind`, `runX_try_catch`, `runX_foreach_early`, `runG_catch_early_return_early`, no axiom) and `SailMemPmpTor.v` (`pmp_body`, `runX_pmp_body_nomatch/partial/match`, **`pmpCheck_first`**, no axiom): first step of lifting the "sixteen `pmpcfg` at A = OFF" restriction. `runX` reads a Sail computation with early returns; `pmpCheck_first`: if the entries of index < k do not match and entry k exits by early return `r`, then `run (pmpCheck addr width access priv) st = Some (r, st)`.
- `SailMemPmpTorM.v` (no axiom): `run_pmpMatchAddr_tor` (A = 01: `pmpMatchAddr` is pure and returns `pmp_tor_match`, grain 0), `pmp_tor_match_match` (whole access inside `[4·prev, 4·entry)`: `PMP_Match`) and `pmp_tor_match_no` (access outside the interval: `PMP_NoMatch`).
- `SailMemPmpTorC.v` (no axiom): **`pmpCheck_tor_allow`** (any privilege, U included: entries < k with A = OFF, entry k with A = TOR whose interval contains the access and whose R or W bit is 1 ⇒ `pmpCheck` returns `None`, state unchanged; entries > k arbitrary), `run_pmpCheckRWX_load/store`.
- `SailMemPmpSys.v` (no axiom): **`pmpCheck_tor13_allow`**, a single statement for the system configuration (entries 0 and 2 OFF, entries 1 and 3 TOR, 4 to 15 arbitrary, any privilege): the access is accepted if it lies in entry 1's interval, or outside it and inside entry 3's, with the R / W bit of the covering entry; `pmpCheck_tor_skip` (a TOR entry that does not cover the access has no effect). It does not apply as is to the system settings: the consumer's entry 0 is TOR. The instantiation to the two processes goes through `pmpCheck_user_of_pmp_ok` (`SailPmpSys2.v`).
- `SailFence.v` (axiom: `functional_extensionality_dep`): **`equiv_FENCE`, `equiv_FENCE_TSO`, `equiv_FENCEI`** (see §5 bis). `SailDecFence.v` (no axiom): `dec_FENCE`, `dec_FENCE_TSO`, `dec_FENCEI` (proofs take about ten minutes). `SailFullFence.v` (axioms: those of `SailFullMem`): **`full_FENCE`, `full_FENCE_TSO`, `full_FENCEI`**. `SailPmpSys2.v` (no axiom): **instantiation to the two processes** of `pmpCheck_user_of_pmp_ok` (settings of docs/c4-isolation-memoire.md): producer `cfgP0` = 0x0B000D00, `pmpaddr0..3` = 0x800, 0xC00, 0x1000, 0x1800; consumer `cfgP1` = 0x0B000D08, `pmpaddr0..3` = 0xC00, 0x1000, 0x1800, 0x4004C00. Specification side: `p0_data`, `p0_code`, `p1_data`, `p1_code` (`pmp_ok` accepts every load of the process's code window and every load or store of its data window). Sail side: `sail_p0_data`, `sail_p0_code`, `sail_p1_data`, `sail_p1_code` (`pmpCheck` accepts, under the setting's `pmp_csr_rel`); `cfgP0_legal`, `cfgP1_legal` (high bit of the A field zero). Denials (store into code, access outside the window) are not treated; the setting's `pmp_csr_rel` remains a hypothesis on Sail's state, not proved as a consequence of the kernel's execution.
- `SailPmpRel.v`, `SailPmpRel2.v` (no axiom): **PMP CSR relation**. `pmp_csr_rel st cfg0 a0 a1 a2 a3`: entries 0 to 3 of Sail's `pmpcfg_n` / `pmpaddr_n` have the values of `PmpSpec.pmp_cfg` / `pmp_addr` and the high bit of the A field is zero (WARL mask, decision P1); entries 4 to 15 are arbitrary. **`pmpCheck_user_of_pmp_ok`**: under this relation, if `PmpSpec.pmp_ok … User at_ addr sz` is true for a load or a store of `sz` bytes (0 < sz < 2^32), `pmpCheck (Physaddr a) sz access User` returns `None`, state unchanged: the two PMPs agree on a permitted access (denial is not treated).
- `SailMemUser.v` (no axiom): `run_hartSupports_S`, `run_ce_S`, **`run_satp_mode_any`**: the compiled model does not implement the S extension (`hartSupports Ext_S` = false), so `satp_mode p` returns `Bare` for every privilege, with no assumption on `satp` or `misa`.
- `SailMemUserA.v` (axioms: only `rv32d.plat_term_write`, cited by the `translateAddr` statements): U mode without MMU: `run_translateAddr_U` / `run_translateAddr_US` (load / store: virtual address extended to 34 bits, `PBMT_PMA`, state unchanged), `run_svukte_U`, `run_is_vmem_active_P` and `run_transform_P` (any non-virtual privilege). Remaining: the access chain (`check_pma_with_pmp_priority`, `mem_read`/`mem_write`, `execute_LOAD/STORE`) under this hypothesis, and the link with the specification's `pmp_gate`.
- `SailMemUserL.v`, `SailMemUserL2.v` (axioms: those of `SailMemAccess`, functional extensionality and model functions from `axiomes-modele.txt`): **`runm_execute_LW_U`**, LW load in U mode (current privilege User, `MPRV` = 0, no MMU) under the hypothesis `run (pmpCheck (Physaddr a) 4 (Load Data) User) st = Some (None, st)` instead of the sixteen `pmpcfg` at OFF; layers `runm_checked_mem_read4_U`, `runm_mem_read4_U`, `runm_translate_and_read4_U`, `runm_vmem_read_addr4_U`, `runm_vmem_read_explicit4_U`, `runm_vmem_read4_U`. The U-mode equivalences are `SailEquivMemU.v`, `SailEquivMemU2.v` and `SailEquivMemUn{1,2}.v` (below).
- `SailMemUserW.v` (axioms: those of `SailMemAccessW`): **`runm_execute_SW_U`**, SW store in U mode under `run (pmpCheck (Physaddr a) 4 (Store Data) User) st = Some (None, st)`; **`equiv_SW_U`** in `SailEquivMemU.v`: equivalence of SW in U mode (same conclusions as `equiv_SW`, `pmp_gate` accepted, independent hypotheses). The store layers use the exact goal address: a `_` in place of the address makes unification diverge (`Physaddr (bits_of_physaddr ?p)` against `Physaddr (zero_extend' 34 …)`). Remaining: the relation between Sail's `pmpcfg_n` / `pmpaddr_n` and the specification's CSRs, the other widths in U mode, `MPRV`, misaligned accesses and faults.
- `SailMemUserLd1.v`, `SailMemUserLd2.v`, `SailMemUserSt1.v`, `SailMemUserSt2.v` (generated by `scripts/sail-gen-user-ld.py` and `sail-gen-user-st.py`, axioms: those of `SailMemLoad{1,2}` and `SailMemAccessW{1,2}`): one- and two-byte access chains in U mode, from `checked_mem_read` / `checked_mem_write` to `execute_LOAD` / `execute_STORE` (`runm_execute_LOAD1_U`, `runm_execute_LOAD2_U`, `runm_execute_STORE1_U`, `runm_execute_STORE2_U`), under `pmpCheck … = None`.
- `SailEquivMemU.v` (axioms: those of `equiv_LW`): **`equiv_LW_U`**, **equivalence of LW in U mode**: same conclusions as `equiv_LW`, with Sail's current privilege and the specification machine's mode at User, `MPRV` = 0 and, instead of the sixteen `pmpcfg` at OFF, `run (pmpCheck (Physaddr a) 4 (Load Data) User) st = Some (None, st)` (established by `pmpCheck_tor13_allow` for the system configuration); on the specification side `pmp_gate` accepts: the two hypotheses stay independent, since `rel` does not link the CSRs. The relation between Sail's `pmpcfg_n` / `pmpaddr_n` and the specification's CSRs remains to be written.
- `SailEquivMemU2.v` (axioms: those of `equiv_LW_U`): **`equiv_LW_U2`**, **`equiv_SW_U2`**: LW and SW in U mode with a single PMP hypothesis, the specification's (`pmp_gate` accepted): the hypothesis on Sail's `pmpCheck` is replaced by `pmp_csr_rel` between Sail's entries 0 to 3 and `pmpcfg0` / `pmpaddr0..3` of `mpcsrs`; `pmpCheck_user_of_pmp_ok` yields acceptance on the Sail side. Denial (access fault on both sides) is not treated.
- `SailEquivMemUn1.v`, `SailEquivMemUn2.v` (generated by `scripts/sail-gen-user-eq.py`): **`equiv_LB_U`, `equiv_LBU_U`, `equiv_LH_U`, `equiv_LHU_U`, `equiv_SB_U`, `equiv_SH_U`** and their `_U2` variants (the specification's PMP hypothesis alone, with `pmp_csr_rel`), same restrictions as `equiv_LW_U`.
- `SailFullMemU.v` (generated by `scripts/sail-gen-full-mem-u.py`, axioms: those of `SailFullMem`): **`full_X_U` and `full_X_U2`** for the eight memory accesses (`LB`, `LH`, `LW`, `LBU`, `LHU`, `SB`, `SH`, `SW`): word decoding then execution in U mode, chained, under the hypotheses of `equiv_X_U` / `equiv_X_U2`.
- Scope of `rel` and `mrel` (all memory equivalences): `rel` links registers and pc, not CSRs; Sail's PMP (`pmpcfg_n` at A = OFF) and the specification's `pmp_gate` are two independent hypotheses; coverage is therefore M mode without PMP, not user processes. `mrel` is one-directional (addresses absent from the specification's memory are unconstrained, `runm`'s memory is total): the equivalence is conditional on the specification succeeding.
- `SailMemRel.v` (`mrel`, `load_bytes_mem`, `mrel_store`, no axiom): relation between the byte memory of `runm` and the specification's (the specification's present bytes equal those of `runm`); the value read by `load_bytes` equals `memval_nat` (if `a + n <= 2^32`); the specification's 4-byte store and `memwrite` preserve the relation.
- `SailEquivMem.v` (`equiv_LW`, `lw_value`; axioms: `functional_extensionality_dep` and the model functions `plat_term_write`, `load_reservation`): **LW equivalence** between `runm (execute_LOAD imm rs1 rd false 4)` and `exec_free (Execute.execute (Lw rd rs1 imm))`, with `rel` and `mrel`: under the restrictions of `runm_execute_LW` (M mode, `MPRV` = 0, aligned, PMP inactive, readable PMA, `htif_tohost_base = None`) and, on the specification side, `pmp_gate` accepted and `load_Z` defined (bytes present), both executions succeed, the final states are related and the specification's memory is unchanged. No U mode, no active PMP, no misaligned access. Decoding is `dec_LW`.
- `SailEquivMem.v` (`equiv_SW`, same axioms): **SW equivalence**: under the restrictions of `runm_execute_SW` and, on the specification side, `pmp_gate` accepted and `store_bytes 4` returning `m2` (via `exec_storew`, `SailSpecMem.v`), both executions succeed, `rel` is preserved and `runm`'s memory (`memwrite`) stays related (`mrel`) to `m2`. What blocked `exec_storew`: `cbv` on the monadic term did not terminate with `regToInt32` unfolded in the stored value; the value is now an abstract function `h`, instantiated afterwards.
- `SailMemAccessW.v` (`runm_execute_SW`, only model axioms: `plat_term_write`, `match_reservation`): **exact restrictions**: SW (`execute_STORE imm rs2 rs1 4`); current privilege Machine, `mstatus.MPRV` = 0; address `rs1 + imm` four-byte aligned; all sixteen `pmpcfg` with A = OFF; writable PMA region covering the physical address; `htif_tohost_base = None`; no CLINT. Conclusion: `RETIRE_SUCCESS`, registers unchanged, the memory receives the four bytes of `rs2` little-endian. No U mode, no active PMP, no misaligned store; `MemWrite` always succeeds (`runm` choice); the link with the specification (`pmp_gate`, U mode) remains to be done.
- `SailMemAccess.v` (`runm_execute_LW`, axioms: only the model functions `plat_term_write` and `load_reservation`,
  checked against `axiomes-modele.txt`): **exact restrictions**: LW (`execute_LOAD imm rs1 rd false 4`); current privilege
  Machine and `mstatus.MPRV` = 0; address `rs1 + imm` four-byte aligned; all sixteen `pmpcfg` with A = OFF; readable PMA
  region covering the physical address; `htif_tohost_base = None`; no CLINT. Conclusion: `RETIRE_SUCCESS`, memory unchanged,
  only `rd` changes, value = little-endian word of the four bytes. No U-mode and no misaligned load; the link with the
  specification (`pmp_gate`, U mode, active PMP) remains to be done. Axioms: the statement cites `translateAddr`, which
  mentions the parameter `rv32d.plat_term_write` (from `axiomes-modele.txt`) without the proof using it.

## 4 quinquies. Memory accesses in U mode: exact restrictions (`equiv_*_U`, `equiv_*_U2`)

`equiv_LW_U`, `equiv_SW_U` (`SailEquivMemU.v`), `equiv_LB_U`, `equiv_LBU_U`, `equiv_LH_U`, `equiv_LHU_U`, `equiv_SB_U`, `equiv_SH_U` (`SailEquivMemUn1.v`, `SailEquivMemUn2.v`) and their `_U2` variants (`SailEquivMemU2.v`, `SailEquivMemUn{1,2}.v`) hold, for the instruction's width (1, 2 or 4 bytes), under all of the following hypotheses, and no others:

- **Sail**: current privilege User; `mstatus.MPRV` = 0 (so effective privilege User); no MMU: the compiled model has no S extension, `satp_mode` returns `Bare` for every privilege; address `rs1 + imm` aligned on four bytes; readable (`LW`) or writable (`SW`) PMA region covering the physical address; `htif_tohost_base = None`; no CLINT; **Sail's PMP accepts the access**: `run (pmpCheck (Physaddr a) 4 access User) st = Some (None, st)` (`_U`) or, for `_U2`, `pmp_csr_rel`.
- **Specification**: machine mode = User; `pmp_gate` accepts the access; `load_Z` (`LW`) or `store_bytes 4` (`SW`) defined.
- **Relation `pmp_csr_rel`** (`_U2`): entries 0 to 3 of Sail's `pmpcfg_n` / `pmpaddr_n` have the values of the specification's `pmpcfg0` / `pmpaddr0..3`, and the high bit of each byte's A field is zero (OFF or TOR only, the specification's WARL mask); Sail's entries 4 to 15 are arbitrary. The system configuration (entries 0 and 2 OFF, entries 1 and 3 TOR) is a special case; `pmpCheck_tor13_allow` (`SailMemPmpSys.v`) treats it on the Sail side alone, without going through the specification.
- **Not proved**: denial (access fault on both sides); `MPRV` = 1; misaligned accesses; that `pmp_csr_rel` is preserved along execution (CSR writes are not covered: `rel` links only registers and pc); any statement about a whole process or the coverage of a process's memory.
- **Axioms**: `functional_extensionality_dep` and model functions from `axiomes-modele.txt` (as for `equiv_LW`).

## 5. Count per family and what remains

State on 2026-11-13. "Equivalence": execution of the Sail model = execution of the specification, states related.
"Decoding": 32-bit word ↔ instruction on both sides, chained to execution (`full_*`).

| Family (instructions) | Equivalence | Decoding | Remaining |
|---|---|---|---|
| Register-register (10), register-immediate (6), immediate shifts (3), `LUI`/`AUIPC` (2): 21 | 21 / 21 | 21 / 21 | — |
| M extension: multiplications (4), divisions (2), remainders (2): 8 | 8 / 8 | 8 / 8 | — |
| Conditional branches (6) | 6 / 6, aligned target (`SailEquivJump.v`) | 6 / 6 (`full_BEQ`…`full_BGEU`, with `rel2` and alignment of the taken branch) | misaligned-target trap |
| `JAL`, `JALR` (2) | 2 / 2, aligned target, with `snpc = spc + 4` (`SailEquivJump2.v`) | 2 / 2 (`full_JAL`, `full_JALR`, same hypotheses) | misaligned-target trap |
| Loads (5), stores (3): 8 | 8 / 8 (`LW`, `LB`, `LBU`, `LH`, `LHU`, `SW`, `SB`, `SH`: `equiv_LW`, `equiv_SW`, `equiv_LB`…`equiv_SH`, under narrow restrictions: M mode, `MPRV` = 0, inactive PMP, aligned address) | 8 / 8 (`full_*`: decoding and execution chained, M mode); in U mode: 8 / 8 for execution equivalence and chained decoding (`equiv_*_U`, `equiv_*_U2`, `full_*_U`, `full_*_U2`, §4 quinquies) | denial (access fault); `MPRV`; misaligned |
| `FENCE`, `FENCE.I` (2) | 2 / 2 (`equiv_FENCE`, `equiv_FENCEI`, `SailFence.v`, under `runB`: a barrier has no effect) | 2 / 2 (`full_FENCE`, `full_FENCEI`, `SailFullFence.v`; `full_FENCE_TSO` for the word 0x8330000F, which Sail decodes as `FENCE_TSO`) | barrier effect not observed |
| `WFI` (1) | 1 / 1, Machine mode (`equiv_WFI`, `SailWfi.v`) | 0 / 1 | S and U modes; wait discrepancy (§5 bis) |
| `MRET` (1) | 1 / 1, Machine mode (`equiv_MRET`, `SailMretEq.v`) | 0 / 1 | U mode (trap); `mst_rel` as input (§5 bis) |
| `ECALL`, `EBREAK` (2) | 2 / 2, Machine and User modes, with the trap entry (`equiv_ECALL`, `equiv_EBREAK`, `SailTrapEq.v`) | 0 / 2 | S mode; `mst_rel`, `mtv_rel` as input (§5 bis) |
| Zicsr (6) | CSR by CSR: `mscratch`, `mtval`, `mepc`, `mcause` (under `okw_cause`), `pmpaddr0..3`, `pmpcfg0` (precondition on the written value), Machine mode | 0 / 6 | `mtvec`, `mie`, `mstatus`, `mip`, counters, read-only CSRs, per-privilege access rights |
| Full step: fetch, interrupts | 0 | — | the `step` of the Rocq output has to be made typable; 2 to 3 weeks |

Total: 37 of 57 instructions with equivalence and chained decoding (the 8 jumps under the hypotheses of §4 ter), plus 2 (`FENCE`, `FENCE.I`, `full_FENCE`, `full_FENCEI` under `runB`), plus 8 (`LW`, `LB`, `LBU`, `LH`, `LHU`, `SW`, `SB`, `SH`) with execution equivalence and chained decoding (`full_*`) in M mode without PMP; all eight also have an execution equivalence in U mode under a PMP that accepts the access (§4 quinquies): 47 of 57 for execution equivalence without CSRs, plus `WFI`, `MRET`, `ECALL` and `EBREAK`: 51 of 57 (31 with no precondition beyond `rel`, 19 under a precondition including `MRET`, `ECALL`, `EBREAK`, `WFI` in M mode only). The 6 Zicsr instructions are closed CSR by CSR (table above); no instruction remains outside Zicsr; the trap of an illegal instruction is covered only for the write of a read-only CSR. The count does not change with U mode: it lifts a restriction on eight instructions already counted. The remainder is estimated at
about two months: jump trap (1 week), loads and stores (2 to 3 weeks),
Zicsr, privileged instructions, traps and PMP (4 to 8 weeks), full step (2 to 3 weeks).


## 5 bis. Remaining instructions: obstacle and order of attack

`FENCE` and `FENCE.I`: execution equivalence (`SailFence.v`) and chained decoding (`SailDecFence.v`, `SailFullFence.v`) proved. `runB` is `run` where the `Barrier` effect leaves the state unchanged, as in the specification (`patches/riscv-coq/0002`: `fence` and `fence.i` are nops). Sail decodes the word 0x8330000F as `FENCE_TSO`; `full_FENCE` excludes it and `full_FENCE_TSO` handles it.

From cheapest to most expensive:

| # | Instructions | Obstacle |
|---|---|---|
| 1 | `WFI` | `execute_WFI` reads only the privilege (and `mstatus.TW` in virtual modes) but returns `Enter_Wait`, not `RETIRE_SUCCESS`: the wait is handled by Sail's step (outside `execute`), to be compared with the specification at step level |
| 2 | `CSRRW`, `CSRRS`, `CSRRC`, `CSRRWI`, `CSRRSI`, `CSRRCI` | `rel` does not relate the CSRs; Sail's CSR read and write functions, field legalisation (WARL), per-privilege access rights; a `csr_rel` relation between model registers and the specification's `pcsrs` |
| 3 | `MRET` | done in Machine mode (`SailMretEq.v`, below) |
| 4 | `ECALL`, `EBREAK` | done in Machine and User modes (`SailTrapEq.v`, below) |

**`MRET` in the framework** (`SailMret.v`, `SailMretBits.v`, `SailMretSpec.v`, `SailMretEq.v`): **`equiv_MRET`**, in Machine privilege on both sides: Sail's `execute_MRET` (`run_MRET_U`, `run_MRET_M`: writes to `mstatus`, the privilege and `nextPC`, everything else unchanged) and the specification's `Mret` (`exec_Mret`) preserve `rel2`, `csr_rel csr_tblA` and `mst_rel` (bits MIE, MPIE, MPP, MPRV of `mstatus` against the fields of `PrivRegs`); the arrival privilege is that of `MPP` on both sides (User or Machine); `mepc` is aligned by `align_pc` on the Sail side and by `set_mepc` on the specification side. Hypotheses: `mst_rel`, `MPP` in {0, 3}, bit `MPV` (39) of `mstatus` zero (no H extension), `misa` equal to `misa_coeur` (0x40101100; the constant was 0x40041100 and has been corrected: the decoding and `full_*` theorems assume it), Machine privilege. `Print Assumptions`: `functional_extensionality_dep` only. Not covered: `MRET` in U mode (illegal-instruction trap), the other bits of `mstatus`, writes to `mstatus` by the CSR instructions.

**`ECALL` and `EBREAK` in the framework** (`SailTrap.v`, `SailTrapSpec.v`, `SailTrapEq.v`): **`equiv_ECALL`**, **`equiv_EBREAK`**, in Machine or User privilege on both sides. On the Sail side, `execute_ECALL` and `execute_EBREAK` return `Trap (privilege, context, pc)` (`run_execute_ECALL`, `run_execute_EBREAK`), then `handle_exception` performs the trap entry (`run_handle_exception`, generic in the context: delegation (always Machine: no S mode), `trap_handler_inner`, `catch_early_return` handled by `runG_try_catch`): `mcause` receives the code, `mstatus` receives MPIE := MIE, MIE := 0, MPP := privilege, `mtval` := 0, `mepc` := pc, privilege Machine, `nextPC` := the base of `mtvec`; the writes to `mtval2` and `mtinst` have no counterpart in the specification. On the specification side, `exec_Ecall`, `exec_Ebreak` (`raiseException`) end with `OEarly` and the finalised state (`trap_final`). The relation after the trap is that of the state after the pc step (`PC` := `nextPC`): `rel`, `csr_rel csr_tblA`, `mst_rel`, `mtv_rel` (`uint (st mtvec) = 4 * r_mtvb`, aligned base, direct mode), Machine privilege; `mtval` is 0 for `ECALL` and for `EBREAK` because `software_breakpoint_writes_xtval` is false in the configuration. `Print Assumptions`: `functional_extensionality_dep` only. Not covered: S mode and interrupts; for an illegal instruction, see the next paragraph.

**Write of a read-only CSR** (`SailIllegalSail.v`, `SailIllegalSpec.v`, `SailIllegalEq.v`): in Machine privilege, `run_execute_CSRReg_ro` and `run_execute_CSRImm_ro`: a write (`CSRRW`, `CSRRWI`, and `CSRRS`, `CSRRC` and the immediate forms when they write) of a CSR whose bits 11 and 10 are 11 returns `Illegal_Instruction` and changes nothing; on the specification side, `exec_Csrrw_ro` and the five other lemmas end with `OEarly`, cause 2, `mtval` 0. `equiv_CSRRW_ro` composes `CSRRW` with the trap entry (`equiv_illegal_trap`, `handle_exception` on the context `ctx_illegal w`, `excinfo` = the word): the same relations as `equiv_ECALL`, except that the CSR relation is `csr_tblN`, the table `csr_tblA` without `mtval`: the model writes the word into `mtval` (`illegal_instruction_writes_xtval` is true), the specification 0, a deviation the ISA permits (`docs/spec-sail.md`). Unproved assumption: Sail's `step`, which turns `Illegal_Instruction` into `handle_exception (ctx_illegal w)`, is not in the Rocq output. Machine mode only; `Print Assumptions`: `functional_extensionality_dep` and `rv32d.get_16_random_bits` (the `seed` CSR in `read_CSR`). Illegal words other than writes to read-only CSRs (invalid decoding, non-existent CSR) are not covered.

Outside the 57: the full step (fetch, interrupts). The next batch is 1 and 2 with the `csr_rel` relation; `pmp_csr_rel` is its special case for `pmpcfg0`/`pmpaddr0..3`.

`pmp_csr_rel`: named hypothesis of the `_U2` theorems and of `SailPmpSys2.v`. It is not proved for the states the kernel produces (neither that a real state satisfies it, nor that it is preserved when the kernel writes the CSRs); it is recorded in `tcb.md` (T2).

`SailCsr.v` (first step towards `csr_rel`, Sail side only): **`run_CSRRW_340`**, the execution of `CSRRW` on `mscratch` (0x340) at Machine privilege: the result is `RETIRE_SUCCESS` and the state where `mscratch` receives `rs1`'s value and `rd` the old value (`rd` = `x0` included, `CSRWrite` without a read). Computations on constants (CSR number, privilege) go through `vm_compute`, results through rewriting. Axiom: `rv32d.get_16_random_bits` (list `axiomes-modele.txt`). Restrictions: Machine privilege, `CSRRW`, `mscratch` only; the comparison with the specification's `exec_free` and the `csr_rel` relation remain to be stated. `WFI`: the specification makes it a nop (except `TW` in S mode) and Sail enters a wait state that the step may leave at any time (forced exit); the comparison is a refinement, not an equality, and needs Sail's step to be made typable.

`SailCsrSpec.v` and `SailEquivCsr.v`: **`equiv_CSRRW_340`**, the equivalence of `CSRRW` on `mscratch` between Sail's `execute_CSRReg` and the specification's `Csrrw rd rs1 832` (`exec_free`), at Machine privilege on both sides, with `rel` and `csr_rel` preserved. `csr_rel tbl st cs` is the general relation: for each entry of the table `tbl` (a read on the Sail side, a `PrivRegs` field on the specification side) the two values are equal; `csr_tbl` only contains `mscratch`, one more CSR is one more entry and one more preservation case. `csr_rel` is a hypothesis of the CSR theorems: there is no proof that a real state satisfies it. Restrictions: Machine privilege, `CSRRW`, `mscratch` only.

**The six instructions on any CSR** (`SailCsrGen.v`, `SailCsrSpecGen.v`, `SailCsrBr.v`, `SailEquivCsrGen.v`, `SailCsrInst.v`): `run_doCSR_gen` (Sail side), `gen_Csrrw` … `gen_Csrrci` (specification side) and **`equiv_CSR_reg`**, **`equiv_CSR_imm`** (`CSRRW`, `CSRRS`, `CSRRC` and their immediate forms) are proved once and for all; a CSR is an *instance*: five `vm_compute` calculations on its number (access check, read, write, rights, number is not `mip`/`sip`) and four obligations on the relation (`hR`: equal reads; `hW`: the write preserves `csr_rel`; `hWx`: Sail's write touches neither the integer registers nor the pc; `hTbl`: the table does not depend on the integer registers). A **precondition on the written value** (`okw`, a predicate on the word Sail writes) is a parameter of the framework: `hW` and `hWrite` only hold for values that satisfy it, and the theorems require the written value (`csr_nv op read operand`, when the instruction writes) to satisfy it; CSRs without legalisation take `fun _ => True`. Proved instances: **`mscratch` (0x340)**, **`mtval` (0x343)**, **`mepc` (0x341)** and **`mcause` (0x342, under `okw_cause`)**, all six instructions each (`equiv_CSR_340_reg/imm`, `equiv_CSR_343_reg/imm`, `equiv_CSR_341_reg/imm`, `equiv_CSR_342_reg/imm`), with `csr_tblN` (four entries). For `mcause`, `okw_cause v` says `uint v` is one of the codes `legalize_cause` accepts (0 to 9, 11, 12, 13, 15, 19, interrupt bit 0; `run_legalize_cause_ok`); the relation is `uint (mcause) = (r_mci << 31) | r_mcc` and the specification-side write is `wr_cause` (code = low 31 bits, interrupt = bit 31). For `mepc`, `SailCsrMepc.v` shows that without `Zca` Sail's legalisation (`legalize_xepc`, `align_pc`) clears the two low bits (`apc`, `uint_apc`), which is the `WARL` of `set_mepc` (`Z.land v (-4)`); the read is `apc (mepc)`. The six Zicsr instructions therefore stay uncounted in the total (they are proved only for these two CSRs, at Machine privilege).

Specification CSRs not covered by an equivalence (all have an `InvM_CSR_*` theorem, §5 sexies), and why: `mcause` (0x342) outside `okw_cause`: **proved discrepancy** (`SailCsrCause.v`): Sail's `legalize_cause` keeps the old value when writing an interrupt with a non-platform code (`legalize_cause_keeps`: 0xFFFFFFFF) or an exception whose code has bit 7 or 6 set (`legalize_cause_keeps_exc`: 0xC0), whereas the specification stores the code and the interrupt bit unconditionally; named discrepancy in `tcb.md`; `mtvec` (0x305), `mie` (0x304), `mstatus` (0x300), `mstatush`, `menvcfg`, `mcounteren`, `misa`: composite fields and legalised writes; `mip` (0x344): special read (`read_mip`); `pmpcfg0` to `3` and `pmpaddr0` to `15`: Sail's locks and legalisation (this is where `pmp_csr_rel` would be derived from `csr_rel`); counters (`mcycle`, `minstret`, `mhpmcounter*`, `mhpmevent*`): read as 0 by choice (isa-conf), `InvM_CSR_*` in `SailInvCnt` and `SailInvHpm`; `mvendorid`, `marchid`, `mimpid`, `mhartid`, `mconfigptr`: read-only, a write is illegal on both sides (`equiv_CSRRW_ro` for csrrw; at the `InvM` level, the six instructions: `SailInvRo.v`).

**PMP in `csr_rel`** (`SailCsrPmp.v`): `csr_tblP` has nine entries (the four bytes of `pmpcfg_n`, the four `pmpaddr_n[0..3]`, and "the specification's `pmpcfg0` is legal": bits 7 to 4 of every byte are 0, which `pmp_legal` guarantees). **`pmp_csr_rel_of_csr_rel`**: `csr_rel` on `csr_tblP` gives `pmp_csr_rel`; the named hypothesis of the `_U2` theorems and of `SailPmpSys2.v` therefore reduces to `csr_rel`. Not proved: the preservation of these entries by writes to `pmpcfg0` and `pmpaddr0..3`. A Sail discrepancy to know: `pmpWriteCfg` masks the byte with 0x9F, so it keeps the L bit (lock) and the high bit of A, which `pmp_legal` (mask 0x0F0F0F0F) clears; the two models agree when the written byte has bits 7 to 4 at 0 (the "legal value" precondition: `Z.land v 0xF0F0F0F0 = 0`), the W-without-R case being legalised the same way (permissions cleared, `PMP_ClearPermissions`). `pmpWriteAddr` ignores a write to a locked entry or to one whose successor is a locked TOR (the "not locked" precondition, on the state: the framework's `okw` predicate now depends on the state). The kernel's two configurations (`cfgP0`, `cfgP1`) are legal values (`KernelExit.land_cfgP`).

**`pmpaddr_n` on the Sail side** (`SailVecLemmas.v`, `SailCsrPmpAddr.v`): `run_pmpReadAddrReg` (the read returns `pmpaddr_n[n]`, `sys_pmp_grain` = 0) and `run_pmpWriteAddrReg` (the write puts `v` into `pmpaddr_n[n]` when entry `n` is not locked, entry `n + 1` is not a locked TOR and `uint v < 2^30`), with `vec_access_update_dec` (reading after updating a vector). Two facts of the compiled model to know: the core has only **4 PMP entries** (`sys_pmp_usable_count` = 4: a write to `pmpaddr4..15` has no effect) and **`physaddr_bits` = 32**: `pmpWriteAddr` keeps only the low 30 bits (`subrange v 29 0`), whereas the specification stores the whole word; **named discrepancy** for `v >= 2^30`, which the kernel does not produce (its values go up to 0x4004C00). Left to do for the invariant: connect these lemmas to the framework (`csr_tblA` = `csr_tblN` plus `csr_tblP`, an entry "bit L of byte 4 is zero" for `pmpaddr3`'s TOR lock, stability lemmas for the existing entries) and the `pmpcfg0` case (`pmpWriteCfgReg` loop).

**`pmpaddr0..3` in the framework** (`SailCsrInst.v`, `SailCsrPmpLock.v`): the table `csr_tblA` joins the four CSRs already covered and the ten PMP entries (`csr_tblP`, including the entry "bit L of byte 4 is zero"). **`equiv_CSR_3B0_reg/imm` to `equiv_CSR_3B3_reg/imm`**: the six instructions on `pmpaddr0` to `pmpaddr3`, at Machine privilege, with `rel` and `csr_rel csr_tblA` preserved, under a single hypothesis on the written value (`uint v < 2^30`, when the instruction writes): the "not locked" condition is derived from `csr_rel` (`lockfree_of_rel`: bytes 0 to 3 legal through `pmp_legal`, byte 4 through `e_pl4`). The four earlier CSRs also preserve the PMP entries (cases added to their preservation lemmas). 

**`pmpcfg0` in the framework** (`SailCsrInstCfg.v`, `SailCsrPmpCfg*.v`): **`equiv_CSR_3A0_reg/imm`**, the six instructions on `pmpcfg0`, at Machine privilege, with `rel` and `csr_rel csr_tblA` preserved, under one hypothesis on the written value (when the instruction writes: the four bytes are below 16, i.e. bits 7 to 4 are zero: no lock bit L, no NA4/NAPOT mode); "not locked" is derived from `csr_rel` (`unlocked4_of_rel`). On the Sail side `pmpWriteCfgReg` returns `legal_nib` for each byte (R, W, X cleared when W = 1 and R = 0), on the specification side `pmp_legal`; their equality is checked by computation over the 65,536 combinations of four nibbles (`pmp_legal_nibs`). Outside the precondition (lock, NA4/NAPOT mode, write to a locked byte): not covered. **`WFI`** (`SailWfi.v`, no axiom): `equiv_WFI`, at Machine privilege: Sail's `execute_WFI` returns `Enter_Wait WAIT_WFI` without touching a register, the specification retires `Wfi` with no effect. Named gap: Sail waits for an interrupt (`hart_state`, at the next step), the specification continues at once (the ISA allows both); S and U modes not treated. Every CSR instruction on the PMP CSRs now preserves `csr_tblP`; `pmp_csr_rel` is not yet an invariant of the full step (instructions without CSRs, and uncovered CSRs including `mtvec` and `mstatus`).

**`pmpcfg0`, first step** (`SailCsrPmpCfg.v`): `run_pmpWriteCfg_ok`: for an unlocked entry and a written byte `b` whose bits 7 to 4 are zero (`uint b < 16`), `pmpWriteCfg` returns `lbyte b`, i.e. `legal_nib (uint b)`: the byte itself, except when W = 1 and R = 0, where R, W and X are cleared (`PMP_ClearPermissions`); this is the byte `pmp_legal` computes on the specification side. The computation is done for the 16 possible byte values. Left for `pmpcfg0`: unrolling the `pmpWriteCfgReg` loop (four bytes), the `pmpReadCfgReg` read (concatenation of the bytes), equality with `pmp_legal` on the 32-bit word, a `csr_rel` entry bounding `r_pmpcfg0` to 32 bits, then the six instructions.

**`pmpcfg0`, continued** (`SailCsrPmpCfgZ.v`, `SailCsrPmpCfgReg.v`): `pmp_legal_nibs` (specification side, by computing the 65,536 combinations of four nibbles: when the four bytes of `v` are below 16, byte `j` of `pmp_legal v` is `legal_nib` of byte `j` of `v`, and `pmp_legal v` has its bits 7 to 4 zero); `run_pmpWriteCfgReg0` (Sail side: the four-iteration loop replaces byte `i` of `pmpcfg_n` by `lbyte` of byte `i` of `v`, if entries 0 to 3 are not locked); `run_pmpReadCfgReg0` and `uint_rd_cfg` (the read returns the concatenation of bytes 3 to 0, whose `uint` is the weighted sum of the bytes). Left: plugging into the framework (the `pmpcfg0` instance: read and write of `write_CSR` 0x3A0, state lemmas, a `csr_rel` entry bounding `r_pmpcfg0` to 32 bits) and the six instructions.

## 5 ter. What still depends on `pmp_csr_rel` (head 2026-11-18)

`pmp_csr_rel st cfg0 a0 a1 a2 a3` (the relation between Sail's `pmpcfg_n` and `pmpaddr_n` and the specification's `r_pmp*` fields) is derived
from `InvM` (`SailInv.inv_pmp`). It remains an explicit hypothesis of the following theorems:

- memory access equivalences in U mode under `pmp_gate`: `equiv_LW_U2`, `equiv_SW_U2` (`SailEquivMemU2.v`), `equiv_LB_U2`, `equiv_LBU_U2`,
  `equiv_SB_U2` (`SailEquivMemUn1.v`), `equiv_LH_U2`, `equiv_LHU_U2`, `equiv_SH_U2` (`SailEquivMemUn2.v`), the eight `full_*_U2` (`SailFullMemU.v`);
- denied accesses: `equiv_LW_U_fault` (`SailEquivMemUFault.v`), `equiv_LOAD1_U_fault`, `equiv_LB_U_fault`, `equiv_LBU_U_fault`
  (`SailEquivMemUFault1.v`), `equiv_LOAD2_U_fault`, `equiv_LH_U_fault`, `equiv_LHU_U_fault` (`SailEquivMemUFault2.v`),
  `equiv_STORE{4,1,2}_U_fault`, `equiv_Sw_U_fault`, `equiv_Sb_U_fault`, `equiv_Sh_U_fault` (`SailEquivMemUFaultS{4,1,2}.v`), `equiv_fetch_U_fault` (`SailEquivFetchFault.v`);
- PMP lemmas: `pmpCheck_user_of_pmp_ok` and its helpers `prev_rel`, `entry_nomatch_sail`, `entry_hit_sail`, `first_k` (`SailPmpRel2.v`),
  `pmpCheck_user_deny` (`SailPmpDeny.v`), `pmpCheck_user_deny_F` (`SailPmpDenyF.v`), `pmpCheck_user_of_pmp_ok_F` (`SailPmpAllowF.v`, fetch allowed), `pmpCheck_machine_of_pmp_ok` and `pmpCheck_machine_aligned` (`SailPmpAllowM.v`, M mode), `hp_load` (`SailInvMem.v`);
- frame lemmas: `pmp_csr_rel_frame`, `frame_nw`, `frame_prot` (`SailFrame.v`), `pmp_csr_rel_of_csr_rel` (`SailCsrPmp.v`);
- concrete settings: `sail_accepts`, `sail_p0_data`, `sail_p0_code`, `sail_p1_data`, `sail_p1_code` (`SailPmpSys2.v`), `st_reset_hyps`
  (`SailReset.v`), `u_pmp_rel` (`SailResetWit.v`).

It is no longer a hypothesis of `InvM_LW_U2`, `InvM_LB_U2`, `InvM_LBU_U2`, `InvM_LH_U2`, `InvM_LHU_U2`, `InvM_SW_U2`, `InvM_SB_U2`,
`InvM_SH_U2` (`SailInvMem.v`), of `InvM_LW_U_fault`, `InvM_LOAD{1,2}_U_fault`, `InvM_STORE{4,1,2}_U_fault`, `InvM_fetch_U_fault`, nor of
`InvM_exception` and `InvM_interrupt`: there it comes from `InvM`. The `InvM_*` theorems are the ones to compose for the full step.

**M mode with active PMP.** The equivalences `equiv_LW`, `equiv_SW`, `full_*` and `InvM_LW`, `InvM_SW` of M mode still require all sixteen `pmpcfg` to have
A = OFF. For an arbitrary PMP in M mode: `pmpCheck_machine_aligned` (aligned access, under `pmp_csr_rel`, `unlocked4`, `pmp_hi_off`), the chains
`SailMemMachLd1/2`, `SailMemMachSt1/2`, `SailMemMachL4`, `SailMemMachW4`, the equivalences `equiv_{LW,LB,LBU,LH,LHU,SW,SB,SH}_P` (`SailEquivMemP`,
`SailEquivMemPn1/2`) and `InvM_X_P` (hypothesis `pmpCheck … Machine = Some (None, st)`) or `InvM_X_P2` (hypothesis `pmp_hi_off st` only; `pmp_csr_rel` and
the absence of a lock come from `InvM`) for the eight accesses (`SailInvMemP.v`); `SailFullMemP.v` (generated by `scripts/sail-gen-full-mem-p.py`; axioms: `functional_extensionality_dep` and the model functions, as `SailFullMem`): `full_{LB,LH,LW,LBU,LHU,SB,SH,SW}_P`, word decoding then execution in M mode under two PMP hypotheses, one per side: `pmpCheck … Machine = Some (None, st)` on the Sail side and `pmp_gate … = true` on the specification side (as `full_X_U`), with the PMA region (`matching_pma_region`, readable or writable), `is_aligned_paddr`, `st htif_tohost_base = None`, `MPRV` = 0, `mrel` and `load_Z`/`store_Z`; **the unaligned case in M mode remains**, outside all memory theorems (aligned-address hypothesis). Under `InvM` no PMP entry is locked, so an aligned access is never refused in M mode; for an unaligned access, `sys_misaligned_allowed_within_exp` is zero in the model and `split_misaligned` cuts the access into pieces (one `pmpCheck` per piece) or keeps it whole (`CannotSplit`: a single `pmpCheck` over the whole span, which refuses even in M mode on a partial entry overlap), depending on the PMA of the region (`check_pma_with_pmp_priority`, `pmaCheck`). The statement would require modelling `pmaCheck` for the core's regions (`pma_regions`) and the specification's handling of unaligned accesses: not done, named gap.

## 5 quater. Replay of head 47d072c (pc2, 2026-11-17)

Green: `EXIT=0`. Compilation of the 248 modules of `proofs/sail` (`~/pbuild.py`, parallel scheduler), then `scripts/sail-proof.sh` with `REUSE=1` (1,243 s):
7 equivalence theorems, `equiv_BTYPE`, `equiv_JAL` and `equiv_JALR`; 183 closed decoding and bridge lemmas; the proof of each of the 37 `full_*` adds no axiom
to its statement; the 68 model functions are all of sort `Type`; equivalences and `full_*` of the eight memory accesses; 153 invariant, `mtvec`, `mstatus`
and follow-up theorems (153 axiom printouts); the faulty model is rejected.

Axioms by name: `functional_extensionality_dep` and the 68 `rv32d.*` functions of `proofs/sail/axiomes-modele.txt` (4 of them appear in the invariant statements).

Limit: the modules were not compiled in a single pass from scratch: they were built over several runs of the scheduler during the evening (earlier passes failed on
`SailInvMsCsr`, then on the ordering of the `SailDec_*` and `SailFull_*` modules), the last one rebuilding only the six remaining modules. The log is
`~/replay-head8.log` on pc2. A single-pass replay of the head from scratch is still to be done.

## 5 quinquies. Single-pass replay of head 98e5f55, fresh clone (pc2, 2026-11-18)

Green: `EXIT=0`, 5,127 s (85 min). `scripts/sail-replay-neuf.sh` from a git bundle of the branch, fresh clone with no `.vo` and no proof log, only steps 1 to 3 of
`sail-proof.sh` (Sail sources, Rocq output, libraries, compiled model) taken from an earlier replay, `JOBS=3`, at most 10 GB virtual per module, `ulimit -c 0`.
The 255 modules of `proofs/sail` are built in this single invocation (255 `.vo`, no `Admitted`); then the checks of `scripts/sail-proof.sh`: 7 equivalence theorems,
`equiv_BTYPE`, `equiv_JAL`, `equiv_JALR`; 183 closed decoding and bridge lemmas; each of the 37 `full_*` adds no axiom to its statement; equivalences and `full_*` of the eight
memory accesses; **201 invariant, `mtvec` and `mstatus` theorems**; the falsified model is rejected.

Axioms by name (over the 201 invariant prints: 157 with axioms, 44 closed): `functional_extensionality_dep` and four model functions, `rv32d.get_16_random_bits`,
`rv32d.load_reservation`, `rv32d.match_reservation`, `rv32d.plat_term_write` (the 68 `rv32d.*` functions of `proofs/sail/axiomes-modele.txt` are all of sort `Type`).

Limit: this replay covers head 98e5f55. The files added afterwards (`SailPmpAllowM`, `SailFetchOkM`, `SailMemMach*`, `SailEquivMemP*`, `SailInvMemP`, `SailDecCls`, `SailDecIll*`) were only
compiled in isolation and are not in this replay. The journal is `~/replay-neuf-98e5f55/replay.log` on pc2.

## 5 sexies. Decode → class link (2026-11-19)

**Proved, no axiom**: `SailDecJunction.decode_junction_thm` (`decode_junction` of `SailDecCls.v`): for every word `w`, `encdec_backwards w` returns, without changing the state, an instruction of the class `class_ast`
(computation, one-, two- and four-byte loads and stores, branches, jumps, CSR of any number, `ECALL`, `EBREAK`, `MRET`, `SRET`, `WFI`, `FENCE`, `FENCE.I`, or `ILLEGAL`).
The 128 values of the opcode split into 117 opcodes that no handled instruction uses and 11 handled opcodes.

- **Unhandled opcodes**: `SailDecAll.ill_all` (generated by `scripts/sail-gen-dec-all.py`): `encdec_backwards w = ILLEGAL w`, in a single proof: the `pre` preamble (64 s), skipping the roughly 2,000 clauses
  by `eapply` of a `skip_block'` lemma (34 s; `rewrite` re-traversed the whole term at each clause), 80 lemmas "the operand decoder succeeds when its `_matches` is true" and a few lemmas "the validity function
  returns false" for the clauses of absent extensions. Measured: 4 min and 5.2 GB resident for the 117 opcodes. The first method, one cell per opcode, cost 4 to 6 min and 5.4 GB each
  (about 8 h) and failed for lack of memory on pc2; it is removed.
- **Handled opcodes**: `SailDecH_<XX>.v` (generated by `scripts/sail-gen-dec-handled.py`, tools in `SailDecHLib.v`): one walk per opcode that splits only at the clauses of the same opcode (the block returns `None`:
  the chain continues; the block returns `Some X`: `X` is of the class). Measured: 2 min 10 s to 3 min 5 s and 5 GB per opcode, about 30 min for the 11 (covering by fine cells would have needed 163, about 14 h).
  `SailDecJunction.v` assembles the 128 values (1 s).
- **Unknown CSRs**: for every number that the specification does not know (`csr_exists` false, 3,967 numbers), `SailCsrUndef.csr_undef_check` (no axiom; generated by `scripts/sail-gen-csr-undef.py`): Sail's access check refuses in Machine mode;
  `SailCsrUndefTrap.InvM_CSR_undef_{reg,imm}`: illegal trap on both sides and `InvM` preserved. 192 numbers that `is_CSR_accessible` mentions or that its slices reach are handled one by one by computation (6 s), the other 3,775 by a set lemma (7 s).
- **What the class does not say**: `class_ast` accepts any CSR number; of the 129 numbers the specification knows, 120 have an `InvM_CSR_*`, including the 87 of `mhpmcounter3..31`, `mhpmcounterh3..31` and `mhpmevent3..31` (`SailInvHpm.v`, generated by `scripts/sail-gen-inv-hpm.py`: `sys_writable_hpm_counters` is zero, Sail's write changes nothing, the specification reads 0 and ignores the write; 2 min 30 s, 1.3 GB); 8 more are done: `mvendorid`, `marchid`, `mimpid`, `mhartid`, `mconfigptr` (0xF11 to 0xF15, `SailInvRo.v` generated by `scripts/sail-gen-inv-ro.py`: `InvM_CSR_<hex>_w_{reg,imm}` for writes, illegal trap on both sides, and `InvM_CSR_<hex>_r_{reg,imm}` for read-only access, csrrs/csrrc with rs1 = x0 or imm = 0; 6 s) and `mcounteren`, `menvcfg`, `menvcfgh` (0x306, 0x30A, 0x31A, `SailInvCntK.v` generated by `scripts/sail-gen-inv-cntk.py`: a variant of `SailCsrGen` whose access check depends on the state, `InvM_cntK_reg/imm` under `st misa = misa_coeur`, which `InvM` gives, because the check goes through `currentlyEnabled Ext_U`; `legalize_mcounteren` always writes 0, `legalize_menvcfg` is stateless in our configuration: nine extensions absent; 45 s); `mstatush` (0x310, `SailInvMsh.v` generated by `scripts/sail-gen-inv-msh.py`, 6 s): under `InvM` (clean mstatus, MPP = 0 or 3, `misa = misa_coeur`, `K310_of_InvM`) Sail's write `legalize_mstatus o {v, low(o)}` returns exactly `o` (`legal_X_eq`: bits 3, 7, 11, 12, 17 and 21 are those of `o`, the others are zero by `leg_clean`), so no register changes, `mstatus` included (`wst310_same`); `InvM_cntK2_reg/imm` takes `InvM_cntK_reg/imm` with `hWrite` and `hFr` under the precondition `K310`; **all 129 CSRs the specification knows have an `InvM_CSR_*` theorem** (preservation of the `InvM` invariant in Machine privilege, not an equivalence: `rel` is not stated there and the values read, counters and `mip` first, are not compared); `SRET` (decoded, then refused at execution: `SailInvIllegal.InvM_SRET` in Machine mode, `InvM_illegal_trap` is its core; `SailInvSretU.InvM_SRET_U` in U mode, with `InvM_illegal_trap_P` for a Machine or User privilege); `FENCE`, `FENCE_TSO` and `FENCEI` (`SailInvFence.InvM_FENCE`, `InvM_FENCE_TSO`, `InvM_FENCEI`, under `runB` as `SailFence`: the state is unchanged);
  the link does not establish that the execution of each class is covered for all values of the fields (the `InvM_*` carry their own hypotheses).
- **Nature of `decode_junction_thm`**: a coverage proof. `class_ast ILLEGAL` is true: a valid word wrongly decoded as `ILLEGAL` therefore satisfies the conclusion. What the junction excludes is an instruction outside the class, which is closed by the listed constructors. The converse (a word the specification accepts is not decoded as `ILLEGAL`) is proved instruction by instruction by `dec_*` and `full_*`: the 37 compute, branch and jump instructions, the 8 memory accesses, `FENCE`, `FENCE.TSO` and `FENCE.I` (Sail's decoder returns the expected instruction for all fields). It is not proved for `CSR*`, `ECALL`, `EBREAK`, `MRET`, `SRET` and `WFI`: named gap.
- **Assembly of one step: not proved.** No theorem consumes `class_ast`: `decode_junction_thm` gives the class, the `InvM_*` give preservation class by class, but "for every word, a complete Sail step preserves `InvM`" is not stated. It would require, per class: (i) the link between Sail's decoding and the specification's for every word of the class (`dec_*`: present for compute, branches, `JAL`, `JALR`, memory accesses, `FENCE*`; absent for `CSR*`, `ECALL`, `EBREAK`, `MRET`, `SRET`, `WFI`); (ii) handling of the cases outside the hypotheses of the `InvM_*`: unaligned jump target, unaligned or refused access, Zicsr outside Machine mode, written value outside the write conditions (`okw_cause`, `pmpaddr` below 2^30, `MPP`), `WFI` outside Machine mode; (iii) the exception context of `step`, absent from the Rocq output. None of the three is done. The table of [sail-theoremes-tete.en.md](sail-theoremes-tete.en.md) gives, class by class, what is covered and under which hypotheses.
- **`WFI` and Zicsr in U mode**: `InvM_WFI` exists only in Machine mode (outside Machine: not stated); all `InvM_CSR_*` require the Machine privilege (a Zicsr in U mode, refused on both sides by an illegal trap, has no theorem). Named gaps.
- **Replay**: these modules (about fifteen files, about 45 min of computation at 5 GB) are in `scripts/sail-proof.sh`; they have not yet been replayed in a single pass (fresh clone). Added since, in order: `SailFullMemP` (10 min, 3 GB), `SailInvHpm` (2 min 30 s, 1.3 GB), `SailInvRo` (6 s), `SailInvSretU`, `SailInvFence` (1 s each), `SailInvCntK` (45 s, 2 GB) and `SailInvMsh` (6 s); measured in isolation on the local machine, under the memory guard `scripts/rocq-guard.py`.

## 5 septies. The step of the compute family in Machine mode (2026-11-19)

**Files** (new, above the candidate e78395e, not replayed): `SailFetchLink.v`, `SailFetchLinkM.v` (fetch link), `SailStepFrame.v` and `SailStepFrameA.v` (generated by `scripts/sail-gen-step-frame.py`): `nextPC` preserved by `execute` of the 29 compute instructions on the Sail side; `SailStepSpec.v`: the same frame on the specification side (`pc`, `nextPc`, CSRs, mode, memory); `SailStepSpecRun.v`: `spec_step_compute`; `SailStepA.v`: `sail_step` and `sail_step_compute_M`; `SailStepWit.v`: the witness.

**The two "step" functions.** Sail side: `SailStepA.sail_step`, **transcribed by hand** (see below). Specification side: `run1 RV32IM` of `riscv.Platform.Run` interpreted by `exec_free` (this is the instruction path of `SpecExec.exec_step false`; `irq_takenB` is the interrupt path, outside the statement).

**Statement** (`sail_step_compute_M`): under the hypotheses of `fetch_link_M` (`InvM`, `rel`, `mrel`, Machine privilege, `pc` aligned on 4, empty `htif_tohost_base`, `pmp_hi_off`, executable and aligned PMA regions for both halves, `pmp_gate Fetch`, `isXAddr4B`, `load_Z = Some z`), plus `snpc s = spc s + 4` (a specification invariant, not a consequence of `rel`), `z mod 4 = 3` (no Zca), `forall w, uint w = z -> fam_compute w` and, **an explicit Zicfilp hypothesis**, `eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false` (the core is not expecting a landing pad): there exist `st''` and `s''` such that `runm sail_step (st, mem)` returns `st''` without touching Sail's memory, `exec_free (run1 RV32IM) s = ONormal tt s''`, `rel st'' s''`, `snpc s'' = spc s'' + 4`, `InvM st'' (mpcsrs s'')`, and the specification's memory is unchanged. Dependencies: `fetch_link_M`, `InvM_decexec_compute`, `frz_decexec_compute`, `dec_compute`, `spec_step_compute`.

**New trust gap: `sail_step` is not generated by Sail.** It is a hand transcription of `model/postlude/step.sail` of sail-riscv 0.16 (commit e5acebb04ff573e93203596486b831a5974117c3): `try_step`, line 281 (prologue `minstret_increment = should_inc_minstret(cur_privilege)`) and lines 363 and 377 (`tick_pc`, `minstret` increment if retired); `run_hart_active`, line 148 (`ext_fetch_hook(fetch())`) and lines 192 to 221 (`F_Base` branch: `ext_decode`, landing-pad test, `nextPC = PC + 4`, `execute` with one `ExecuteAs` redirection). The original Sail text is in a comment above each piece of `SailStepA.v` so that it can be reviewed line by line. `try_step` is not in the Rocq output (not typable). What the transcription **omits** (it equals `try_step` only if these points have no effect or do not occur): (1) `ext_pre_step_hook` and `update_mip` (l. 270 and 273; `update_mip` writes `mip`, an unprotected register); (2) the waiting state `HART_WAITING` (`hart_state = HART_ACTIVE` assumed); (3) triggers (`find_highest_priority_pending_trigger`, `match_memory_trigger_before` for address and instruction, `prevent_reentrance`, `match_icount_triggers`, `update_triggers`); (4) interrupts (`dispatchInterrupt`, `Step_Pending_Interrupt`, `handle_interrupt`, l. 130 to 133): assumed not taken; (5) any erroneous fetch, the compressed fetch, and any execution result other than `Retire_Success` and `Trap` (illegal instruction, wait, extensions): the transcription does nothing in these cases whereas `try_step` acts; the `Trap` branch is transcribed (`transform_exception_context` then `set_next_pc (exception_handler ...)` then `tick_pc`, without `minstret`), with `transform_exception_context`, which `transform_exception_context_id` eliminates (the H extension is absent: `currentlyEnabled Ext_H = returnM false`), and with `fetch_trigger_reentrance` set to `false` (`prevent_reentrance` is not transcribed; the field is only read by `match_icount_triggers`, omitted); (6) the landing-pad branch (excluded by the `elp` hypothesis); (7) observation functions with no effect on the architectural state (`sail_instr_announce`, `fetch_callback`, `print_log_instr`, `pc_write_callback`, `instret_callback`, `dispatch_events`, `clear_written_event_index`, `rvfi_*`, `ext_post_step_hook`) and the `tick_clock` of the `loop` function (which increments `mcycle` and `mtime`: outside `try_step`).

**Landing pad (Zicfilp).** Explicit hypothesis of the statement: `InvM` does not constrain the `elp` register. The reset state satisfies it: `elp` is `NO_LP_EXPECTED` there (`SailStepWit.step_wit_M` instantiates the theorem at that state).

**`minstret`: open Sail ↔ specification gap, proved.** Sail increments it in `sail_step` when `minstret_increment` (computed at entry by `should_inc_minstret`: `mcountinhibit.IR` clear and the privilege filter of `minstretcfg`); the specification has no counter: it reads 0 and ignores writes (a deliberate deviation of the core, [tcb](tcb.en.md)). `minstret` is not a protected register: neither `rel` nor `InvM` sees it, and `sail_step_compute_M` compares no counter. **Established fact** (`SailStepMinstret.minstret_gap`, `pro_true`, no hypothesis, from the reset state): `should_inc_minstret` is true there (`mcountinhibit` and `minstretcfg` are zero; `mcountinhibit` is "unsupported" in `config-coeur.json`, but `should_inc_minstret` reads Sail's register, zero at reset), so after the step of `addi x1, x0, 1` Sail's `minstret` register is 1; reading CSR 0xB02 on the Sail side (`read_CSR`, `SailInvCnt.mB02_hRead`) returns that register: it returns 1; the specification returns 0 (`mB02_hGet`, `lookupCSR 2818 = MInstRet`). **Concrete counterexample**: `addi x1, x0, 1` then `csrrs rd, minstret, x0` from reset: `rd` is 1 on the Sail side and 0 on the specification side (the final states are not related). The core's configuration does not exclude it: it is a real gap, which `SailInvCnt` covers only through the preservation of `InvM` ("value read not compared"). The cross-checks of isa-conf (arch-tests, random programs) do not read these counters; their agreement does not contradict it.

**Cross-check of the counters on the simulators (2026-11-19, `verif/sail/compteurs.S`).** Fifteen cases run by `scripts/arch-test.sh` (`EXTS="" EXTRA=verif/sail/compteurs.S`, with `SAIL`, `SPEC_RUN`), on the official Sail model 0.16 (`sail_riscv_sim`, the core's configuration), the specification extracted from Coq, the hardware (Verilator, Verilog generated from clone d138237 = isa-conf2 lot C) and QEMU. Values read, Sail / specification / hardware: case 1 (difference between two `csrr minstret` separated by two `nop`) **3** / 0 / 0; case 2 (same for `mcycle`) **2** / 0 / 0; cases 3 and 4 (`minstret`, `mcycle` read as 0?) no / yes / yes; case 5 (`minstret` := 0x1234 then read) **0x1234** / 0 / 0; case 6 (`mcycle` := 0x1234 then read) **0x1235** / 0 / 0; case 15 (`csrw minstret, x0 ; addi ; csrr minstret`) **1** / 0 / 0, the counterexample of `minstret_gap`; the specification and the hardware agree everywhere. QEMU counts too (values in the thousands, with a different starting point from Sail's): both reference simulators implement the counters, the core does not. **High halves**: `minstreth`, `mcycleh` read 0 on all models for these short programs (cases 9 and 10), but **a write of -1 is accepted by Sail and QEMU** (read back as 0xffffffff, cases 7 and 8) and ignored by the specification and the hardware (read back as 0): the same gap, hidden by the absence of counting up to 2^32. **hpm counters**: no gap. Sail reads 0 in cases 11 to 14, including after writing `mhpmevent3` := 1 (read back as 0): with `base.writable_hpm_counters` zero, `write_mhpmevent` and `write_mhpmcounter` do nothing (`counters.sail`, guards on `sys_writable_hpm_counters`), no event can be selected, no increment exists; QEMU, which implements them, reads something else (cases 13 and 14). `mcycle` was already in the catalogue of gaps (`ecarts-isa.S`, case 41: "Sail counts"). No correction is made: implementing `minstret` and `mcycle` in the core, or configuring Sail differently, is the user's decision; the gap stays open.

**Witness** (`SailStepWit.step_wit_M`): at the reset state (`st_m`, pc = 0, executable PMA region, PMP off), with the four bytes of `addi x1, x0, 1` (0x00100093) at address 0 of both memories, all hypotheses hold together and the theorem instantiates.

**Still outside the statement**: every family other than compute; User mode (the compute-family step is not stated there: `fetch_link_U` not composed); a `pc` not aligned on 4, a refused fetch and traps; the compressed fetch; interrupts, triggers and waiting (above).

**Family (C): FENCE, FENCE.TSO, FENCE.I** (`SailStepC.sail_step_fence_M`, `SailStepRunB.v`, witness `SailStepWitC.step_wit_fence_M`: `fence` = 0x0000000F at the reset pc). Same statement as `sail_step_compute_M` for a word of `fam_fence`, with the `runmB` interpreter (`runm` where the `Barrier` outcome has no effect: `runm_to_runmB` carries the fetch over, `runB_to_runmB` the memory-free pieces). The barrier changes no register: the state after `execute` is the state before, on both sides (`dec_fence`, `spec_fence_exec`), with no `nextPC` frame. Same hypotheses (including `elp`) and same omissions as the compute family; `minstret` is incremented likewise.

**Family (B): branches, JAL, JALR** (`SailStepB.sail_step_jump_M`, `InvM_decexec_jump`, witness `SailStepWitB.step_wit_jump_M`: `jal x1, 8` = 0x008000EF at the reset pc). Same scheme, for a word of `fam_jump`, with `jump_hyp` (target of a taken branch, of JAL or of JALR aligned on 4: the hypotheses of `InvM_decexec_*`; a misaligned jump is not covered) and `snpc s = spc s + 4`. Sail's step writes `nextPC = PC + 4` before `execute`; a taken jump replaces it with the target, which `tick_pc` copies into `PC`; on the specification side `setPC` sets `nextPc` and `endCycleNormal` copies it into `pc`: `rel2` carries the equality. **Not stated for this family**: the specification's memory unchanged (no frame lemma for jump execution, whose misaligned-target exception branch is not structurally excluded) and the value of `minstret` after the step (no `minstret` frame for `jump_to` and `try_catch`); the step increments it as for the compute family (`minstret_gap`).

**Family (D), `LW` in Machine mode** (`SailStepLW.sail_step_lw_M`, `SailStepSpecMem.v`, witness `SailStepWitD.step_wit_lw_M`: `lw x1, 0(x0)` = 0x00002083 at the reset pc, which re-reads its own instruction). Same scheme, for a word `lw rd, imm(rs1)` read by the fetch, with `lw_hyp` (the hypotheses of `InvM_decexec_LW_M`: `MPRV` clear, address aligned on 4, readable PMA region, `pmp_gate` for execute, `load_Z` succeeding). On the Sail side the execution reads memory under `runm` and its final state is explicit (`runm_lw_explicit`: `sset st (ridx rd) data`, memory unchanged), hence `nextPC` unchanged with no structural frame (a load's execution contains exception branches that write `nextPC`). On the specification side, `SailStepSpecMem`: a load that succeeds changes neither `pc`, nor `nextPc`, nor the memory (`exec_free_nwfm`). **Not stated**: the value of `minstret` after the step; the other accesses (LB, LH, LBU, LHU) are handled likewise (not done: "mechanical"); SW is done (below); SB and SH are handled likewise (not done).

**`SW` in Machine mode** (`SailStepSW.sail_step_sw_M`, frame `SailStepSpecMem.exec_free_nwfs`, witness `SailStepWitE.step_wit_sw_M`: `sw x0, 0(x0)` = 0x00002023 at the reset pc, which overwrites its own instruction). Same scheme as `LW`, with `sw_hyp` (that of `InvM_decexec_SW_M`: `MPRV` clear, address aligned on 4, writable PMA region, `pmp_gate` for stores, `store_bytes` succeeding to `m2`). Sail's state is unchanged by the store (`InvM_decexec_SW_M` says so: `(st, mem')`), hence `nextPC` too; Sail's memory becomes `mem''` and the conclusion gives `mrel mem'' (getMem s'')`. On the specification side, a store that succeeds changes neither `pc`, nor `nextPc`, nor the CSRs. **Not stated**: the specification's executable addresses after the store (invalidated by `exec_store`: a later fetch on those bytes gets OStuck on the specification side; not studied here), the value of `minstret`.

**User mode: the same steps** (2026-11-19). `SailStepUA.sail_step_compute_U`, `SailStepUB.sail_step_jump_U`, `SailStepUC.sail_step_fence_U`, `SailStepULW.sail_step_lw_U`, `SailStepUSW.sail_step_sw_U`, generated by `scripts/sail-gen-step-u.py` from the Machine-mode theorems: same statement, with the fetch link `SailFetchLinkU.fetch_link_U` (`User` privilege on the Sail side and `mpmode s = User` on the specification side, no `pmp_hi_off` hypothesis: it is `pmp_gate Fetch` in U mode, i.e. the process's PMP, that accepts both of Sail's reads). `InvM_decexec_compute`, `_jump` and `_fence` carry no mode hypothesis; for LW and SW we use `InvM_decexec_LW_U` and `InvM_decexec_SW_U` and, for LW's explicit final state, `SailStepLWU.runm_lw_explicit_U` (Sail's PMP is derived from the specification's `pmp_gate` under `pmp_csr_rel`). Witness: `SailStepWitU.step_wit_compute_U`: `addi x1, x0, 1` at 0x2000, inside the code window that process 0's PMP lets execute (`cs_u`, `st_u` of `SailResetWit`), all hypotheses true together; the other four steps have no User-mode witness (not done). Same omissions and limits as the Machine-mode steps.

**MRET (Machine mode), ECALL (Machine and User modes)** (2026-11-19). `SailStepMret.sail_step_mret_M_cond`, `SailStepEcall.sail_step_ecall_M_cond` and `SailStepUEcall.sail_step_ecall_U_cond` (generated by `sail-gen-step-u.py ECALL`), witnesses `SailStepWitT.step_wit_mret_M` (MRET at reset: `mepc` = 0 and MPP = 0, hence a return to pc 0 in User mode, privilege `User` on both sides) and `step_wit_ecall_U` (`ecall` = 0x00000073 at 0x2000 on `st_pu`, code window of process 0's PMP). Same scheme as the other steps (fetch of the word, `elp` hypothesis, same omissions); **these three theorems are conditional on the Sail decoding of the word** (`dec_MRET_h`, `dec_ECALL_h`: section variables, the `dec_*` lemmas are not generated yet; the witnesses are conditional too). *MRET*: `InvM_MRET` gives `rel2` at the exit; in the clear, the arrival pc is `apc (mepc)` and the arrival privilege is `Machine` if the MPP field of `mstatus` is 3, `User` if it is 0 (`mret_pc_priv`, from `run_MRET_M` and `run_MRET_U`). *ECALL*: the `Trap` branch of `sail_tail` is proved (`run_tail_trap`: `transform_exception_context` is the identity because `currentlyEnabled Ext_H` returns false; `handle_exception` = `exception_handler` then `set_next_pc`; `tick_pc` copies `nextPC` into `PC`; `minstret` is not incremented, the instruction not being retired); on the specification side the end of the cycle is `EndCycleEarly` (`spec_step_gen_early`, outcome `OEarly`) and `snpc s'' = spc s'' + 4` (the arrival pc is `mtvec`, `trap_result`). In the clear from the Sail state: `mcause` = 11 (M mode) or 8 (U mode), `mepc` = pc of the `ecall`, arrival pc = base of `mtvec` followed by 00 (direct mode, `mtv_rel`), `mstatus` = `trap_ms` (MIE copied into MPIE then cleared, MPP = privilege of origin), arrival privilege `Machine` on both sides. **Not stated**: `minstret`; `mtval` and the other trap CSRs beyond `InvM`; the memories (unchanged by construction, not restated).

**Limit: self-modifying code is outside the model.** A successful store in the specification invalidates the executable addresses it writes (`invalidateWrittenXAddrs`, `exec_store`): a later fetch on those bytes gets `OStuck`. The step theorems say nothing about the executable addresses after a store (`SW`), hence nothing about an instruction rewritten then executed; self-modifying code is outside the model and has not been studied (process 0's code window, entry 1 of cfgP0, is read and execute only).
