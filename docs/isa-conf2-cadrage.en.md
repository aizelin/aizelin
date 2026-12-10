# isa-conf 2: remaining deliberate deviations from the ISA

[Français](isa-conf2-cadrage.md) · **English** — translation of the French document, which remains the reference.

Follow-up of `isa-conf` ([spec-sail.md](spec-sail.en.md) §4), started on 2026-10-30 without an explicit request from the
user (announced, as the rule “move forward without asking, announce before any long task” requires). Branch
`isa-conf2`.

## 1. Finding

The catalogue `verif/sail/ecarts-isa.S` is extended to the SYSTEM space outside Zicsr (cases 44 to 55, M mode). On the
Verilog and the specification of `isa-conf`:

| Case | Sail (and QEMU without S) | Core | Specification |
|---|---|---|---|
| 14 `sfence.vma` | illegal instruction | nop | nop |
| 15 `mstatus.MPRV`, `TW` | writable | fixed at 0 | fixed at 0 |
| 44 `uret` (N extension withdrawn) | illegal instruction | nop | nop |
| 55 `sret` in M mode (no S mode) | illegal instruction | trap, `mtval` 0 | **undefined**: riscv-coq raises nothing when the mode is at least S, then reads `SPP`, a field absent from the platform (`CsrSpec.sys_post`: `False`) |
| 45 to 54: `hfence.vvma`, `fence.i` (control), `mret`/`ecall`/`ebreak`/`wfi`/`sfence.vma` with reserved fields, non-existent `funct12`, `funct3` = 4, `dret` | illegal instruction (control: no effect) | same | same |

Case 55 is not only a conformance deviation: it is a hole in the specification. The hardware does something there (a
trap) that the theorems do not describe; they stay right because the system never executes `sret` (T-priv is only
about the steps where the specification is defined). QEMU 8.2 has the S mode by default and executes `sret` there:
the catalogue runs it with `-cpu rv32,c=false,h=false,s=false`, and without `wfi` in M mode (QEMU waits for an
interrupt there).

## 2. Batches

- **Batch A** (`uret`, `sret`, `sfence.vma` illegal, `mtval` 0): hardware, `rv32TrapNow` receives `uret` and
  `sfence.vma` (`sret` is already there); specification, `ExecuteCSR.execute` of riscv-coq raises the illegal
  instruction for `Uret`, `Sret` and `Sfence_vma` (patch `riscv-coq/0005`), without touching the decoder (so neither
  T-user nor `EncodeDecode`); proofs: `CsrSpec.sys_post`, `psem_ins`, `KamiCsr` (`m_trap`, `nop_word` reduced to
  `wfi`), `KernelPhase`. `mtval` stays 0 as for `sret` and the CSR access traps (a permitted choice: Sail puts the word
  there).
- **Batch B** (`mstatus.TW` writable): `wfi` stays a nop, which the ISA allows when the instruction completes at once
  (Sail chooses the time limit 0 and raises the exception in U mode if TW = 1: a different, permitted choice); one more
  field at the end of `PrivRegs`, `HW` and `rv32PrivStr`, read and written in `mstatus`. The kernel writes `mstatus`
  only once, to 0 (`boot.s`).
- **Batch C** (`mstatus.MPRV` writable and effective): the data accesses of M mode with MPRV = 1 are checked by the PMP
  with the mode `MPP`; `mret` clears MPRV when it leaves M mode. Touches the PMP check of the data (hardware and
  `PmpSpec`), T-priv, and the kernel's invariant (MPRV = 0 in the whole system). The biggest.

Out of scope: `mip.MTIP` read as 0 (the timer wire is an oracle of the specification), `mcycle`/`minstret` read as 0
(the project owner's choice), `wfi` without effect (permitted).

## 3. Order and cost

Batch A first (a few hours, including the build and the verification from a fresh clone), then B, then C (one to two
days), each merged after verification. Accepted by the project owner on 2026-10-30 (“Yes, isa-conf 2”). Adding a field to the
state touches about 150 places (constructors of `PrivRegs`, `HW` and of Kami's structure, the relation `hw_rel`, the
kernel's proofs): batch B therefore adds **two** fields, `TW` and `MPRV`, the latter fixed at 0 until batch C.

## 4. Batch A done (2026-10-30)

- **Specification**: `patches/riscv-coq/0005` (`ExecuteCSR.execute`: `Sret`, `Uret`, `Sfence_vma` raise the illegal
  instruction, `mtval` 0).
- **Hardware**: `patches/kami/0016` (`rv32TrapNow` receives `uret` and `sfence.vma`; `uret` becomes a privileged word,
  `rv32PrivIs`).
- **Proofs**: `CsrSpec` (`sys_post`, `psem_ci`, `exec_priv`; `sat_sfence_nop` removed), `KamiCsr` (`m_isP`, `m_trap`,
  `nop_word` reduced to `wfi`, `hw_uret`, `hw_sfence`, `hw_sret` in both modes, `nonpriv_cases` without a `uret`
  branch, `PrivIns`), `Transfer` (`NAP_tail_uret` removed), `KamiPrivGlue`. T-user unchanged.
- **Benches**: `gen.py` (class `nos`: trap of cause 2, `mtval` 0, emitted with `GEN_TRAP`), catalogue (cases 44 to 55,
  QEMU without S for the `EXTRA` tests, `scripts/arch-test.sh`).
- **Results** (development clone): full build without an error, `end2end_lightbulb`: the 3 standard axioms; catalogue:
  hardware = specification on the 55 cases, Sail different on the 18 expected (of which 14, 44 and 55 by `mtval`
  only); riscv-arch-test: 55 signatures Sail = hardware = specification, 54 = QEMU; `GEN_SAIL` 1,000 / 1,000 on Sail
  and on the hardware, without `GEN_SAIL` 1,000 / 1,000, `GEN_TIMER` 200 / 200, `spec-random` 120 / 120.

## 5. Batch B (2026-10-30)

- **Hardware**: `patches/kami/0017` (fields `tw` and `mprv` added at the end of `rv32PrivStr`; `rv32NxTw`: TW receives
  bit 21 of the value written into `mstatus`, keeps its value on a trap and on `mret`; `rv32NxMprv`: MPRV keeps its
  reset value, 0; `rv32MstatusWord` reads TW back at bit 21, written as a concatenation `rv32TwBit`; the four
  constructions of the privileged state copy both fields).
- **Specification**: `PrivRegs` receives `r_tw`/`r_mprv`, `HW` receives `h_tw`/`h_mprv` (at the end, all the
  constructors extended); TW is no longer a frozen field (`regs_get`/`regs_set TW`, `set_tw`, `hs_tw`); `mstatus_word`
  reads TW back, `csr_set` of `mstatus` writes it (`bitSlice v 21 22`, as riscv-coq does); `hw_ok` bounds both fields;
  `wfi` follows riscv-coq: illegal instruction in S mode with TW = 1 (`sat_wfi`, `psem_ci`), nop otherwise — the core
  has no S mode, the hardware only sees the nop. MPRV stays frozen in the specification (read as 0), its field waits
  for batch C.
- **Proofs**: `KamiCsr` (`hf19`/`hf20`, `hw_rel` with 20 conjuncts, `ev_nx19`/`ev_nx20`, `b21_unsigned`, reading of
  `mstatus`, `next_fields_write`, `psem_trap_regs`, `ok_out`), `KamiPrivGlue`, kernel proofs of `proofs/priv`
  (patterns of `hw_ok` with 20 conjuncts, `hboot`: TW = 0 after `boot.s`), `verif/spec/SpecExtract.v` (`csr0`).
- **Benches**: `gen.py` (TW at bit 21, also in `GEN_SAIL`: without effect since `wfi` is never emitted in U mode).
- **Results** (development clone): `KamiRiscvStep.v` 33 min without an error; catalogue: hardware =
  specification on the 55 cases (case 15: TW read back, MPRV not yet), Sail different on the 18 expected;
  riscv-arch-test: 55 signatures Sail = hardware = specification, 54 = QEMU; `GEN_SAIL` 1,000 / 1,000 on Sail and
  on the hardware, without `GEN_SAIL` 1,000 / 1,000, `GEN_TIMER` 200 / 200, `spec-random` 120 / 120.

## 6. Batch C: framing (2026-10-30, to be announced before starting)

What the ISA says: with `mstatus.MPRV` = 1, the loads and stores of M mode are translated and protected as if they came
from mode `MPP` (fetch is not concerned); an `mret` that leaves M mode (`MPP` ≠ M) resets MPRV to 0. On Aizelin, only
modes M and U exist: with MPRV = 1 and `MPP` = U, the PMP applies to the data of M mode with the rights of U mode.

- **Hardware** (`patches/kami/0018`, about ten lines): `rv32PmpOk` replaces `umode` with the effective mode
  `umode || (mprv && !mppm)`; `rv32NxMprv`: MPRV receives bit 17 of a write to `mstatus`, 0 on an `mret` that returns
  to U mode, keeps its value on a trap; `rv32MstatusWord` reads bit 17 back.
- **Specification**: MPRV is no longer a frozen field (`regs_get`/`regs_set MPRV`, `hs_mprv`, `csr_set` and
  `mstatus_word` at bit 17); `pmp_gate Execute` checks with the effective mode; `Mret` resets MPRV to 0 when `MPP` is U
  (to be compared with riscv-coq, which may not have this field: otherwise one more riscv-coq patch).
- **Proofs**: `KamiCsr` (the PMP fault of data depends on the effective mode, `hw_rel` already carries `h_mprv`,
  `ev_nx20`), `KamiPrivGlue`, and above all the kernel: it never writes bit 17, so **MPRV = 0 is an invariant** of the
  system (reset, the kernel's `csrw mstatus` with constants whose bit 17 is zero, traps and `mret` that keep or clear
  it). The kernel proofs that reason about the PMP in M mode must receive this invariant: that is the long part.
- **Benches**: catalogue (case 15 read back in full; new cases: load and store in M mode with MPRV = 1 and `MPP` = U,
  refused then allowed according to the PMP, `mret` that clears MPRV), `gen.py` (random MPRV in `GEN_PMP`),
  riscv-arch-test, Sail (which implements MPRV), replay.
- **Estimated cost**: 1 to 2 days, including two full builds (about 2 h each) and a verification from a fresh clone
  (about 3 h). After batch C, the Verilog is stable: the Lab's session redoes gates, `sim.wasm` and `fpga-data.js`,
  and the FPGA flow is run again.

## 7. Batch C: done (2026-11-03)

- **riscv-coq** did not clear MPRV on `mret`: `patches/riscv-coq/0006-mret-efface-mprv.patch` (a `when` after reading
  `MPP`). The field already existed in riscv-coq (`MPRV` of `CSRField`).
- **Hardware**: `patches/kami/0018-mstatus-mprv-effectif.patch` — `rv32MprvBit`, `rv32NwB17`, `rv32NxMprv` (trap: kept;
  `mret`: kept if `MPP` = M, 0 otherwise; write to `mstatus`: bit 17), and `rv32PmpUm := umode || (mprv && !mppm)` in
  `rv32PmpEntry` and the last case of `rv32PmpOk` (fetch keeps `umode`).
- **Specification**: MPRV leaves the frozen fields of `PrivPlatform`; `data_mode r md` gives the mode of data accesses
  (`MPP` in M mode with MPRV = 1) and `pmp_gate Execute` uses it; `CsrSpec`: `hs_mprv`, `mstatus_word` at bit 17,
  `csr_set` of `mstatus`, `mret_mprv`. `Transfer.mem_gate` follows `data_mode`.
- **Proofs**: `KamiCsr` (`ev_nx20`, reading and writing `mstatus`, `hw_mret`, `pmp_off` and `ev_memFaultD` with the
  effective mode) and `KamiPrivGlue` (`data_mode_hw`); kernel: the invariant `hw_okM h := hw_ok h /\ h_mprv h = 0`
  replaces `hw_ok` in `St` (`KernelTrip`) and in the invariant of U mode (`Dyn` of `KChain6`): MPRV stays 0 in U mode
  (the CSRs do not change), across a trap (kept) and the kernel's `mret` to U (cleared); the kernel's only write to
  `mstatus` is `csrw mstatus, x0` (`boot.s`, `KernelPmpSnip.uni_ok`); at reset, MPRV is 0 as the ISA requires
  (`h_reset`). `RT_embed_restricted` and `gate_img` take `h_mprv h = 0`.
- **Pitfall**: the `Qed` of `KamiCsr.hw_ok_cwrite` went beyond 9 GB (`try exact (bs1_01 v k)` tried on every goal);
  two explicit lemmas for `mstatus` and `pmpcfg0` bring it down to nothing (`KamiRiscvStep.v`: 22 min, 4.6 GB).
- **Benches**: `gen.py` models MPRV (read, write, data mode, cleared by `mret`); random writes to `mstatus` only set
  MPRV with `GEN_TRAP`, and U-mode blocks set MPRV before the `mret`, which must clear it; catalogue: case 56 (load in
  M mode with MPRV = 1 and `MPP` = U, no PMP entry: fault, `mtval` 0), 57 (with `MPP` = M: allowed), 58 (`mret` to M:
  MPRV kept).
- **Verification from a fresh clone** (`~/risc-v-fresh17`, commit `d138237`): base build without an error (690 min, a
  single thread), kernel proofs without an error (57 min); `Print Assumptions`: the 3 standard axioms only;
  riscv-arch-test: 54 signatures = QEMU (only difference: `misalign-jal-01`, already known), Sail = hardware =
  specification on the 55; catalogue (58 cases): hardware = specification on the 58, Sail different on 17 cases, the
  same as in batch B minus case 15; seeds 1 to 50 of the five variants: 250 / 250 on Sail and on the hardware with
  `GEN_SAIL`, 250 / 250 without, `GEN_TIMER` 50 / 50, specification 60 / 60; Lab: 8 agreements without a discrepancy,
  RVFI monitor 69 / 69.
