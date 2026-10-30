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
(the user's choice), `wfi` without effect (permitted).

## 3. Order and cost

Batch A first (a few hours, including the build and the verification from a fresh clone), then B, then C (one to two
days), each merged after verification. Accepted by the user on 2026-10-30 (“Yes, isa-conf 2”). Adding a field to the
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
