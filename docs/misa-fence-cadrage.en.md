# Scoping: `misa` and `fence` in the specification and the hardware

[Français](misa-fence-cadrage.md) · **English** — translation of the French document, which remains the reference.

2026-10-28. Scoping written before the work (sections 1 to 4, unchanged); the project owner started it the same day, on a single branch, with the variant “`MXL` = 1, extensions I and M”. What was done, and how it departs from the scoping (including the U bit of `misa`, forgotten by the variant `0x40001100`): section 5.

## 1. The finding

The executable specification ([spec-executable.en.md](spec-executable.en.md) §6) found two instructions that the platform of the theorems makes fail, whereas the hardware executes them:

| Instruction | Hardware | Specification | Consequence |
|---|---|---|---|
| `fence` (pred/succ) | nop (rule `wbNmZ`, pc + 4) | riscv-coq's primitive `fence`, `False` in `MinimalMMIO`: platform failure | riscv-arch-test's `fence-01` and the `fence`s of the random programs are outside the specification |
| reading `misa` (0x301) | `0xFFFFFFFF` (`rv32CsrRead`, default branch: class “ones”) | `misa` is “free” in `CsrSpec.ccls_of` (`Extensions` not modelled): platform failure | the ten `privilege` tests that take a trap are outside the specification (their handler reads `misa`) |

The theorems are not wrong: a platform failure excludes the execution, and no program of the system (kernel, stubs, two CompCert binaries) executes `fence` or reads `misa`. It is a coverage limit and, for `misa`, a deviation of the hardware from the ISA: `0xFFFFFFFF` is not a legal value (the ISA asks for 0, “not implemented”, or a real `MXL` and real extensions).

## 2. `fence`: a nop in the platform

**Change.** `PrivPlatform.interpret_priv`: `Fence _ _` → `postF tt s` (like `sfence.vma`, already a nop: `CsrSpec.sat_sfence_nop`). `MinimalMMIO` and T-user stay unchanged.

**Proofs to redo.**
- T-priv (`KamiRiscvStep.v`, 11,263 lines after gluing in `KamiCsr.v`): the execution case of a `fence` currently goes through the transfer from T-user, where it is contradictory (the “fence and CSR” goal of `execNm`, `docs/j3b-zicsr-traps.md` §1). A real proof is needed: the hardware retires a valid `fence` through `wbNmZ` (rd = 0), pc + 4, without effect on registers or memory. It is the shape of the other instructions without a write; the template exists (`sat_sfence_nop`, case `nop_word`).
- `SpecExec`: `exec_action` refuses `Fence`; it must be added at the `exec_priv` level and `exec_priv_sound`/`exec_priv_outcome` redone (small).
- Kernel: nothing (the proofs only use `fence` as an instruction without effect, `KernelConf2.NAPS`).

**Hardware.** Unchanged.

**Estimated cost.** One to two days, mostly for the T-priv case (builds of `KamiRiscvStep.v` of several tens of minutes); then full verification in a fresh clone.

**Gain.** `fence-01` executable by the specification; `GEN_SPEC` of `gen.py` becomes useless; one exclusion fewer in T-priv.

## 3. `misa`: two options

**Option A, without touching the hardware.** The specification reads `misa` like the hardware: `0xFFFFFFFF`, writes ignored. In `PrivPlatform.regs_get`, `MXL` = 3 and `Extensions` = 2^26 − 1 do give `(3 << 30) | ext` = `0xFFFFFFFF`; `regs_set` ignores them. `ccls_of MISA` goes from “free” to a readable class. To redo: `CsrSpec` (the class “ones” assumes `getCSR c = Return (-1)` syntactically, `getCSR_ones`, which is not the case of `MISA`, read by fields; and `MXL` is also used by `mstatus`, whose lemmas assume `MXL` = 1), then the CSR case of T-priv. **Drawback**: the specification enshrines a value that is illegal for the ISA; QEMU and the hardware then diverge on the tests that test the extensions from `misa`.

**Option B, ISA-conformant.** `misa` reads 0 (“not implemented”), writes ignored. Hardware: add `kcsr_MISA` to the list that reads 0 in `rv32CsrRead` (`patches/kami/0007`), regenerate the Verilog. Specification: `MXL` and `Extensions` read 0 and frozen, `ccls_of MISA` in a class “read 0, write ignored” (the current class “zero” makes a write trap, as for `mhartid`). To redo: `CsrSpec`, the CSR case of T-priv, and the lemmas of `mstatus` if `MXL` is involved. **Variant**: read `0x40001100` (`MXL` = 1, I and M), more informative, same cost.

**Estimated cost.** Two to four days for either option, including regenerating the Verilog (option B), a full rebuild of the `processor` folder and of the kernel, and the verification in a fresh clone.

**Gain.** The ten `privilege` tests that take a trap become executable by the specification; with option B, the hardware becomes ISA-conformant on `misa`.

## 4. Recommendation

Start with `fence` (hardware unchanged, local proof), then `misa` with option B. Each step on its own branch, verified from a fresh clone before merging. If time runs short, `fence` alone already brings most of the coverage; `misa` is mostly about conformance.

## 5. Implementation (branch `misa-fence`)

**`fence`, in riscv-coq rather than in the privileged platform.** The scoping planned a nop in `PrivPlatform.interpret_priv`, leaving `MinimalMMIO` and T-user unchanged. The base specification is patched instead (`patches/riscv-coq/0002`): `ExecuteI` translates `Fence pred succ` into `Return tt`, like `Fence_i`. The primitive `fence` is therefore never called any more, neither by T-user nor by T-priv, and `SpecExec` has nothing to change. It is the ISA's semantics for this core: a single hart, without cache or reordering of accesses, where `fence` orders nothing that is not already ordered. The price is one more deviation from upstream riscv-coq (T2, already patched for the PMP by `0001`).

**`misa` = `0x40101100`** (`MXL` = 1, extensions I and M, and the U bit; 1,074,794,752). The scoping's variant, `0x40001100`, forgot the U bit (bit 20): the ISA sets it to 1 when user mode exists, which is the case of this core since J3b/A3.1 (`mret` to U, traps from U, PMP in U mode). The S bit stays at 0 (no S mode), like the bits of the absent extensions (A, C, F, D, H…).
- Hardware (`patches/kami/0013`): `kcsr_MISA` (0x301) in `rv32CsrRead`, value `rv32MisaVal` written by concatenation (`0x401` on 12 bits, `0x01100` on 20 bits), to stay below the `nat` literals the Bluespec printer can write. Writes remain ignored, as for every address `rv32CsrWrite` does not list.
- Specification: `PrivPlatform.regs_get` reads `Extensions` = `0x101100` (1,052,928); `MXL` is already 1. `setCSR MISA` is already `Return tt` in riscv-coq.
- CSR proofs: `misa` moves from the “free” class to the class `COnes` of `CsrSpec.ccls_of`, whose value read becomes `ones_val c` (`0x40101100` for `misa`, −1 for the others); `sat_getCSR_ones` replaces `getCSR_ones` (reading `misa` goes through fields, not through a syntactic `Return`); in `KamiCsr`, the table `class_ok` also checks the value read, and `read_model` handles `misa` separately.

**QEMU without H.** With `misa` = `0x40001100` (first attempt), the ten `privilege` tests that take a trap diverged from QEMU: the handler of `arch_test.h` reads the H bit (bit 7) of `misa` to choose the width of the trap signature, and QEMU 8.2 enables H by default. The old `0xFFFFFFFF` therefore agreed by accident (H at 1 on both sides). `scripts/arch-test.sh` now runs QEMU with `-cpu rv32,c=false,h=false`: 14 `privilege` tests out of 15 agree again, the fifteenth (`misalign-jal-01`) still only differing by an absolute address.
