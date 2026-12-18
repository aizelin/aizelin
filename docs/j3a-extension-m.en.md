# J3a: M extension (MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU)

[Français](j3a-extension-m.md) · **English** — translation of the French document, which remains the reference.

Done on 2026-10-13/14. First step of J3; chosen because, from reading the pipeline ([gap-analysis.md](gap-analysis.en.md)), it does not touch the refinement proofs of the pipeline (`p4st ⊑ p3st ⊑ pdec ⊑ pinst`, generic in `AbsExec`), only `rv32DoExec` and the last step `KamiRiscvStep.v`. This reading assumption is **confirmed by the build**: no file of `Kami/Ex/Proc*` was modified.

## What changed

| Layer | File (patch) | Change |
|---|---|---|
| Hardware, Kami spec | `Kami/Ex/IsaRv32.v` (`patches/kami/0003`) | `rv32DoExec` handles `opcode_OP` with `funct7 = 1`: MUL, MULH, MULHSU, MULHU (high products on 64 bits after extension), DIV, DIVU, REM, REMU with the edge cases of riscv-coq's `ExecuteM.v` (division by zero, MIN / -1) |
| Processor spec | `processor/KamiRiscvStep.v` (`patches/bedrock2/0002`) | `iset := RV32IM` instead of `RV32I`: the processor now refines `run1 RV32IM` |
| End-to-end theorem | `end2end/End2EndPipeline.v` (`patches/bedrock2/0002`) | instance `bitwidth_iset 32 RV32IM` |
| Bluespec printer | `PP.ml` (`patches/kami/0004`) | sign/zero extensions are annotated with their width: `bsc` refused “Bit vector of unknown size” in `multiply_unsigned(signExtend(x), …)` |
| Bluespec library | `MulDiv.bsv` (`patches/kami/0005`) | divisions and remainders on `n` bits (Kami's version extends to `2n` bits before dividing: a 64-bit divider, 97,606 LUTs, 116 % of an 85k ECP5) |

The order of application is in `scripts/j0-build.sh` (0001, 0003 for Kami; 0001, 0002 for bedrock2) and `scripts/regen-verilog.sh` (0002, 0004, 0005).

## The proof

`kamiStep_sound_case_execNm` and `execNmZ` (`KamiRiscvStep.v`) evaluate by tactics riscv-coq's decoding and Kami's execution for each instruction, then close each goal by a computation on words. With `RV32IM`, riscv-coq's decoder also evaluates `decodeM`: **18 more goals** in `execNm`, plus a goal for an undefined `funct7`, and one more case in `execNmZ` (an M instruction with `rd = 0`, which Kami does not decode).

- **MUL**: closed by `reflexivity` (`Zmod.mul` on both sides).
- **MULH, MULHSU, MULHU**: three lemmas (`mulh_ok`, `mulhsu_ok`, `mulhu_ok`) that bring riscv-coq's `highBits (x * y)` (`bitSlice (x*y) 32 64`) back to the `split2 32 32` of Kami's product modulo 2^64. Ingredients: `bitSlice z 32 64 = (z / 2^32) mod 2^32`, `Z.mul_mod`, and `((P mod 2^64) / 2^32) mod 2^32 = ((P / 2^32) mod 2^32) mod 2^32` (by `lia`).
- **DIV, DIVU, REM, REMU**: Kami and riscv-coq use the same operations (`Zmod.squot`, `udiv`, `srem`, `umod`); the edge-case tests remain to be decided. Kami's case split (`dest_Zeqb`) leaves hypotheses `Zmod.unsigned (krf …) = / <> …` in the context; the tactics `eqb_true_tac`, `eqb_false_tac`, `mdecide`, `mdivrem` use them to evaluate riscv-coq's `Zmod.eqb`. 17 goals (zero, overflow, general for each).

**Known fragility.** The original proof relies on hard-coded goal numbers (`42:`, `40,41:`, `2:`); they are shifted by the addition of the M goals (`61:`, `59,60:`, `2:`, and `43:` in `execNmZ`). A generic block (`all: try (assert_fails …; first [ … ])`) replaces the numbers for the M goals. Any change of Kami's or riscv-coq's decoder may shift these numbers again: the error message will be “Failed to progress” on `mcomp_step_in`.

## Results

- `KamiRiscvStep.vo` and `KamiRiscv.vo` compile with `iset := RV32IM` (≈ 8 min of computation).
- `execLd`, `execLdZ`, `execSt` compile **without modification** under `RV32IM`.
- Full `make processor end2end` green; **`Print Assumptions end2end_lightbulb` = the 3 standard axioms**, unchanged (`PropExtensionality.propositional_extensionality`, `FunctionalExtensionality.functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq`), output archived in [axioms/end2end_lightbulb-rv32im-2026-10-14.txt](axioms/end2end_lightbulb-rv32im-2026-10-14.txt). The end-to-end theorem therefore holds for the processor **with** the M extension.
- The patches, applied in order to pristine files, give back byte for byte the tree that was compiled (checked with `cmp`).
- **Reproduction from a fresh clone** (2026-10-14): `git clone` of `kovarci/RISC-V` (the private repository of the time, now `aizelin/aizelin-riscv`) at commit `986983c`, then `scripts/j0-build.sh`: the four patches apply, full `make` green (58 min of wall time on 6 cores, machine loaded by other tasks), `Print Assumptions end2end_lightbulb` = the same 3 axioms. `scripts/regen-verilog.sh` in this clone gives an identical `Proc.bsv` and a Verilog identical to the character, except `bsc`'s header comments (date).
- **Official architecture tests** on this hardware: 45 / 45 identical to QEMU (see [j2-synthese-ecp5.md](j2-synthese-ecp5.en.md) §3 quater).

### Hardware (regenerated with `scripts/regen-verilog.sh`)

Random differential test (`scripts/rv32i-random.sh`, see [j2-synthese-ecp5.md](j2-synthese-ecp5.en.md) §3 ter), extended to the M instructions with initial values chosen to hit 0, 1, -1, MIN, MAX:

- **Final RTL with M: 2,000 / 2,000 agreeing seeds** (programs of 800 instructions, ≈ 65 M instructions each) against the independent Python interpreter, which implements the eight instructions from the unprivileged RISC-V specification (chap. M); the intermediate variant (64-bit dividers, not kept): 2,300 / 2,300;
- **RTL from before (without M): 0 / 20**: the test does detect the absence.

Synthesis and place and route (ECP5 85k, `scripts/pnr-ecp5.sh`):

| | without M | with M, `2n`-bit dividers | with M, `n`-bit dividers (kept) |
|---|---|---|---|
| `TRELLIS_COMB` | 26,802 (32 %) | 97,606 (**116 %**, does not fit) | 38,122 (45 %) |
| `MULT18X18D` (DSP) | 0 | 10 | 10 |
| Maximum frequency | 35.88 MHz | – | **5.90 MHz** (fails at 35 MHz) |

**The real cost of the M extension as done here: the frequency drops to 5.9 MHz**, because the division is combinational in one cycle (four 32-bit dividers in the execute stage). It is a choice of simplicity: it keeps the pipeline and its proofs intact. The logical next step, if frequency matters, is a multi-cycle divider (Kami's `Divider32` module exists but is wired nowhere); that requires an execute stage that stalls, hence touching the pipeline's proof. The lightbulb program uses no M instruction.

## Trust gaps added or modified (`tcb.md`)

- **T3 (extended)**: `MulDiv.bsv` and the two changes to the printer (`PP.ml`) are covered by no proof. Substitute check: the random differential test. The division code of `MulDiv.bsv` is no longer Kami's original (patch 0005).
- **Specification**: the processor now refines `run1 RV32IM`. The lightbulb program only contains base instructions; the instance `bitwidth_iset 32 RV32IM` is trivial.
