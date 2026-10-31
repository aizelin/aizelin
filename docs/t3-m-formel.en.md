# T3 — The M extension as compiled by `bsc`, verified against the ISA (2026-10-31)

[Français](t3-m-formel.md) · **English**

**Starting point.** Gap **T3** of [tcb-full.en.md](tcb-full.en.md) — the Kami → Bluespec → Verilog extraction is not proven — carries two changes made here and covered by tests only: the Bluespec printer extended for the M instructions (`patches/kami/0004`) and the dividers of `MulDiv.bsv`, Kami's library, brought from width 2n back to width n (`patches/kami/0005`, without which the 64-bit divider did not fit on the ECP5); the check was the random differential test of the eight M instructions against an independent interpreter (`scripts/rv32i-random.sh`). This document describes the formal verification of the M datapath **as `bsc` compiles it**: `scripts/formal-m.sh`, files in `verif/formal/`.

## 1. What is verified

The wrapper `verif/formal/MCheck.bsv` takes the `funct7 == 7'h1` branch of the execution expression that Kami's printer writes in `Proc.bsv` (rule `execNm`: Kami's `rv32DoExec` semantics for M, with the ISA's special cases — division by zero, overflow −2^31 / −1 — that Kami writes itself), re-parenthesised but with the same sub-expressions, calling the functions of the patched `MulDiv.bsv` exactly as `Proc.bsv` does. It is compiled by the same `bsc` as `mkTop.v` (`scripts/regen-verilog.sh`); the resulting Verilog shows the same translation as in `mkTop.v`: 128-bit multipliers on the extended operands of which one half is kept, signed division realised as the unsigned division of the absolute values followed by the restoration of the sign, unsigned `/` and `%` as they are.

Property (`verif/formal/m_props.v`): for every `funct3` and all 32-bit operands `a`, `b`, the result equals the reference written from chapter M of the RISC-V manual: `mul`, low 32-bit product; `mulh`, `mulhsu`, `mulhu`, upper half of the 64-bit product of the extended operands (signed, mixed, unsigned); `divu`, `remu`; `div` and `rem` **truncated towards zero, remainder with the sign of the dividend**, written by their definition — quotient of the absolute values carrying the product of the signs, remainder of the absolute values carrying the sign of the dividend —; division by zero (quotient all ones, remainder equal to the dividend) and overflow (quotient −2^31, remainder 0) according to the ISA's table. The module is combinational: a bounded check of depth 1 is exhaustive. **Proven** in one second (`m_prove`). Counter-proof: `remu` replaced by `divu` is refuted (`m_mut`).

### 1 bis. The same property on the copy inlined in `mkTop.v`

The generated Verilog does not call the wrapper: `bsc` inlines the M expression into the `execNm` rule of `mkTop.v`, with the pipeline registers. `verif/formal/top_m_props.v`, inserted into `mkTop.v` by `scripts/formal-system.sh` (task `top_m_prove` of `verif/formal/top.sby`), states the same ISA reference directly on it: when `execNm` fires on an M instruction (opcode OP, `funct7 = 1` read in the `rawInst` field of the d2e structure), the value deposited into the e2w queue equals the ISA function of the `val1` and `val2` fields of the structure (Kami's `d2ePack` layout). Every processor state is admitted: the property is combinational and a bounded check of depth 1 is exhaustive. **Proven** in 8 seconds on the whole `mkTop.v`; counter-proof: the first remainder (`%`) of `mkTop.v` turned into a division, refuted (`top_m_mut`).

## 2. The definition of signed division

The reference writes signed division by its definition rather than with Verilog's signed `/` and `%` operators (truncating semantics, that of the ISA): with those operators, the solver has to compare two 32-bit dividers of different structures and does not finish (five minutes without a verdict, likewise for a shared 64-bit multiplier compared with a 32-bit multiplier: the low product therefore has its own multiplier in the reference). The definition does not depend on the width: `verif/formal/divdef.v` confronts it with Verilog's signed operators for every non-zero divisor outside overflow, **exhaustively at 8 and 12 bits** (`m_divdef8`, under a second; `m_divdef12`, 23 s). This is not a 32-bit proof of the definition, which is the textbook one; it is the guard against a writing error.

## 3. Patch 0005 did not change the function

`verif/formal/MulDivW.bsv`, a width-`N` wrapper of the four division and remainder functions of `MulDiv.bsv`, is compiled with the patched `MulDiv.bsv` and with the original one (that of the Kami commit pinned by bedrock2, read with `git show`), and `verif/formal/muldiv_miter.v` compares the two Verilog files for every selector and every non-zero divisor: **equal at 8 bits** (`m_patch8`, 7 s) **and at 12 bits** (`m_patch12`, 537 s; a long task, run with `LONG=1`). Mathematical reason, valid at every width: extending the operands to 2n bits, dividing, then truncating gives the same result as dividing at n bits; the only case where 2n-bit division differs from n-bit division is the overflow −2^(n−1) / −1, whose quotient 2^(n−1) truncates to −2^(n−1), which n-bit division gives as well — and which Kami treats separately anyway. At 32 bits, the direct comparison of the original `MulDiv.bsv` with the reference does not finish (64-bit and 32-bit dividers).

## 4. What this says, and what it does not say

Says: the M expression that Kami's printer writes (patch 0004) and the patched `MulDiv.bsv` library (0005), compiled by `bsc`, compute the ISA's M semantics for all operands — these two unproven changes of the chain are now covered by a proof on their datapath, and no longer by random testing alone. The chain of the M extension becomes: M semantics of riscv-coq ⇐ Coq proof (bridge, `patches/bedrock2/0002`) ⇒ Kami's `rv32DoExec` ⇐ this check ⇒ `bsc`'s Verilog. And the same equality holds on the copy inlined in `mkTop.v` (§1 bis): it is indeed the deployed Verilog that computes the ISA for the eight M instructions, whatever the state of the pipeline. Does not say: (1) anything about the rest of the extraction (fetch, decoding, CSRs, pipeline, `bsc`'s scheduler): **T3 remains open**, mitigated on the M extension; (2) at 32 bits, the definition of signed division and the identity of the patch are mathematical facts, checked at reduced width only; (3) anything about the link between the fields of the d2e structure and the architectural registers (operands read, bypass): that is the rest of the pipeline.

## 5. Reproduction

```
scripts/formal-m.sh                      # in a built clone (hw/rtl/generated/work/bsv/MulDiv.bsv from regen-verilog.sh)
GEN=<regen-verilog.sh directory> KAMI=<pinned Kami repository> OUT=<directory> LONG=1 scripts/formal-m.sh
```

Tools: `bsc` (`~/bsc-src/inst`), SymbiYosys and yices (`~/formal-tools/inst`). Tasks (`verif/formal/m.sby`): `m_prove`, `m_mut`, `m_divdef8`, `m_divdef12`, `m_patch8` (one minute in all), `m_patch12` with `LONG=1` (nine minutes); in `scripts/formal-system.sh` (`verif/formal/top.sby`, without `bsc`, on the `mkTop.v` of `GEN`): `top_m_prove`, `top_m_mut`. Output: `OUT/mkMCheck_formal.v` (the Verilog compiled by `bsc`, extended with the properties), `OUT/mkMulDivW_*.v`, `OUT/m_<task>/`.

**Verified from a fresh clone** (`~/t3-fresh`, shallow clone of `t3-m-formel` at commit `890e492`, patched `MulDiv.bsv` of `~/risc-v-fresh15`, pinned Kami `9217329`): the five default tasks with the expected result — `m_prove`, `m_divdef8`, `m_divdef12`, `m_patch8` `PASS`, `m_mut` `FAIL` — in under a minute; `m_patch12` (`LONG=1`) passed once in the working tree, 537 s.
