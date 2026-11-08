# ADR-0003 — Compilers: bedrock2 for the kernel, CompCert for the rest

[Français](ADR-0003-compilateurs.md) · **English** — translation; the French document remains the reference.

- Status: accepted
- Date: 2026-10-09

## Context
- bedrock2 → RISC-V is already linked by proof to riscv-coq, but bedrock2 is a low-level language, not standard C.
- CompCert (3.18 at the time of writing) compiles C to RISC-V with a proof of semantic preservation, but its `Asm` semantics is not linked to riscv-coq. It assumes RV IMFD and the hard-float ABI (ILP32D), without a libc. Its free version is limited to non-commercial uses.

## Decision
- The **kernel** is written in bedrock2 (compiler theorem already plugged into the ISA spec).
- The **user programs** are freestanding C compiled by CompCert.
- The CompCert Asm ↔ riscv-coq bridge is handled in two stages: a **translation validator** per program in J6 (a Coq decoder from riscv-coq compares the final binary with CompCert's `.s`), then a general theorem in J7 if the cost is reasonable.
- Until it is closed, the gap is listed in `docs/tcb.md` (T7, T8, T9).

## Consequences
- (+) An end-to-end theorem for the kernel without waiting for the CompCert bridge.
- (+) Standard C to write the user programs.
- (−) Two compilation chains to maintain, two calling conventions to reconcile (T9).
- (−) The CPU has no F/D while CompCert assumes ILP32D: integer programs only.
- (−) A licence constraint for any commercial use.

## Alternatives rejected
- **CompCert everywhere**: forces building the bridge before any end-to-end theorem.
- **bedrock2 only**: no semantic gap, but no “mainstream” compiler.

## Addendum (2026-11-08)

The consequence “two calling conventions to reconcile (T9)” is moot: the two conventions never meet through a function call. The kernel (bedrock2) is only entered by `ecall`, a protocol defined by the three functions of `sw/user/sys.s`. T9 reduces to the contract of those functions with CompCert's ABI, checked in Rocq on the registers side, and to the C → binary link (T8); see [t9-abi.en.md](../t9-abi.en.md). The body of this decision (accepted on 2026-10-09) is unchanged.
