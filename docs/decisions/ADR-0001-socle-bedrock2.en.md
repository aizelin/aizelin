# ADR-0001 — Start from the bedrock2 foundation

[Français](ADR-0001-socle-bedrock2.md) · **English** — translation; the French document remains the reference.

- Status: accepted
- Date: 2026-10-09

## Context
We need a RISC-V processor described in Coq/Rocq, proved equivalent to an ISA specification, and a proved compiler targeting the same specification. Writing that from scratch amounts to person-years.

The repository mit-plv/bedrock2 already brings together: a 4-stage Kami processor (`p4mm`), the proof that it refines the riscv-coq specification, a proved bedrock2 → RISC-V compiler (`compiler.Pipeline.compiler_correct`), and an end-to-end theorem (`end2end_lightbulb`) for the lightbulb demo.

## Decision
We first reproduce this foundation (J0–J1), then extend it (J3+). Kami is only used through bedrock2's vendored copy (`deps/kami`), at the commit bedrock2 pins, never on its own.

*Correction of 2026-10-09*: we had written that Kami's `rv32i` branch “requires Coq 8.12”. That is what its README says, but it is out of date: bedrock2's CI builds `deps/kami` (`rv32i` branch, recent commits) with Rocq 9.2. The real constraint is therefore “use the commit pinned by bedrock2 with the toolchain of bedrock2's CI” (see `env/versions.env`).

## Consequences
- (+) A proved chain CPU → ISA spec → compiler from the start.
- (+) The effort goes to the extensions a microkernel needs, not to redoing what exists.
- (−) We inherit design choices (pipeline, MMIO interfaces) and bedrock2's maintenance pace, presented by its authors as work in progress.
- (−) The foundation handles neither interrupts, nor modes, nor isolation: that is precisely J3–J5.

## Alternatives rejected
- **Kôika**: a verified circuit compiler, with an RV32I core, but no proof of equivalence with an ISA specification; it would have to be written. More modern (Coq 8.18), much more proof.
- **Everything from scratch**: the most instructive, the longest.
