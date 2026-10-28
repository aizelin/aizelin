# ADR-0002 — Silicon target: ECP5 FPGA first, ASIC later

[Français](ADR-0002-cible-fpga-ecp5.md) · **English** — translation; the French document remains the reference.

- Status: accepted
- Date: 2026-10-09

## Context
“Synthesised into logic gates” may mean netlist simulation, FPGA or ASIC. Proprietary toolchains do not lend themselves to an independent check of the steps.

## Decision
- Main target: **Lattice ECP5** (ULX3S board) with Yosys + nextpnr, entirely open source.
- Every step of the flow comes with a check: formal RTL ↔ netlist equivalence (`eqy` / SymbiYosys), gate-level simulation, a riscv-formal harness on the generated Verilog.
- ASIC (OpenLane 2, sky130 or gf180) as an extended goal (J9).

## Consequences
- (+) A real machine running from J2, with measured gaps.
- (+) The open-source flow provides the equivalence tools needed to close the Yosys gap (T4 in `docs/tcb.md`).
- (−) The size of the core must fit the board's ECP5; PMP, timer and CSRs consume LUTs.
- (−) nextpnr, the bitstream and the hardware remain outside the proof (T5).

## Alternatives rejected
- **ASIC directly**: area, memory and timing constraints from the start, no quick hardware validation.
- **Netlist in simulation only**: no confrontation with hardware.
