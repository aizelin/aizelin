# Simulation of the placed-and-routed board netlist

[Français](fpga-postpnr-sim.md) · **English**

A step taken in place of part of the board trial (ECP5-5G Evaluation Board, not received yet). It answers the question: does the circuit `nextpnr`
produces for the LFE5UM5G-85F, once placed and routed, do what the RTL does? **Yes, in simulation** (2026-11-07): same output-pin transitions (LEDs,
serial port, SPI, light bulb) over the first 300,000 cycles, and **the same complete output, byte for byte (2,798 bytes, “Hello from CompCert” in a
loop), over 12,000,000 cycles of the 12 MHz clock**.

Reproduction: `HEXDIR=<folder of program?.hex of the verified image> scripts/fpga-postpnr-sim.sh` (replayed in one go on 2026-11-08: 14 min, 3.6 GB for the Verilator compilation, 16 messages compared; tools
in `scripts/fpga-postpnr/`). Simulated top: `top` of `hw/rtl/ecp5_top.v` (12 MHz clock divided by 8, bedrock2's `system`, `mkTop` from the final
`isa-conf2` Verilog, verified image, `UART_PIN=C6`, 41,307 logic cells, divided clock at 5.86 MHz).

## Method

`nextpnr-ecp5 --write routed.json` writes the netlist after place-and-route; Yosys reads it back (`read_json`, `write_verilog`) and Verilator simulates it
with Yosys 0.33's ECP5 cell models (`share/yosys/ecp5/cells_sim.v`, `DP16KD` completed by `scripts/mk-dp16kd-sim.py`, `MULT18X18D` by
`eqy/mult18x18d-model.v`). **These models do not read `nextpnr`'s format correctly**: taken as they are, the routed netlist does not restart (two output
transitions, then nothing). The table lists the defects found and the fix for each (`scripts/fpga-postpnr/`).

| Cell | Defect | Fix |
|---|---|---|
| `TRELLIS_COMB`, `CCU2` mode | `wire FCO = …` declares a local wire that hides the output: carries are cut | `assign FCO = …` (`patch_cells.py`) |
| `TRELLIS_FF` | the `SD` parameter is ignored: with `SD=0` (2,030 flip-flops) the data is on pin `M`, with `SD=1` on `DI` (read off the netlist, not from a document) | `Q <= (SD=="0") ? M : DI` (`patch_cells.py`) |
| `TRELLIS_IO` | `B` is an always-driven `inout`: the model writes the top's inputs; `DCCA` missing | models `TRELLIS_IO_IN`, `TRELLIS_IO_OUT`, `DCCA` (`io_model.v`) |
| `DP16KD` | constant control pins are not connected, their value is carried by the `*MUX` parameters (`"0"`, `"1"`, the pin name, `"INV"`): the model read `CEA` as 0, port A was dead | explicit connections (`fix_dp16kd.py`) |
| `TRELLIS_COMB` | `IS_Z1` is not written by `nextpnr`, while 6,355 cells use `FXA`/`FXB` (LUT6 multiplexer): evaluated as LUT5s | `IS_Z1=1` (`fix_z1.py`) |
| `TRELLIS_COMB` | unconnected inputs `A`..`D` are **1**: `nextpnr` disconnects constant LUT inputs and rewrites `INITVAL` as if they were 1 (Yosys' `CCU2C` with `INIT0=96aa` and `C0=0`, `D0=1` become `66aa`, those with `C0=D0=1` stay `96aa`); 89,199 ties | tied to 1 (`fix_z1.py`) |
| parameters | `DATAMUX_*`, `C*MUX` (multipliers), etc., which the models do not declare | removed (`strip_params.py`): no effect in the configuration used (combinational multipliers, `C=0`) |

The second-to-last row (unconnected inputs are 1) was established by the session preparing the formal routed ↔ Yosys equivalence (T5); the `IS_Z1`
defect and the `DP16KD` pins were found by comparing the routed netlist with the pre-routing one.

## What this result says, and does not say

- The pre-place-and-route netlist (`synth_ecp5`) gives exactly the RTL trace; so does the post-place-and-route netlist. Routing therefore does not change the
  behaviour seen on the pins, **under the cell models' assumptions**.
- Assumptions not checked against silicon: an undriven input is 1 (Project Trellis / `nextpnr` convention, deduced here from the netlist), the
  meaning of `SD`, `DCCA` behaviour without `CE`, block-RAM behaviour (`scripts/mk-dp16kd-sim.py`).
- A simulation is not a proof: the equivalence tool under way for routing is T5's (`docs/tcb.md`); both results rest on the same cell-model assumptions.
- Nothing here covers the real pin assignment (`UART_PIN`), bank 0's voltage, the FTDI chip's 12 MHz clock (JP2), the physical UART, power-up or
  programming (`openFPGALoader`): that remains to be done on the board (`hw/fpga/README.en.md`).
