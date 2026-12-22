[Français](README.fr.md) · **English** — translation of the French document, which remains the reference.

**Result of the last attempt (without a board)**: simulation of the serial stream = “Hello from CompCert” in a loop; synthesis and
place and route on LFE5UM5G-85F/CABGA381 complete, the divided clock network reaches 5.90 MHz for a requirement of 3.125 MHz,
`ecppack` produces `system.bit`. `nextpnr` reports an unplaced `uart_tx` pin as long as `UART_PIN` is not provided.

**Simulation of the placed-and-routed netlist (2026-11-07)**: the netlist written by `nextpnr` (`--write`, `UART_PIN=C6`), simulated with the corrected Yosys cell
models, gives the same output as the RTL byte for byte over 12,000,000 cycles; this is not a board trial (pin assignment, clock, physical UART remain to be
tested): [docs/fpga-postpnr-sim.en.md](../../docs/fpga-postpnr-sim.en.md).

**Bitstream round trip**: `scripts/bit-roundtrip.sh system.bit system.config` reads the bitstream back (`ecpunpack`), re-encodes it (`ecppack`) and gets the same bytes; a configuration with one arc removed gives a different bitstream. The meaning of the bits comes from the Trellis database and remains assumed.

**Routed netlist ≡ Yosys netlist**: `python3 scripts/t5-struct.py system.json routed.json` (the latter written by `nextpnr --write`) compares the two netlists at the 3,009 flip-flops, the RAM blocks, the multipliers and the outputs: 0 discrepancy, under the cell semantics described at the top of the script. If `../outils/nextpnr-netlist-check` exists (or `$OUTILS`), the script delegates to it (extra mutants `bbparam`, `bbpin` and `all`); `OUTILS=interne` keeps the internal check. The top module must be named `top` for the internal check (the tool has `--top`).

## Open gap: no board trial

**Nothing of Aizelin has run on a real chip.** The simulation of the routed netlist only covers the logic, assuming the
cell models are right (taken from the Trellis database, rebuilt by reverse engineering). Not exercised: the chip reading
the bitstream, the real timing, the clock, power-on reset, the physical pins and UART (gaps T5 and T10 of
[docs/tcb.md](../../docs/tcb.en.md)).

**Chosen board: ECP5-5G Evaluation Board** (`LFE5UM5G-85F-EVN`), the cheapest 85F board on sale. Aizelin (32 KiB RAM bitstream) uses 49% of
its cells and 24 RAM blocks out of 208; speed grade -8 chip (the fastest ECP5); no port needed; 36 free I/Os (Raspberry
Pi header: 28, PMOD: 8; the voltage of the Raspberry Pi header bank is to be checked); 16 MB SPI flash. No Ethernet, no
microSD, no DDR on the board: modules on the headers replace them.

Prices of 2026-11-16, including VAT, in France:

| Board | Chip | Price | Port | Notes |
|---|---|---|---|---|
| **ECP5-5G Evaluation Board** (Lattice) | LFE5UM5G-85F-8BG381 | **€163.85** at Farnell (€136.54 excl. VAT), €169.10 at DigiKey | none | Farnell: made to order, 6-week manufacturer lead time; DigiKey and Mouser out of stock; `-EVNG` variant (same board) ≈ $190 excl. VAT, in stock at Arrow; 12 V supply and USB cable included |
| Colorlight i9 v7.2 + Ext Board (Muse Lab) | LFE5U-45F-6BG381C | ≈ €75 (price of 2026-11-08) | i9 `.lpf`, `--45k`, `CLK_HZ=3125000` | the cheapest, but 94% full (see below) and speed grade -6: no room for any addition to the processor or the system |
| ECPIX-5 85F (LambdaConcept) | LFE5UM5G-85F | out of stock | yes | Gigabit Ethernet, 512 MB DDR3L, microSD, 8 PMODs, built-in JTAG and USB serial |
| ULX3S 85F (Radiona) | LFE5U-85F-6BG381C | $275 + $18 shipping, VAT extra | yes | SDRAM, microSD, ESP32, ADC; no Ethernet PHY; speed grade -6 |
| OrangeCrab 85F, ButterStick | 85F | ≈ €185 to €290 (price of 2026-11-08) | yes | obsolete, out of stock or more expensive |

Modules for the EVN (rough prices): 3.3 V USB-serial adapter (€3 to €8, `UART_PIN=C6` setup), LAN8720 RMII Ethernet
module (€3 to €6, the Ethernet controller stays in the FPGA), SPI microSD module (€2 to €5), 8-channel sigrok-compatible
logic analyser (€8 to €12).

The 12F and 25F chips (24,288 LUT4) are too small. **Aizelin in a 45F**: trial of 2026-11-08 (`nextpnr-ecp5 --45k
--package CABGA381 --speed 6`, router1, on the current `system.json`, EVN pinout): 41,307 cells out of 43,848 (94%), 24
DP16KD out of 108, routing completed in 70 min (6 min on the 85F; router2 stays stuck on one wire), divided clock at
3.56 MHz for 3.125 MHz required (25 MHz crystal divided by 8). To be redone with the i9 pinout before buying. For more
margin without touching the Verilog or the proofs, synthesis with `-nowidelut` would shrink the combinational division
(≈ 46% of the LUTs): ≈ 32,000 LUTs estimated (73%), extrapolated from isolated modules, not measured. Changing board
requires redoing the serial simulation, the post-route simulation (testbench fixed for 12 MHz: `UART_DIV`, `DIV` in
`tb_top.v`), T5 and the bitstream round trip.

## Board: ECP5-5G Evaluation Board (LFE5UM5G-85F-EVN)

Survey of 2026-10-30, without a board: nothing has been tried on the hardware yet.

- **Clock**: ball A10 receives the 12 MHz of the FTDI chip (FT2232H) when jumper **JP2** is closed; the board has no
  25 MHz oscillator. `hw/rtl/ecp5_top.v` divides by 8: the system runs at 1.5 MHz, and `scripts/fpga-demo.sh` computes
  the serial divider for this frequency (`CLK_HZ=1500000`: 13 cycles per bit at 115,200 baud, 0.16 % off; simulation of
  the serial stream with this divider, `isa-conf`'s Verilog and the verified image: “Hello from CompCert” in a loop). Until
  2026-10-30, the top and the script assumed 25 MHz: the board would have sent at about 55,300 baud instead of 115,200.
- **Serial port** (`UART_PIN`), two set-ups:
  1. `UART_PIN=P3` (bank 6): channel B of the FT2232H, that is a second COM port on the USB cable already plugged in.
     It is not connected to the FPGA as shipped: remove R22 and R23, fit two 0 Ω resistors on R34 and R35, and
     configure channel B as a UART in the chip's EEPROM (FT_Prog, or the free tool `fixFT2232_ecp5evn`), since it is in
     FIFO mode by default.
  2. `UART_PIN=C6` (bank 0): pin 1 of the PMOD connector, wired to the RX input of a 3.3 V USB-serial adapter, ground
     on pin 5. No change to the board. The PMOD is powered by VCCIO0, the voltage of bank 0, which already holds the
     clock A10 in LVCMOS33: check on the board that VCCIO0 is at 3.3 V.

  Example: `UART_PIN=C6 bash scripts/fpga-demo.sh` (the script adds `LOCATE COMP "uart_tx" SITE "C6"` and
  `IO_TYPE=LVCMOS33` to bedrock2's constraints, `ecp5evn.lpf`).
- **Placement** (2026-10-30, `nextpnr-ecp5` alone on the netlist of 2026-10-21 from `fpga-demo.sh`, from before
  `isa-conf`, seed 1): with `uart_tx` on P3 (site X0/Y92/PIOC) as on C6 (X11/Y0/PIOA), place and route complete without
  an unplaced pin; the divided clock reaches 5.94 MHz (P3) and 5.81 MHz (C6), for 1.5 MHz used.
  **Full flow** the same day (`UART_PIN=C6 bash scripts/fpga-demo.sh`, Verilog of `isa-conf2`'s batch A, verified
  image, 16 min): serial simulation at 13 cycles per bit = “Hello from CompCert” in a loop; 42,840 logic cells out of
  83,640 (51 %), 3,007 flip-flops, 24 DP16KD RAM blocks, 15 pins; divided clock at 5.86 MHz; `ecppack` produces
  `system.bit` (890 KB). **Redone on the final Verilog**
  (2026-11-03, `isa-conf2` closed, fresh clone `~/risc-v-fresh17` at `f8d6237`, 11 min): same serial output; 41,307 logic
  cells (49 %), 3,009 flip-flops, 24 DP16KD RAM blocks, 15 pins; divided clock at 5.86 MHz; `system.bit` of 875 KB. This
  is the bitstream of the system with 32 KiB of RAM; it has to be rebuilt from the current Verilog (64 KiB RAM) before any board test.
- **Sources**: openFPGALoader's board list (`ecp5_evn`), the board definition in LiteX (`litex_boards/platforms/lattice_ecp5_evn.py`: `clk12` on A10, `serial`
  with tx on P3 and rx on P2, message about R22/R23/R34/R35 and the EEPROM, PMOD connector), the `ecp5_evn` example of
  Project Trellis (JP2), banks of the balls read in Trellis's database (`iodb.json` of the LFE5UM5G-85F); the board's
  manual (Lattice FPGA-EB-02017) could not be read: to be confirmed before modifying the board.

## Board trial: procedure

Never run on hardware.

1. Jumper JP2 closed (12 MHz clock on A10), 12 V adapter on socket J37, mini-USB cable (J2) to the PC.
2. Bitstream: `UART_PIN=C6 bash scripts/fpga-demo.sh` (or `P3`), which produces `$OUT/fpga/system.bit`
   (`scripts/demo.sh` first for the image: `$OUT/program?.hex`).
3. Programming through channel A of the FT2232H (JTAG) with openFPGALoader, which knows the board as `ecp5_evn`:
   `openFPGALoader -b ecp5_evn system.bit` loads the FPGA's SRAM (lost at power-off),
   `openFPGALoader -b ecp5_evn -f system.bit` writes the SPI flash. Under Windows, or in WSL after `usbipd attach`.
4. Reading: serial terminal at 115,200 baud, 8N1, on the COM port of the adapter (C6 set-up) or of channel B (P3
   set-up, EEPROM reconfigured). Expected: “Hello from CompCert” in a loop, and LEDs 0 to 5 changing with every
   character.
