# J9: ASIC study of the core (sky130, open flow)

[Français](j9-asic.md) · **English** — translation of the French document, which remains the reference.

A study only: no fabrication, no purchase. Measured on 2026-10-30, branch `j9-asic`.

## 1. Purpose and scope

Milestone J9 of the plan called for "OpenLane 2, sky130 or gf180, gate-level simulation; output: a GDS that passes DRC/LVS". Without a foundry (item C5 of the end-of-project plan), it is reduced to a **study**: take Aizelin's core through an open RTL → GDS flow with an open PDK, measure cells, area, frequency, power and DRC/LVS status, and say what these figures imply for fabrication on a shuttle.

**Input.** The Verilog that `bsc` generates from the Kami processor (`scripts/regen-verilog.sh`), the one used by the tests and the ECP5 synthesis: `mkTop.v` (the pipelined processor `p4mm` and the memory-interface FIFOs) and `mkBramInst.v` (instruction memory). Two instruction-memory sizes exist:

- `IADDR=10` (2^10 words, 4 KiB), the default of `hw/rtl/generated`, used by the ECP5 synthesis (`scripts/pnr-ecp5.sh`, ≈ 49,700 LUT4, 5.8 MHz);
- `IADDR=12` (2^12 words, 16 KiB), used by the demonstration and by the **final theorem** (`KHw.hw_system` is about `p4mm` with 2^12 instruction words and 2^15 bytes of RAM, `docs/tcb.en.md`, J8 entry of 2026-10-25).

The study covers both: `IADDR=12` is the core of the proven system, `IADDR=10` is for the comparison with the ECP5. The logic is the same; only the index width and the memory size change.

## 2. Tools

| Tool | Version | Role |
|---|---|---|
| LibreLane | 3.0.16 (`01ddb25`) | RTL → GDS flow (successor of OpenLane 2, FOSSi Foundation) |
| PDK | sky130A, open_pdks `8afc834…` (pinned by LibreLane, downloaded by ciel) | `sky130_fd_sc_hd` cells, `sky130_sram_macros` SRAM macros |
| Yosys, OpenROAD, Magic, Netgen, KLayout | those of the Nix environment of LibreLane 3.0.16 (versions in §5) | synthesis, place and route, DRC, LVS |
| nix-portable | v012 | Nix environment without administrator rights |

**Why LibreLane rather than OpenROAD-flow-scripts.** Both chain Yosys and OpenROAD. LibreLane's "Classic" flow runs by default the end-of-flow checks that J9's "output" is about: DRC by Magic **and** by KLayout, LVS by Netgen, XOR comparison of the Magic and KLayout GDS, antenna checks, STA on nine corners. LibreLane also pins the PDK version it has qualified (`librelane/pdk_hashes.yaml`), downloads it with ciel, and integrates macros (LEF, GDS, `.lib` views, Verilog model) by configuration alone.

**Why sky130.** The most widely used open PDK, with OpenRAM SRAM macros shipped in the PDK (`sky130_sram_macros`) and past and current shuttles (§8). GF180MCU (wafer.space shuttles) and IHP SG13G2 would have been possible; not measured, the study sticks to LibreLane's default PDK.

**Installation without `sudo`** (`scripts/asic-setup.sh`): the WSL account has no password-less `sudo`, and Docker is not installed. nix-portable runs Nix in a user namespace (`bwrap`) with a store in `~/asic-tools/.nix-portable`; the binaries come from the FOSSi Foundation cache (public key in `scripts/asic-env.sh`). The nix-portable digest is pinned as recorded at the first download (the release page publishes none). Everything is under `~/asic-tools`, nothing under `/tmp` (`TMPDIR` is redirected there).

## 3. Partition: what is counted

The demonstration system (bedrock2's `system.v`, corrected by `scripts/fix-system-ram.py`) consists of `mkTop` (the core) and a bench: 2^15 bytes of RAM (32 KiB, four byte banks read by `$readmemh`), CLINT, serial transmitter, SPI and GPIO. The core itself contains two memories:

| Memory | Where | Size | Treatment in the study |
|---|---|---|---|
| register file (32 × 32) | `mkTop`, 1,024-bit register `proc_m4_rf` | 128 bytes | **counted in the core**, as flip-flops (as on the ECP5) |
| branch target buffer (BTB), stage registers, CSRs | `mkTop` | (flip-flops counted in §5) | **counted in the core**, as flip-flops |
| instruction memory | `mkBramInst` (bsc `RegFile`, 2^IADDR × 32, synchronous read through the `bram_data` register; one read port used out of five) | 4 KiB (`IADDR=10`) or 16 KiB (`IADDR=12`) | **PDK SRAM macros placed in the core layout**: 2 or 8 × `sky130_sram_2kbyte_1rw1r_32x512_8` (OpenRAM, 683.1 × 416.54 µm each, i.e. 0.2845 mm²) |
| system RAM | `system.v`, outside `mkTop` | 32 KiB | **not laid out**: area estimated only, 16 macros of 2 KiB (4.55 mm²); byte enables through `wmask0` |

Why macros: as flip-flops, 16 KiB is 131,072 bits, about 131,000 sky130 `dfxtp` (≈ 20 µm² each, plus the read multiplexer): of the order of 3 to 4 mm² for the instruction memory alone, more than the core. Why the 2 KiB macro: it is the most used of the sky130 OpenRAM macros (Caravel shuttles), with two ports (one write, one read), which avoids any assumption on mutual exclusion between the initial-load write and the fetch read. The OpenRAM repository also offers a 16 KiB macro (`sky130_sram_16kbyte_1rw1r_32x4096_8`), outside the sizes it declares supported (1, 2 and 4 KiB): not used.

The wrapper (`scripts/asic-bram.py`) keeps the interface of `mkBramInst`: writes through port 0 of the macro selected by the high-order index bits, reads through port 1; the bank read is remembered in `sel` (1 to 3 bits), the macro output is presented in the cycle after the read (`pend`) and then held in `hold` (32 bits), like `bram_data`: 34 to 36 flip-flops in the wrapper, against 32 (`bram_data`) in the generated `mkBramInst`. The rest of `mkTop.v` and `FIFO2.v` are taken **as `bsc` generates them**.

## 4. Method

**Partition check, before any flow** (`scripts/asic-sim.sh`, bench `hw/asic/sim/tb_bus.v`, Verilator 5.020). The demonstration system (corrected `system.v`, RAM loaded with the image `program0..3.hex`, identical to `proofs/kernel/KImageWords.v` according to `hex-to-coq.py --check`) is simulated twice, with the `mkBramInst` from `bsc` and then with the wrapper and the behavioural model of the macros shipped in the PDK. The bench prints every processor request on the bus (cycle, direction, address, mask, data) and every character of the output port. Over 3,000,000 cycles with `IADDR=12`: **509,274 requests (274,960 reads, 234,314 writes) and 703 characters ("Hello from CompCert" repeated), identical line by line**, whether the undefined values of the OpenRAM model (output outside its validity window) are simulated as 0 or as 1, with no warning of simultaneous read and write at the same address. Checking the check: with a naive wrapper that reads the macro output directly (without the `hold` register), the logs diverge from the first request after the 4,096 program words are loaded (cycle 4,193).

This check corrected the first version of the wrapper: the OpenRAM model does not keep its output beyond the cycle after the read, whereas `bsc`'s `bram_data` register keeps it until the next read.

**Flow** (`scripts/asic-flow.sh`, configuration `hw/asic/core12/config.json`): LibreLane's "Classic" flow, from the Verilator lint check to DRC, LVS and timing checks, with no step removed except the two named in §9. Configuration choices and what motivated them:

- **Clock period of 120 ns** (8.33 MHz). Pre-placement STA gives a critical path of 100.5 ns at the typical corner (tt, 25 °C, 1.80 V), 211 ns at the slow corner (ss, 100 °C, 1.60 V) and 61 ns at the fast corner (ff, −40 °C, 1.95 V): the combinational division, as on the ECP5. LibreLane only stops on typical-corner violations (`TIMING_VIOLATION_CORNERS = *tt*` for sky130); 120 ns was meant to leave a typical-corner margin after routing. The other corners' slacks are reported as they are (§5).
- **Resizing at the typical and fast corners only** (`RSZ_CORNERS`): with all nine corners, post-clock-tree timing optimisation tried to close the slow corner's ≈ 90 ns violation, impossible without changing the RTL, and ran endlessly. The fast corner stays in the list for hold repair.
- **Floorplan**: two rows of four macros, at the bottom (orientation N) and at the top (orientation FS, flipped), read outputs facing a 900 µm-high central band where the standard cells go; die of 3.075 × 1.895 mm. Two earlier floorplans failed global routing (overflow after 50 iterations): two columns of four macros around a central channel of 500 then 700 µm (1.99 × 2.06 then 2.23 × 2.28 mm). A congestion map (OpenROAD global routing with `-allow_congestion`) showed about 11,000 overflowing GCells in the central band, on the wires of the flip-flop register file (`proc_m4_rf`, 1,024 bits and its read multiplexers); with the top and bottom rows only 222 remained, grouped in the gap between two macros.
- **Placement density of 22%** (`PL_TARGET_DENSITY_PCT`): at 35%, with the global-routing capacity margin reduced to 15%, detailed routing still had 117,229 violations (shorts on met1 and met2) after its first optimisation iteration. The heavily connected logic needs spreading; the central band allows it. Global routing is allowed to finish with residual congestion (`GRT_ALLOW_CONGESTION`), detailed routing resolves it.
- **No re-routing after antenna repair** (`DRT_ANTENNA_REPAIR_ITERS = 0`): the incremental re-route after diode insertion stalled on a single core for more than an hour. Antennas are repaired at global routing only; the remaining violations are counted (§5).
- **Macro power**: `PDN_MACRO_CONNECTIONS = proc_m1_bram\.ram.* VPWR VGND vccd1 vssd1` (top-level nets, then the macro pins).

## 5. Results

Core `core12` (2^12-word instruction memory), Verilog of `main` at commit `626a9ea` (regenerated on 2026-10-30 at `476bf77`, same hardware; `mkTop.v` without comments `c330a467…`), LibreLane 3.0.16, sky130A `8afc834…`. The Verilog of `main` has changed since (`isa-conf2` batches A and B, merged at `ce13eca` and `4023c4a`; batch C is still to come): the figures below do not cover it. These batches touch traps and CSRs, not the division; the order of magnitude should not move, but this is not measured.

**Synthesis** (Yosys 0.62, ABC, `sky130_fd_sc_hd`): 40,095 cells, including 2,841 flip-flops (`dfxtp`) and 8 SRAM macros; 0.399 mm² of standard cells, of which 0.060 mm² of flip-flops.

**After place and route** (OpenROAD 2026-02-17):

| Measure | Value |
|---|---|
| Die | 3.075 × 1.895 mm = **5.83 mm²** (core 5.73 mm²) |
| SRAM macros (8 × 2 KiB) | 2.28 mm² (39% of the die) |
| Logic cells (excluding fill, taps and diodes) | ≈ 52,900: 36,199 combinational, 2,841 flip-flops, 1,055 inverters, 12,040 timing-repair buffers, 725 clock-tree cells |
| Standard-cell area | 0.580 mm², of which 0.058 mm² of tap cells (`tapvpwrvgnd`); utilisation 16.8% |
| Physical cells added | 684,935 `decap`, 60,746 `fill`, 46,275 `tapvpwrvgnd`, 1,248 antenna diodes |
| Routing | 5.30 m of wire, 487,516 vias; **0 violations** from the detailed router (13 iterations: 75,842 → 0) |
| Antennas | 523 nets still violating after routing (repair at global routing only, §4) |
| Electrical rules | 24,510 max-slew, 877 max-capacitance and 61 max-fanout violations (not repaired: resizing at the tt and ff corners only, long wires on a 3 mm die) |
| Estimated power (typical corner, OpenROAD's default activity, 8.33 MHz) | **6.7 mW**: 5.4 mW internal, 1.1 mW switching, 0.15 mW leakage |
| GDS | written by Magic (182 MB after removing the orphan sub-cells) and by KLayout; XOR comparison of the two: **0 differences** |
| KLayout DRC (PDK deck `sky130A_mr.drc`, complete GDS, inside of the SRAM macros included) | **0 violations** (`scripts/asic-drc.sh`, 19 min, 1 GB); checking the check: a GDS of two met1 rectangles 0.05 µm apart gives one `m1.2` violation |
| Magic DRC | **partial** (2026-11-05, §9): by 100 µm tiles on the lightened GDS and without the inside of the SRAM macros; 360 `li.6` violations, all due to the lightening; the DRC of the full layout exceeds 19 GB (memory and swap) |
| LVS (Netgen) | **not done**: Magic's extraction works on the same layout (writing the LEF alone exceeded 7.5 GB) |
| KLayout LVS (the PDK's `sky130.lvs` deck, `scripts/asic-lvs.sh`, lightened variant `NOFILL=1`, §9) | **the netlists match** (2026-11-05): 111 top-level pins, all cell subcircuits and the `mkTop` core; SRAM macros as black boxes; without the decap, fill and tie cells, the diodes and `or4b_2` (limits in §9) |
| Gate-level simulation of the routed netlist (`scripts/asic-gatesim.sh`) | **identical to the RTL** over 3,000,000 cycles: 509,274 requests and 703 characters, SRAM-model `x` at 0 or 1 |

**Timing** (OpenSTA after RC extraction, requested period 120 ns, `nom_*` corners):

| Corner | Critical path | Setup slack | Frequency reached | Hold slack |
|---|---|---|---|---|
| typical (tt, 25 °C, 1.80 V) | 140.4 ns | −17.2 ns | **7.3 MHz** | +0.16 ns |
| slow (ss, 100 °C, 1.60 V) | 282.7 ns | −157.0 ns | 3.6 MHz | +0.44 ns |
| fast (ff, −40 °C, 1.95 V) | 88.4 ns | +33.7 ns | 11.6 MHz | +0.01 ns |

The frequency reached is the inverse of (period − slack). The critical path starts at a pipeline flip-flop and ends at another one through the combinational division; it grows from 100.5 ns before placement to 140.4 ns after routing, because of the wires (3 mm-wide die). With the `min_*` and `max_*` corners (parasitic spread), the worst typical corner gives −20.2 ns. Hold is violated only at the `max_ff` corner (−0.004 ns).

## 6. Comparison with the ECP5

| | ECP5 LFE5UM5G-85F ([j2-synthese-ecp5.en.md](j2-synthese-ecp5.en.md), [j3b-zicsr-traps.en.md](j3b-zicsr-traps.en.md)) | sky130, this study |
|---|---|---|
| Instruction memory | 2^10 words, in distributed RAM (2,560 `TRELLIS_DPR16X4`) or in block RAM depending on the synthesis | 2^12 words, 8 SRAM macros |
| Core logic | 49,371 LUT4, 2,837 flip-flops, 10 `MULT18X18D` multipliers (`mkTop` alone) | 36,199 combinational cells and 2,841 flip-flops after routing (multiplier in cells); 0.40 mm² after synthesis |
| Frequency | 5.8 MHz (complete system placed and routed) | 7.3 MHz at the typical corner, 3.6 MHz at the slow corner, 11.6 MHz at the fast corner |
| Limiting factor | the combinational division | the combinational division, then the wires |

The two targets compare only in order of magnitude: a LUT4 is not a standard cell, the ECP5 multiplier is a hard block, and the ECP5 frequency is nextpnr's at a single corner. What they share: the frequency is set by the one-cycle division (patch `kami/0005`, n-bit-wide divider), hence the "multi-cycle divider" item in `PLAN.en.md`. The flip-flops match exactly: 2,841 − 36 (wrapper: `sel`, `pend`, `hold`) = 2,805 = 2,837 − 32 (`bram_data`).

## 7. Outside the proofs, and limits

**Nothing in this milestone is covered by the theorems.** The final theorem (`KHw.hw_system` and its companions, `docs/tcb.en.md`) is about the Kami processor `p4mm`; between it and the GDS there are, as for the ECP5:

- the Kami → Bluespec → Verilog extraction (gap **T3**), unchanged;
- synthesis by Yosys (gap **T4**), here the one in LibreLane's environment, with the `sky130_fd_sc_hd` library and ABC;
- placement, clock tree, routing and GDS generation by OpenROAD, Magic and KLayout: same nature as gap **T5** (nextpnr for the ECP5); none of these tools is verified;
- the `mkBramInst` wrapper in SRAM macros (`scripts/asic-bram.py`), written here, and the OpenRAM macros themselves (layout, behavioural model, `.lib` timing): checked by simulation only (§4);
- the end-of-flow checks (Magic and KLayout DRC, Netgen LVS, OpenSTA timing) are unproven verification tools too; a "clean" DRC or LVS is not a proof.

**No gap in `docs/tcb.md` is closed or opened**: T4 and T5 already say "synthesis and place and route are not verified"; J9 adds a second, technology-level instance without changing what is assumed of the proven hardware.

**Limits of the study.** The system around the core is not laid out: the 32 KiB RAM, CLINT, serial transmitter, SPI and GPIO of `system.v`, I/O pads, power ring and ESD protection (§3 gives only the area of the RAM as macros). Timing and power come from STA and OpenROAD's estimate on the PDK libraries, without electrical simulation or measured activity; the SRAM macro has a single timing library (TT, 1.8 V, 25 °C), reused for all corners. No silicon test, obviously.

**J9's "output" is only partly reached.** The GDS passes the KLayout DRC and the XOR comparison, but **the Magic DRC was only done by tiles, on the lightened layout and outside the inside of the macros (§9), and the Netgen LVS was not done**: on this layout (850,000 instances, including 685,000 decap cells filling a die at 17% utilisation; 5.3 m of wire), Magic exceeds the machine's memory (13 GB plus 8 GB of swap, shared with two other sessions). The LVS was done with KLayout instead (2026-11-05, §9), in a lightened variant and with the SRAM macros as black boxes: neither the power connections of the fill cells, nor the devices of the tie cells, diodes and `or4b_2`, nor the inside of the macros are compared. Equivalence between the routed netlist and the RTL is established in simulation only (§5), on one program, as for the ECP5. There also remain 523 nets with antenna violations (repair at global routing only) and the slew and capacitance violations of §5: a layout for fabrication would need them repaired, and a positive timing margin at the typical corner (period of about 145 ns, or a multi-cycle divider).

## 8. Fabrication

Nothing was ordered. Orders of magnitude read on 2026-10-30 on the services' pages (public prices, subject to change; no quote was requested):

| Service | Process | Area offered | Public price | Published schedule |
|---|---|---|---|---|
| [Tiny Tapeout](https://www.tinytapeout.com/specs/analog) | sky130A ("SKY 26a–c" shuttles); also IHP and GF180 | tile of about 160 × 100 µm ([FAQ](https://tinytapeout.com/faq/)), a few tiles per project | €70 per tile ("Analog specs" page); a single copy of the shared chip per project | depends on the shuttle |
| [wafer.space, GF180MCU Run 3](https://www.crowdsupply.com/wafer-space/gf180mcu-run-3) | GF180MCU (180 nm, 5 metal layers) | full slot 3.93 × 5.12 mm (20.14 mm²), half 9.9 mm², quarter 1.94 × 2.53 mm (4.90 mm²); 1,000 bare dies per slot | full $7,000 (early bird, closed on 2026-09-30) then $8,000; quarter $2,000 then $3,000; COB packaging + $1,500 | GDS due by 2026-12-16, delivery announced for Q2 2027 |
| chipIgnite (Efabless, Caravel) | sky130 | 10 mm² user area | $9,750 in 2021 (100 packaged chips) | Efabless closed in early 2025 ([eeNews Europe](https://www.eenewseurope.com/en/tiny-tapeout-sees-industrial-boost-as-it-recovers-from-efabless-closure/)); no equivalent offer checked here |

Tiny Tapeout expects about half the density on GF180 compared with sky130 ([wafer.space](https://tinytapeout.com/news/wafer-space-partnership/)): a sky130 area roughly doubles on GF180, and the sky130 OpenRAM SRAM macros do not exist as such on GF180 (GF180MCU ones would be needed).

**What the measured area implies.** The core alone is 5.83 mm² on sky130, of which 2.28 mm² of SRAM. The demonstration system also needs the 32 KiB RAM (16 macros of 2 KiB, 4.55 mm² without channels) and its peripherals: about 11 mm² without pads, more than Caravel's user area (10 mm²). For Tiny Tapeout, the core alone is some 360 tiles of 160 × 100 µm: outside the spirit of the service, made for projects of one to a few tiles. On GF180MCU, at half the density, the core and RAM would need of the order of 20 mm²: a full wafer.space slot (20.14 mm²) would be tight, provided GF180 SRAM macros are available and the floorplan is tighter than this one (17% standard-cell utilisation, chosen so that routing passes easily). Ways to shrink it: register file in latches or in multi-port SRAM, multi-cycle divider, better macro placement.

## 9. Reproduction

From Windows: `MSYS_NO_PATHCONV=1 wsl -d Ubuntu-24.04 -- bash <script>`; everything is built under `~` (ext4). Inputs outside the repository: the Verilog generated with `IADDR=12` (`GEN_OUT=hw/rtl/generated-iaddr12 IADDR=12 scripts/regen-verilog.sh`), a `program0..3.hex` image (`scripts/demo.sh`) and bedrock2's `system.v` (`deps/bedrock2/processor/integration/system.v`).

```bash
bash scripts/asic-setup.sh                                   # tools and PDK in ~/asic-tools (once)
GEN=<Verilog> IMG=<image> SYSV=<system.v> bash scripts/asic-sim.sh        # partition: identical bus
GEN=<Verilog> CFG=core12 TAG=j9 bash scripts/asic-flow.sh                 # flow up to XOR; writes hw/asic/core12/resultats.txt
RUN=~/j9-work/asic/core12/runs/j9 bash scripts/asic-drc.sh                # KLayout DRC of the GDS
NL=<routed netlist> GEN=<Verilog> IMG=<image> SYSV=<system.v> bash scripts/asic-gatesim.sh   # gate-level simulation
```

LibreLane steps skipped by `asic-flow.sh`: `KLayout.Render` (PNG thumbnail; fails on a GDS with several top cells), `Magic.WriteLEF` and `Odb.CheckDesignAntennaProperties` (abstract view of the core, useless here, more than 7.5 GB); the flow stops after `Checker.XOR`. Durations on this machine (6 threads, 13 GB shared, 3 threads for LibreLane): synthesis about 15 min, placement and clock tree about 35 min, global and detailed routing about 1 h, end of flow 15 min, KLayout DRC 19 min, gate-level simulation 10 min. The summary `hw/asic/core12/resultats.txt` contains neither dates nor paths: two identical runs give the same text.

**LVS with KLayout (2026-11-05).** `RUN=<LibreLane run> NOFILL=1 bash scripts/asic-lvs.sh` (about 1 h 25 with `ASIC_JOBS=2`, 9 GB). The layout is the pruned GDS from `Magic.StreamOut`; the schematic is the routed netlist `final/pnl/mkTop.pnl.v`, converted to SPICE by `hw/asic/lvs/verilog2spice.py` (buses expanded, concatenations read most significant first, pins in the order of the library's `.subckt`). The PDK's `sky130.lvs` deck is read and run unchanged by `hw/asic/lvs/sky130_macro.lvs`, which only adds `blank_circuit` for the SRAM macros and the comparer limits (`max_depth` 64, `max_branch_complexity` 100,000; no effect on the final result, kept). Settings: `scale` and `convert_subckts` true, `schematic_simplify` true, `net_only` false, `combine`, `purge` and `purge_nets` false, `verbose` false (the comparison stays silent for more than an hour). Result of the seventh attempt: "Congratulations! Netlists match", exit code 0. Verified from a fresh clone (2026-11-05, `git clone` then commit `b0ed0e2`, 113 min of which 109 of comparison): same SPICE (digest `7397559e…`), same verdict.

*Lightened variant (`NOFILL=1`, `hw/asic/lvs/drop_fill.py`).* From the layout and the schematic are removed the 747,033 decap (`decap_*`), fill (`fill_*`) and tie (`conb_*`) instances, the antenna diodes (`diode_*`) and the `or4b_2` cells (64): for the last three types the deck does not extract some devices from the layout (polysilicon resistors, diode, high-threshold P transistors), and their circuits stay `NoMatch`. So that the layout stays the same apart from these devices, each removed instance is replaced in the top cell by its N-well (otherwise the well splits into 13,568 islands and `VPB` comes loose from `VPWR`) and, for the diodes, by its metal (`li1`, `mcon`, metal 1): the shape of their pin joins two wire segments of one net, and without it 205 nets were cut (322 diodes). The full variant was not carried through. **What is therefore not checked:** the power connections of the decap and fill cells; that the tie cells are wired; the existence and connection of the antenna diodes and of the 64 `or4b_2` (their nets are still compared, not their devices); the inside of the SRAM macros (OpenRAM: an LVS of the macro alone, out of reach here). What is checked: all other cells, their wiring to each other and to the macros (the 93 pins of each macro, paired by name), the 111 top-level pins, the N-wells.

*Pitfalls.* An empty macro is deleted from the schematic by the simplification, with its instances: the dummy subcircuit carries one capacitor per pin (the simplification also removes pins whose net has no device), which `blank_circuit` then empties, under both spellings of the name (the SPICE reader upper-cases names); pins left floating in all instances (the 32 `dout0` outputs of each macro, unconnected) are dropped from the schematic, since the macro's layout has none; a failing circuit (`NoMatch`) makes the comparison of the calling circuit be skipped (`mkTop` "Skipped"); the report `mkTop.lvsdb` can be re-read with `pya.LayoutVsSchematic.read` and `xref()`, which avoids redoing the comparison to diagnose.

**Reference run.** It was done in pieces, as debugging went and as the shared memory forced stops: synthesis from run `j9`, placement and global routing from `j9v`, detailed routing and GDS from `j9w`, XOR from `j9x`, each piece restarting from the previous one's final state (`INIT` option of `asic-flow.sh`), with the final configuration. The fresh-clone verification redoes everything in one go.

**Verified from a fresh clone** (2026-11-02/03: `git clone` of `j9-asic` from GitHub at commit `4becc71`, in `~/j9-work/fresh`). `scripts/asic-sim.sh` gives the same bus log again (digest `cbe0105e…`); `scripts/asic-flow.sh` in one go from scratch (synthesis included, 3 threads) gives the same synthesis netlist (`f7a4d575…`), the same detailed-routing trajectory (75,842 → 0 violations), the **same routed netlist and the same DEF, byte for byte** (`8d2874c2…`, `a14eeb0a…`), a summary `hw/asic/core12/resultats.txt` **identical** line by line and an XOR without differences; `scripts/asic-drc.sh`: 0 violations. The two GDS files differ in their bytes (a GDS carries its write date). Duration: about 3 h of flow (interrupted by the PC going to sleep), 19 min of DRC.

**Magic DRC by tiles (2026-11-05).** `bash hw/asic/drc/run_tiles.sh` (under WSL) after `hw/asic/drc/tile_gds.py`; results in `hw/asic/drc/magic-tuiles-resultats.txt`. On the full layout Magic exceeds the memory (§5); on the lightened LVS GDS (`~/lvs-work/out9/mkTop.gds`, 99,039 instances, 172 MB) it reads it in 97 s with 2.4 GB, but the check (`drc catchup`) of a `box` window does not complete (200 µm: more than 41 min, 3.2 GB; 40 µm: more than 20 min), since Magic has everything to recheck after the read. The method that works: KLayout cuts the GDS into 589 tiles of 100 µm with 4 µm overlap (`tile_gds.py`, 16 s); Magic (the PDK's `drc(full)` style, version 8.3 revision 623) checks each tile in its own process (`magic_tile.tcl`, `ulimit -v` 4 GB, 2 processes in parallel, under 3.3 GB of memory in all) and only the errors whose centre lies in the tile's core are kept. The 229 tiles that touch no macro take 2 to 3 s each. The 8 SRAM macros (39 % of the area) block Magic (one tile did not finish in 25 min): for the 360 tiles that touch one, the macro instances are removed from the layout before cutting (`-rd blank=`), the metal laid above them staying. Total duration: about 25 min.

*Result:* **360 violations, all of rule `li.6`** (local-interconnect minimum area < 0.0561 µm², squares of 0.17 × 0.17 µm). **All lie within the footprint of a cell removed by the lightening** (319 `or4b_2`, 40 `conb_1`, 1 `fill_2`); on the 45 macro-free tiles that carry some (560 raw lines, Magic duplicates), the same cutting of the **unlightened** GDS gives **0 violations**: they are artefacts of the lightening, not of the design. No other rule is violated over the 589 tiles. The check on the unlightened GDS was not redone for the tiles next to macros (same pattern, same cells).

*What this DRC does not cover:* the inside of the 8 SRAM macros and their junction with the rest (macros removed; see the next paragraph); the rules between the removed decap, fill, tie and diode cells and their neighbourhood (the KLayout DRC of the full GDS, 0 violations, covers them); errors with a dimension above the 4 µm overlap (density or antenna rules, not checked by this deck); errors cut by a tile edge are assigned to the tile of their centre. A "clean" Magic DRC of the layout to be fabricated therefore remains to be done on a bigger machine.

*SRAM macro alone.* Magic's DRC on the PDK's OpenRAM file (`sky130_sram_2kbyte_1rw1r_32x512_8.gds`, hierarchy kept, no tiling) completes in 502 s with at most 4.3 GB of memory: **2,235,078 violations** of 30 rules, of which 2,181,378 in the bit-cell array (most hit rules: `diff/tap.9`, `li.1`, `licon.8`, `poly.8`, `diff/tap.1`, `licon.5a`). These are Magic's ordinary rules applied to a memory layout designed for the foundry's own memory-cell rules (`poly.8` explicitly names the "SRAM core transistor"); this result is neither an error of our flow nor an agreement of the foundry: it only says that Magic's DRC cannot validate these macros and that only their supplier can. The figure was not matched against a list of PDK waivers.

## 10. core10: 2^10-word instruction memory

Measured on 2026-11-28, run `j9c`. **The flow runs to the end (step 59, `Checker.XOR`) but is not clean**: the detailed router leaves 45 DRC errors. The result gives an order of magnitude for the area and power of the core with the 4 KiB of instructions of the ECP5 synthesis; it is not a layout to fabricate.

**Input and configuration.** Same tools (LibreLane 3.0.16, sky130A `8afc834…`), same memory wrapper (`scripts/asic-bram.py`) and same clock period (120 ns) as for `core12`. Generated Verilog from the frozen copy `verif/formal/gen/` (regenerated on 2026-11-03, later than the one in §5; `mkTop.v` without comments `ad4fe64c…`), instruction memory of 2^10 words in 2 SRAM macros of 2 KiB side by side at the bottom of the floorplan. Configuration `hw/asic/core10/config.json`: die of 1,900 × 1,300 µm, placement density 22 %, congestion tolerated at global routing (`GRT_ALLOW_CONGESTION`), antennas not repaired (`GRT_REPAIR_ANTENNAS` false, `DRT_ANTENNA_REPAIR_ITERS` 0), routing up to met5. Command: `GEN=$PWD/verif/formal/gen CFG=core10 TAG=j9c bash scripts/asic-flow.sh`; summary `hw/asic/core10/resultats.txt` (`scripts/asic-report.py`, same format as the one for `core12`).

**Results** (`core12` repeated from §5):

| Measure | core10 (`j9c`) | core12 |
|---|---|---|
| Die | 1.9 × 1.3 mm = **2.47 mm²** (core 2.41 mm²) | 5.83 mm² (core 5.73 mm²) |
| SRAM macros | 2 × 2 KiB: 0.569 mm² (23 % of the die) | 8 × 2 KiB: 2.28 mm² (39 %) |
| Standard cells (logic, taps, clock, diodes) | 76,494, 0.531 mm², i.e. 28.8 % of the area outside the macros | 100,383, 0.580 mm², 16.8 % |
| of which | 35,963 combinational, 2,837 flip-flops, 1,108 inverters, 10,310 timing-repair buffers, 601 clock-tree cells, 25,675 tap cells, no diode | 36,199, 2,841, 1,055, 12,040, 725, 46,275, 1,248 diodes |
| After synthesis (Yosys) | 0.396 mm² of standard cells | 0.399 mm² |
| Cells, fill and decap included | 432,742 | 846,072 |
| Routing | 5.06 m of wire, 492,958 vias | 5.30 m, 487,516 vias |
| **Detailed-router DRC errors** | **45** | 0 |
| Magic/KLayout XOR differences | 0 | 0 |
| Antennas | 1,353 nets in violation (1,874 pins) | 523 nets |
| Max slew, max capacitance, max fanout | 23,211, 947, 59 violations | 24,510, 877, 61 |
| Estimated power (OpenROAD, default activity) | 3.58 mW: 2.59 internal, 0.95 switching, 0.037 leakage | 6.7 mW |

**Timing** (OpenSTA after RC extraction, requested period 120 ns, `nom_*` corners):

| Corner | Setup slack | Frequency reached | Hold slack |
|---|---|---|---|
| typical (tt, 25 °C, 1.80 V) | −20.1 ns | **7.1 MHz** | +0.282 ns |
| slow (ss, 100 °C, 1.60 V) | −161.2 ns | 3.6 MHz | +0.875 ns |
| fast (ff, −40 °C, 1.95 V) | +31.7 ns | 11.3 MHz | +0.037 ns |

The frequency reached is the inverse of (period − slack). Worst typical corner (`max_tt`): −23.8 ns; worst corner of all (`max_ss`): **−167.2 ns**; 192 paths in setup violation, sum of the negative slacks −5,301.6 ns. Hold: −0.087 ns at the `max_ff` corner, 2 paths in violation.

**Routing errors.** The 45 detailed-router errors are short circuits (`Short`) on met5, between a signal net and VPWR or VGND. Their number goes from 44,335 (iteration 0) to 279 (iteration 12) and then to 45 (iteration 62). A trial with `RT_MAX_LAYER` set to met4 (`j9d`, met5 reserved for the power grid) gave a worse routing, about 900 violations: it is abandoned and the setting is not in the configuration.

**Comparison with `core12`.** The die is 42 % of the area of `core12` (2.47 against 5.83 mm²): 2 SRAM macros instead of 8, for logic of the same order (2,837 flip-flops and 35,963 combinational cells against 2,841 and 36,199). At the nominal typical corner, 7.1 MHz against 7.3 MHz; at the worst typical corner, −23.8 ns of slack against −20.2 ns; at the slow corner, 3.6 MHz in both cases. The comparison does not separate the effect of the memory size from that of the Verilog (regenerated in between) or of the floorplan.

**Accepted deviations.**

- Antennas not repaired, neither at global routing nor at detailed routing: 1,353 nets in violation, against 523 for `core12` (repair at global routing only).
- Placement density of 22 %: standard cells occupy only 28.8 % of the area outside the macros, to spread out highly connected logic (same choice as `core12`, §4).
- Congestion tolerated at global routing: detailed routing must absorb it, and leaves 45 errors here.
- Negative setup slack at the typical and slow corners (120 ns period not met) and negative hold slack at the `max_ff` corner, as for `core12`.

**Limits.**

- **45 routing DRC errors unresolved**: the layout is not clean as far as the router is concerned. The XOR comparison with no difference only says that Magic and KLayout write the same GDS, not that this GDS respects the rules.
- The `j9d` trial (met4 ceiling) improves nothing.
- The measurement covers neither the KLayout DRC of the full GDS, nor the LVS, nor the gate-level simulation of the routed netlist: not done for `core10`, unlike `core12` (§5, §9).
- Same outside-the-proofs status as the rest of section 7; no gap of `docs/tcb.md` is changed.
