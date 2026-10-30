# J9: ASIC study of the core (sky130, open flow)

[Français](j9-asic.md) · **English** — translation of the French document, which remains the reference.

A study only: no fabrication, no purchase. Measured on 2026-10-30, branch `j9-asic`.

## 1. Purpose and scope

Milestone J9 of the plan called for "OpenLane 2, sky130 or gf180, gate-level simulation; output: a GDS that passes DRC/LVS". Without a foundry (item C5 of the end-of-project plan), it is reduced to a **study**: take Aizelin's core through an open RTL → GDS flow with an open PDK, measure cells, area, frequency, power and DRC/LVS status, and say what these figures imply for fabrication on a shuttle.

**Input.** The Verilog that `bsc` generates from the Kami processor (`scripts/regen-verilog.sh`), the one used by the tests and the ECP5 synthesis: `mkTop.v` (the pipelined processor `p4mm` and the memory-interface FIFOs) and `mkBramInst.v` (instruction memory). Two instruction-memory sizes exist:

- `IADDR=10` (2^10 words, 4 KiB), the default of `hw/rtl/generated`, used by the ECP5 synthesis (`scripts/pnr-ecp5.sh`, ≈ 49,700 LUT4, 5.8 MHz);
- `IADDR=12` (2^12 words, 16 KiB), used by the demonstration and by the **final theorem** (`KHw.hw_system` is about `p4mm` with 2^12 instruction words and 2^15 bytes of RAM, `docs/tcb-full.en.md`, J8 entry of 2026-10-25).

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

## 5. Results

## 6. Comparison with the ECP5

## 7. Outside the proofs, and limits

**Nothing in this milestone is covered by the theorems.** The final theorem (`KHw.hw_system` and its companions, `docs/tcb-full.en.md`) is about the Kami processor `p4mm`; between it and the GDS there are, as for the ECP5:

- the Kami → Bluespec → Verilog extraction (gap **T3**), unchanged;
- synthesis by Yosys (gap **T4**), here the one in LibreLane's environment, with the `sky130_fd_sc_hd` library and ABC;
- placement, clock tree, routing and GDS generation by OpenROAD, Magic and KLayout: same nature as gap **T5** (nextpnr for the ECP5); none of these tools is verified;
- the `mkBramInst` wrapper in SRAM macros (`scripts/asic-bram.py`), written here, and the OpenRAM macros themselves (layout, behavioural model, `.lib` timing): checked by simulation only (§4);
- the end-of-flow checks (Magic and KLayout DRC, Netgen LVS, OpenSTA timing) are unproven verification tools too; a "clean" DRC or LVS is not a proof.

**No gap in `docs/tcb.md` is closed or opened**: T4 and T5 already say "synthesis and place and route are not verified"; J9 adds a second, technology-level instance without changing what is assumed of the proven hardware.

**Limits of the study.** The system around the core is not laid out: the 32 KiB RAM, CLINT, serial transmitter, SPI and GPIO of `system.v`, I/O pads, power ring and ESD protection (§3 gives only the area of the RAM as macros). Timing and power come from STA and OpenROAD's estimate on the PDK libraries, without electrical simulation or measured activity. No silicon test, obviously.

## 8. Fabrication

Nothing was ordered. Orders of magnitude read on 2026-10-30 on the services' pages (public prices, subject to change; no quote was requested):

| Service | Process | Area offered | Public price | Published schedule |
|---|---|---|---|---|
| [Tiny Tapeout](https://www.tinytapeout.com/specs/analog) | sky130A ("SKY 26a–c" shuttles); also IHP and GF180 | tile of about 160 × 100 µm ([FAQ](https://tinytapeout.com/faq/)), a few tiles per project | €70 per tile ("Analog specs" page); a single copy of the shared chip per project | depends on the shuttle |
| [wafer.space, GF180MCU Run 3](https://www.crowdsupply.com/wafer-space/gf180mcu-run-3) | GF180MCU (180 nm, 5 metal layers) | full slot 3.93 × 5.12 mm (20.14 mm²), half 9.9 mm², quarter 1.94 × 2.53 mm (4.90 mm²); 1,000 bare dies per slot | full $7,000 (early bird, closed on 2026-09-30) then $8,000; quarter $2,000 then $3,000; COB packaging + $1,500 | GDS due by 2026-12-16, delivery announced for Q2 2027 |
| chipIgnite (Efabless, Caravel) | sky130 | 10 mm² user area | $9,750 in 2021 (100 packaged chips) | Efabless closed in early 2025 ([eeNews Europe](https://www.eenewseurope.com/en/tiny-tapeout-sees-industrial-boost-as-it-recovers-from-efabless-closure/)); no equivalent offer checked here |

Tiny Tapeout expects about half the density on GF180 compared with sky130 ([wafer.space](https://tinytapeout.com/news/wafer-space-partnership/)): a sky130 area roughly doubles on GF180, and the sky130 OpenRAM SRAM macros do not exist as such on GF180 (GF180MCU ones would be needed).

## 9. Reproduction
