# sky130 PDK: `.lib` timing against SPICE simulation (2026-11-10)

[Français](pdk-temps.md) · **English**

Complements [reduire-la-confiance.en.md](reduire-la-confiance.en.md) (§ sky130 PDK), where the **logic function** of the cells was checked (`scripts/pdk-cell-check.py`) but not their **timing**. Here: for the ten most used combinational cells of the ASIC core, the propagation delay and output slew of the `.lib` (corner `tt_025C_1v80`) are compared with an ngspice simulation of the extracted layout of the cell using the PDK's BSIM4 models. No axiom added; no line of [tcb.en.md](tcb.en.md) changed (the `.lib` stays assumed, the link is better characterized).

## Numbered verdict

**The tt `.lib` agrees with the PDK models to within 25 % on each of the 624 simulated points (median error 2.2 %, mean 3.8 %, maximum 24.0 %, at most 104.8 ps)**, provided it is compared with a cell extracted from the layout *with its parasitic capacitances and resistances* ([pdk-timing.txt](trust-reduce/pdk-timing.txt)). Separately: **delays** (312 points) maximum 14.4 %, median 1.2 %; **output slews** (312 points) maximum 24.0 %, median 4.1 %. No cell outside tolerance; points on the `.lib` grid nodes (312) and off-grid (312, bilinear interpolation as in STA) give the same picture (maximum 24.0 % and 20.0 %, medians 2.0 % and 2.5 %).

| Cell | Instances | Points | Max error | Median error |
|---|---:|---:|---:|---:|
| `clkdlybuf4s25_1` | 4,347 | 24 | 12.6 % | 2.0 % |
| `or2_2` | 3,493 | 48 | 15.0 % | 2.7 % |
| `nand2_2` | 3,185 | 48 | **24.0 %** | 6.3 % |
| `nor2_2` | 2,861 | 48 | 20.5 % | 5.7 % |
| `a22o_2` | 2,706 | 96 | 11.2 % | 0.0 % |
| `buf_4` | 2,604 | 24 | 13.6 % | 4.1 % |
| `o211a_2` | 2,269 | 96 | 8.5 % | 1.6 % |
| `xnor2_2` | 2,209 | 96 | 18.2 % | 5.4 % |
| `clkbuf_4` | 1,965 | 24 | 11.5 % | 2.5 % |
| `a221o_2` | 1,894 | 120 | 5.8 % | 0.0 % |

These ten types make up **27,533 of the 49,808 combinational instances (55.3 %)** of `mkTop.pnl.v` (final routing of the J9 study, `core12`); the full ranking heads [pdk-timing.txt](trust-reduce/pdk-timing.txt). The other 796,930 instances are filler, decoupling and tap cells (`decap_3`, `tapvpwrvgnd_1`, `fill_1/2`), 2,843 flip-flops (`dfxtp_2/4`), 1,793 diodes and 40 `conb_1`, outside this check.

Signed bias (error `lib − spice`, median): delays, falling output edge 0.0 %, rising −1.4 %; output slews, falling 0.0 %, **rising −5.6 %** (the `.lib` is *faster* than SPICE, down to −24 % on `nand2_2`, `nor2_2`, `or2_2`). The error is not zero but it is of the same order for every cell, with no outlier.

### Why the reference is the layout extracted with R and C

The same check, same points, against three SPICE descriptions of the same cell:

| Cell SPICE | Max error | Median error | Sign | File |
|---|---:|---:|---|---|
| `sky130_fd_sc_hd.spice` (schematic, no parasitics) | 118.6 % | 26.3 % | `.lib` slower everywhere | [pdk-timing-schema.txt](trust-reduce/pdk-timing-schema.txt) |
| Magic extraction, **capacitances only** | 50.1 % | 7.8 % | `.lib` slower (`xnor2_2` falling: median +26.5 %) | [pdk-timing-capa.txt](trust-reduce/pdk-timing-capa.txt) |
| Magic extraction, **capacitances and resistances** | **24.0 %** | **2.2 %** | ± (faster for rising slews) | [pdk-timing.txt](trust-reduce/pdk-timing.txt) |

The PDK's schematic SPICE (the one LVS uses) has no diffusion or wiring: it runs 26 % faster than the `.lib` at the median. It is therefore not the right reference for timing, which is what the experiment shows: the `.lib` was characterized on a layout extracted with resistances. The ten extracted `.spice` files are in [trust-reduce/pdk-timing-pex/](trust-reduce/pdk-timing-pex/) so the check can be replayed without Magic.

### The `ss` and `ff` corners against their own models

Same check, same cells and points, with `--corner ss --temp 100 --vdd 1.6` against `sky130_fd_sc_hd__ss_100C_1v60.lib` and `--corner ff --temp -40 --vdd 1.95` against `ff_n40C_1v95.lib` (the extracted layout is the same):

| Corner | Points | Max error | Median error | Signed bias (median) | Out of tolerance | File |
|---|---:|---:|---:|---:|---:|---|
| `ss_100C_1v60` | 624 | 22.9 % (337.7 ps) | 2.8 % | 0.0 % | 0 | [pdk-timing-coin-ss.txt](trust-reduce/pdk-timing-coin-ss.txt) |
| `ff_n40C_1v95` | 624 | 23.4 % (99.4 ps) | 4.9 % | −4.9 % (`.lib` faster) | 0 | [pdk-timing-coin-ff.txt](trust-reduce/pdk-timing-coin-ff.txt) |

Three of the nine corners of J9's STA are therefore checked (`tt_025C_1v80`, `ss_100C_1v60`, `ff_n40C_1v95`); the other six (`ss_n40C_1v76`, `ff_100C_1v95`, `tt_100C_1v80`…) are not.

## What ran

In WSL, ngspice 42 (installed without administrator rights in `~/ext/ngspice`), `sky130.lib.spice` models at corner `tt`, `.temp 25`, 1.8 V, `scale=1e-6`; half an hour for ten cells with three ngspice processes in parallel (1.5 GB each).

```bash
# 1. extract the cell layouts (LibreLane's Magic, ~/asic-tools): capacitances AND resistances
bash scripts/pdk-timing-pex.sh ~/pdk-timing-pex clkdlybuf4s25_1 or2_2 nand2_2 nor2_2 a22o_2 buf_4 o211a_2 xnor2_2 clkbuf_4 a221o_2
# 2. simulate and compare (exit code 0 if all points are within tolerance)
P=~/asic-tools/pdk/ciel/sky130/versions/*/sky130B
LD_LIBRARY_PATH=$(ls -d ~/ext/ngspice/usr/lib/*-linux-gnu) python3 -I scripts/pdk-timing-check.py \
  --spice ~/pdk-timing-pex --lib $P/libs.ref/sky130_fd_sc_hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib \
  --models $P/libs.tech/ngspice/sky130.lib.spice --corner tt --ngspice ~/ext/ngspice/usr/bin/ngspice \
  --ngspice-lib "$LD_LIBRARY_PATH" --cells <mkTop.pnl.v> --top 10 --jobs 3 --work ~/pdk-timing-work
```

Method, point by point:

- **Cells**: the ten combinational types with delay arcs that have the most instances in `mkTop.pnl.v` (counted by the script, ranking printed).
- **Points** (per arc, per state): six (input slew 20-80 %, load) pairs. Three **on grid nodes** of the `.lib` (indices 1, 3, 5 of both axes) and three **off grid**: slews 0.03, 0.12 and 0.45 ns, load at the geometric midpoint of two load nodes (the case that stresses the `.lib`'s bilinear interpolation most).
- **Input**: linear ramp from 0 to 1.8 V whose 20-80 % slew equals the requested slew; rising then falling edge in the same simulation. **Output**: a load capacitor. **Measurements** as the `.lib` defines them: delay from 50 % of the input to 50 % of the output, output slew from 20 % to 80 %.
- **States of the other inputs**: all those that sensitize the arc (the output changes with the input according to the `.lib` function), restricted to the `when` condition of the `timing` group if it has one and to the group's `positive_unate`/`negative_unate` sense (`xnor2`, `mux`: one group per sense); at most four evenly spread states per arc. When the group has no `when`, the `.lib` gives a single value for all these states: it is compared with the [min, max] envelope of the simulated states (error to the nearest bound). **This is weaker than a state-by-state comparison**: a `.lib` value anywhere in the envelope passes.
- **Comparison**: the `.lib` value is interpolated at the same points (bilinear). Tolerance: error ≤ max(25 % × SPICE, 10 ps); the 10 ps floor avoids judging in percent values close to the measurement precision.

### Justification of the tolerance (25 %)

It is chosen as a **separation** threshold, not as an accuracy. The same `.lib` from another corner is a realistic fault (wrong file): tested on the same experiments against the tt SPICE, `ss_100C_1v60` is off by 66 % at the median and `ff_n40C_1v95` by 33 % ([pdk-timing-coins.txt](trust-reduce/pdk-timing-coins.txt)). A 25 % threshold sits below the second and above the tt error (24.0 % at most). **Honesty: the threshold was set after seeing the results of two cells (`nand2_2`, `xnor2_2`, maximum 24 %); the margin to the observed maximum is one point.** Read the medians (delays 1.2 %, slews 4.1 %) as the accuracy of the agreement, and the 25 % as "not another corner, not a `.lib` wrong by a quarter".

## Counter-tests (the check must reject a wrong `.lib`)

On the same simulations ([pdk-timing-mutants.txt](trust-reduce/pdk-timing-mutants.txt), [pdk-timing-coins.txt](trust-reduce/pdk-timing-coins.txt)):

| Falsified `.lib` | Result |
|---|---|
| all values × 1.5 or × 0.6 | **10 cells out of 10 rejected** (119/120 and 114/120 points rejected for `a221o_2`) |
| all values × 1.3 or × 0.77 | **10 out of 10 rejected** (8/24 to 62/96 points rejected per cell) |
| corner `ss_100C_1v60` instead of `tt` | rejected: median error 66.0 %, maximum 127.7 %, all 10 cells out of tolerance |
| corner `ff_n40C_1v95` instead of `tt` | rejected: median error 32.8 %, maximum 50.9 %, all 10 cells out of tolerance |

A 30 % error over the whole `.lib` is therefore seen cell by cell. An isolated error smaller than 25 % on a single arc would not be.

## What this establishes and what it does not

**Establishes.** For 55 % of the combinational cells of the core, the timing of the `.lib` at the tt, ss and ff corners cited (the text below details tt; ss and ff give 22.9 % and 23.4 % at most) (delay and output slew, over the slew and load range of the table: input slews 0.02 to 0.65 ns, loads 1 fF to 0.3 pF depending on the cell) is not arbitrary numbers: an independent simulation of the transistors, with the BSIM4 models the PDK ships and the cell layout, gives the same values to within 25 % (2 % at the median). With the logic function ([reduire-la-confiance.en.md](reduire-la-confiance.en.md)), the consistency `.lib` ↔ PDK models is therefore checked for these cells at this corner.

**Does not establish.**
- That the BSIM4 models describe the fabricated transistors (nor that the layout is manufacturable): irreducible, see "Foundry" in [reduire-la-confiance.en.md](reduire-la-confiance.en.md). Agreement `.lib` ↔ models says nothing about a models ↔ silicon gap.
- The other 112 combinational cell types (44.7 % of the instances), the **flip-flops** (`dfxtp_2/4`, 2,843 instances: clock-to-output, setup and hold not checked) and the special clock cells.
- Other corners and conditions: only `tt_025C_1v80`, `ss_100C_1v60` and `ff_n40C_1v95` are compared with a SPICE of the same corner; the other `.lib` files of J9's STA (nine corners) are not (about 30 min of compute per corner).
- The wiring between cells (interconnect resistance and capacitance are added by the STA tool, not by the `.lib`) nor real waveforms (linear ramp here, purely capacitive load).
- That Magic's extraction is the one used to characterize the `.lib`: it resembles it much better than the schematic (median error from 26 % to 2.2 %), but the original tool and its settings are not known here. The 24 % maxima on the rising slews of `nand2_2`/`nor2_2`/`or2_2` may come from that or from the ngspice version versus the original tool: not separated.
- An isolated error (one arc, one point) below 25 %, nor the state-by-state comparison when the `.lib` has no `when` condition (envelope only).

## Files

- `scripts/pdk-timing-check.py` (run with `python3 -I`, standard library only); `scripts/pdk-timing-pex.sh` (R+C extraction with Magic).
- [trust-reduce/pdk-timing.txt](trust-reduce/pdk-timing.txt): raw output of the reference (R+C), 624 points, cell ranking at the top. [pdk-timing-capa.txt](trust-reduce/pdk-timing-capa.txt), [pdk-timing-schema.txt](trust-reduce/pdk-timing-schema.txt): same experiments, other SPICE descriptions. [pdk-timing-mutants.txt](trust-reduce/pdk-timing-mutants.txt), [pdk-timing-coins.txt](trust-reduce/pdk-timing-coins.txt): counter-tests; [pdk-timing-coin-ss.txt](trust-reduce/pdk-timing-coin-ss.txt), [pdk-timing-coin-ff.txt](trust-reduce/pdk-timing-coin-ff.txt): ss and ff corners against their own models. [trust-reduce/pdk-timing-pex/](trust-reduce/pdk-timing-pex/): the ten extracted cells.
- Pitfalls: Magic needs `PDK_ROOT` = the ciel version folder and `PDK=sky130B`, otherwise `sky130B.tech` is not found. The schematic SPICE writes `w`/`l` as `1e+06u`: `.option scale=1.0e-6` is required. Extracted `.subckt` headers do not list their ports in the schematic SPICE order: the script connects them by name. ngspice 42 takes about thirty seconds to load the models: one deck per cell, one copy of the cell per experiment.
