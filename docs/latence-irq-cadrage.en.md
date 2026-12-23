# Interrupt latency — scoping (2026-11-26)

[Français](latence-irq-cadrage.md) · **English**

> Scoping note dated 2026-11-26, written before the interrupt port: the image now enables the timer interrupt, and `KHw*`, `KHwProg` and `KSafeN` are excluded from the build; current state: [tcb.en.md](tcb.en.md), T16.

Project 17: a proved bound, in clock cycles, from the assertion of the timer IRQ to the first instruction of the handler (then to the process resuming). Scoping only: no proof is touched. Found by `grep` on `main` (e166233).

## 1. What exists
- Cycle bounds: `KBoundSys`, `KBoundDischarge`, `KSafeN` (one character written in `12 (17 + Bk)` steps at N = 3, `Bk` = 3,103 kernel steps, image without interrupts); `KHwCycles.hw_char_cycles` (9 cycles per step) under `Hgap_K`, `Hcyc_mono`, `cyc` (T3).
- Hardware bound: `verif/formal/top_gap_props.v` (`full_gap_prove`): one retirement every 9 cycles (`f_gap ≤ 8`) in `mkTop.v` with the real `system.v`, except unserved addresses (`f_lost`).
- Pipeline progress (T14.2–T14.5): `KHwProg.p4mm_output_progress`; `irqSample` is a `Nondet` rule, not a retirement (`retiring`).
- Co-simulated interrupts (Lab, `scripts/irq-async.sh`): 208/208, 330/330, 416/416 runs agree with the specification; the interrupt replaces the instruction at retirement, except loads and stores (hardware lets them finish: 3 to 33 cycles after the wire). `PrivPlatform.sat_step_irq` allows both outcomes.

## 2. What is missing
- **The theorems exclude interrupts.** The timer wire is an oracle, the shadow machine has `IrqOff` (`KHwCycles`, `KHw.hinv_step`); `tcb.md`: `mip.MTIP` reads 0 on the Sail side. The image never enables interrupts (`boot.s`: `mstatus = 0` before `mret`, no `mie`): there is no IRQ handler. To check: the kernel treats every trap as a `yield` (`mepc + 4`); for an interrupt this would skip the interrupted instruction.
- Pipeline time model: `retb` says "at least one retirement in 9 cycles", nothing about **which** instruction is taken or when `irqSample` fires: the wire → take delay is unbounded in Rocq (measured 3 to 33 cycles in simulation).
- Longest masked path: an interrupt is taken neither inside a handler (MIE = 0, taken at `mret`) nor under a trap in progress: latency = end of the current handler (kernel ≤ `2,466 + 133 · capn` steps, measured ≤ 331) + entry 42 + trampoline 9.
- `mulh`/`div`: combinational in one cycle (M, J3a), hence 1 retirement cycle; the bound holds while the hardware is unchanged. A multi-cycle divider (frequency option) would add a stall to model.
- Loads/stores: memory latency not bounded by the statement while `f_lost`; the interrupt waits for them to finish.

## 3. Target statement
For every `p4mm` trace in a loaded state, with `MIE = 1` (or `MPIE = 1` in U) and the `mtip` wire raised at cycle `c`: there is `d` with `c < d ≤ c + L` such that the step retired at cycle `d` is the first of the handler (`pc = mtvec`, `mcause = 0x80000007`, `mepc` = interrupted instruction). `L = L_pipe + L_mask`: `L_pipe` (hardware: pipeline flush, at most one load or store in flight) and `L_mask` = 9 · (longest interrupt-free path, in specification steps). Shape: composition of a Rocq software part (longest masked path, `runsToN`) and a SymbiYosys hardware part (`mtip` raised ⇒ trap taken within `L_pipe` cycles), composed as in `hw_char_cycles`. Resume variant: the process resumes at most `L + kernel cost` later.

## 4. Steps (working days, calibrated on T14.3–T14.5)
1. Simulation measurement (§6) and design decision: the kernel opens `MTIE`/`MIE` in U, or a dedicated program does. Image and `boot.s` change: `KImage*`, `KernelBoot` recompile (3–5 d).
2. Specification: kernel IRQ handler (cause read, `mepc` without `+ 4`), non-interference kept without `IrqOff` (7–10 d; `HInv*`, `IrqOff` are everywhere).
3. Hardware part: property "interrupt taken within `L_pipe` cycles" on `mkTop.v`, with a counter-test (4–6 d; unserved memory `f_lost` must be excluded).
4. Longest masked path in steps, then composition in cycles (5–8 d).
5. `tcb.md`, fresh clone, bilingual docs (3–5 d).
Total: 22–34 working days (4–6 weeks in parallel), consistent with the project estimate.

## 5. Main risk
The `IrqOff`/`HInv*` invariants are in the final theorems (`hw_system*`, `hw_output*`): removing them reopens isolation and output with interrupts (shifted kernel steps, `mepc`). Second: the `L_pipe` bound depends on load latency, bounded only outside `f_lost`.

## 6. Preliminary measurement (no proof)
Verilator on `verif/lab/tb_lab.v` (`+mtimecmp`, `scripts/irq-async.sh`, `nproc-sim.sh`): program `async-u` (U under PMP), wire raised at each cycle N of a loop iteration; histogram of the wire → first handler word delay, by class of the instruction in progress (ALU, `mulh`/`div`, branch, load, store, trap); maximum, median, tail. Cost: half a day of scripting; the 416-run campaign already does this sweep, the delay only has to be extracted.

### Result (2026-11-26, `scripts/irq-latence.sh`, `verif/latence/histogramme.txt`)
- `async-u`, frozen Verilog of `verif/formal/gen`: 416 runs (wire at N = 1361 to 1776, two loop iterations), delay wire → retirement of the first handler word (`mcause` bit 31): **maximum 73 cycles**, median 38, p99 72; no check against the specification.
- By class in flight: ALU 4–73, branch 13–15, load 9–12, `div` 9–11, `mul` 9–71, store 65–70, fault/`ecall` 64–72; during the trap handler (332 of 416 cases) 11–69 (interrupt taken at `mret`).
- The 33 cycles of the scoping measured wire → replaced retirement; wire → handler adds entry and trampoline (≈ 40 more): target `L_pipe` ≥ 73 on this program, to confirm with others.
- Cause of the `async-u` maxima (isolated): not the instruction in progress but the trap that follows it. Distance to the next trap: +1 (the instruction is the trap) 64–72, +2 64–71, +3 71–73; no nearby trap 9–15; the PMP fault or `ecall` is taken first (MIE = 0 in M) and the interrupt only at that handler's `mret` (≈ 60 cycles). No permitted load or store is involved.
- Second program `async` (`verif/irq-async/async.s`, M mode, no fault or trap, `verif/latence/histogramme-async.txt`): 208 runs, **maximum 39**, median 10, p99 38. Maxima fall on bursts of consecutive memory accesses (`0x40`–`0x50`: `addi`, `sw`, `lw`, `lbu`, `sb`, then `lh`, `sh`): 37–39, 31–36, 27–30, 23–26, 17–22 cycles, i.e. ≈ 4 to 5 cycles per remaining access up to the first non-memory instruction; the interrupt waits for the burst to end. Outside a burst 8–15.
- Targeted `L_pipe`: 39 cycles for a memory burst (here 6 consecutive accesses, longer for a longer burst); the fault path (≈ 73) belongs to `L_masque` (handler in progress), not `L_pipe`.
- Limit: two programs, one pass at step 1 (`async-u` two passes), no slow loads (`f_lost` excluded); the burst bound still needs a formal property (`L_pipe` depends on burst length).

## 7. Recommendation
Run §6 first (half a day): the observed maximum sets the target `L_pipe` and shows whether the 33-cycle gap comes from loads. Then step 1 with a single test process opening `MTIE`, kernel unchanged; touch `IrqOff` only after deciding the statement's shape (non-interference with interrupts: the project owner's decision).

Phase 1 of non-interference with interrupts (observation, handler, target statement, estimate): `irq-noninterference-cadrage.en.md`.
