# T14 — cycle bound on the output: scoping

[Français](t14-borne-cycles.md) · **English**

## 1. Target statement

For every `n`, the delay (in clock cycles) from power-up to the `n`-th character written to port 0x1001200c, and between two writes, is at most `9·B`, where `B` is an explicit bound in retired instructions. Two halves:

- **(L) software**: from a `GoodO k` state of the specification machine, at most `B` instructions (`run1` steps, traps included) separate the state from the next write, whatever the execution.
- **(M) hardware**: on the generated Verilog, at least one retirement every 9 cycles (`top_gap_props.v`, `GAP_N = 8`).

## 2. What exists

- **Hardware**: (M) is a SymbiYosys property (induction on `mkTop.v`, `full_gap_prove` with the real `system.v`), valid after loading and as long as no request targets an address `system.v` does not serve (`f_lost`).
- **Software**: `KOut.mu` gives a measure (1 to 4 phases before the next write, `goodO_step_m`); `KLive.goodO_reach_m` recurses on it. But each phase is a `UT` or an `RT`, i.e. an inductive `runsTo` **without a step count**: the proof gives "finite", not "at most `B`". The number of phases (≤ 4 per character) is explicit, the length of a phase is not.
- **Available counter**: the machine carries metrics (`addMetricInstructions 1` in the `UT_*` rules of `KernelUT.v`), and bedrock2's `compiler_correct_wp` reasons about the compiled kernel's metrics. The instruction bound is thus expressible as a postcondition on this counter; it is not stated today.
- **The port does not block**: `uart_tx.v` drops the byte if a frame is in progress (no status to poll). The instruction count between two writes thus depends neither on the serial rate nor on a read oracle; the measured interval (4,255 to 4,258 cycles, `t14-progres-pipeline.en.md` §3) is the program's.
- **Timer = oracle**: the shadow machine of `HInvO` has interrupts disabled (`IrqOff`); bound (L) therefore holds for any timer wire value. Outside that machine (code that re-enabled interrupts), nothing is said.

## 3. Where the composition happens

The two halves do not live in the same tool: (M) is a SymbiYosys result on Verilog, (L) will be a Rocq theorem on the specification. The bridge "a Verilog retirement = a specification step" is the T3 fidelity (generated Verilog ≡ `p4mm`, piecewise and outside the proof for `bsc`/Yosys) plus T14.3/T14.4 (a `p4mm` retirement reads as a `proc` step, hence `run1`), and T6 for `system.v`. The target theorem is therefore a **conditional Rocq statement**:

> if the Verilog retires at least one instruction every 9 cycles (hypothesis `Hgap`, tool result), and if each retirement is a specification step (hypothesis `Hret`, T3), then the delay in cycles before character `n` is ≤ `9·B·n` (+ loading).

`Hgap` and `Hret` remain named hypotheses, not theorems; the product is not the result of a single tool. Caveats: wrong-path instructions do not count as retirements (`wrongEpoch`) but have no specification step, so `Hgap` does bound steps; a taken interrupt is a `wbNm` retirement (nonexistent on the shadow machine).

## 4. Cost and plan in lots

Total estimate: 2 to 4 weeks (over a week), the risk being in (L).

| Lot | Content | Estimate |
|---|---|---|
| **1** | Scoping (this document); counted-steps notion `runsToN` and its lemmas; `gap_deadline` (9-cycle window ⇒ deadline) — `proofs/kernel/KBound.v`, **done** | 2 to 3 days |
| 2 | Instruction bounds of the `UT_*` rules and of the CompCert consumer/producer (loops of `main`: read the binaries) | 1 week |
| 3 | Bound of the compiled kernel (metrics of `compiler_correct_wp`) and of the `trap_entry`/`trap_exit` stubs | 1 to 2 weeks |
| 4 | Assembly: explicit `B` per character, theorem (L), then the conditional one (§3); `Print Assumptions`, fresh clone | 3 to 5 days |

Expected pitfalls: `vm_compute` on 32,768 words, saturation by `kinv_action_dest` (not used here: everything is on the specification side), `Opaque instrs_kernel`.

## 5. What lot 1 does not do

No explicit bound: until lots 2 and 3 exist, the T14 gap keeps "no bound in cycles on the system's output". The theorem `gap_deadline` is pure arithmetic on an abstract retirement sequence; it says nothing about the hardware until `Hgap` and `Hret` are supplied.
