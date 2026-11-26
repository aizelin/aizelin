# Constant time of the pipeline — scoping (2026-11-26)

[Français](temps-constant-cadrage.md) · **English**

Roadmap project 11: a program's execution time in cycles does not depend on its secret data (anti-Spectre, `p4mm` pipeline). Scoping only: no proof; one Verilator measurement (§2).

## 1. What exists, what is missing
- **Values, not time.** `KHwNI.hw_system_ni` / `KernelUserNI.user_phase_ni`: in a user phase, registers, pc and log do not depend on memory outside the region. Kami's semantics has no clock: no timing statement can be written there.
- **Upper bounds only.** `KHwCycles.hw_char_cycles`: one character in at most `9 · 12 480` cycles, under `Hgap_K` (≤ 8 cycles between retirements, SymbiYosys) and `cyc` (T3/T6, outside Rocq). A bound is not an equality of durations.
- **Neighbouring technique.** `scripts/formal-ni.sh`: two copies of `mkTop.v`'s next-state function (`formal-sched.py`); the data of a store's reply is ignored (T6). The same scheme extended to all data is the hardware route (§3).
- **Missing**: a leakage contract, a proof on the generated Verilog, a leakage trace on the specification side, the programs.

## 2. Measurement (done, `scripts/tc-mesure.sh`, `verif/temps-constant/`)
Full system (`system.v` + frozen `mkTop.v`), 48 repetitions between two marker stores, 11 operand pairs (0, 1, MIN, −1, MAX, zero divisor, MIN/−1…):
- **ALU, shifts, `mul*`, `div*`, `rem*`**: 101 cycles (independent) or 148 (dependent chain), **identical for every pair**, division by zero and MIN/−1 included. The divider is a combinational operator inside one rule (patch 0005): the cost is in the clock period, not in the cycle count.
- **Branches** (`beq bne blt bltu`, taken or not): 292 cycles in all 24 cases. **RAM loads/stores**: 196 (4.1 cycles), 290 if dependent; independent of the data.
- **Difference found**: duration depends on the **address**: RAM 196, MMIO (UART, CLINT) 148. An `rd = x0` (nop) costs 3.1 cycles against 2.1 for an ordinary `rd`: a function of the instruction, not of the data (cause not examined).
- **Wrong path**: a store placed after a taken branch never reaches the memory port (0 requests out of 48); no Spectre-like effect observed, with no cache or predictor.
- Limits: one clock on one bench, only stores visible at the port, no link with the silicon.

## 3. Target statement
Two levels, never "every program is constant-time" (false: a branch on a secret, an indexed access, `ecall`):
- **(H) hardware**: leakage contract = pc, branch direction, memory addresses. Two executions of `mkTop.v` + `system.v` that agree on the contract (same instructions, same addresses) but differ on register and memory values fire the same rules and issue the same memory request (apart from the written data) at every cycle. SymbiYosys, induction on two copies; the invariant is equality of the control state (pipeline, epochs, scoreboard).
- **(S) program**: in the specification machine, a leakage trace (pc, addresses) is defined on `run1`; the two binaries have a leakage trace independent of the secret region (via `user_ut`/`UCon`).
- (H)+(S) give: duration in cycles is a function of the leakage trace alone; stage (b) of `Hgap_K` (T3/T6, open) is the same debt.
- Out of scope: time between processes (the kernel is cooperative, one process's duration shows in the other's scheduling; fixed slices would be needed), timer, UART, silicon.

## 4. Estimate and risk
Raw estimate: (H) on data only 1–2 weeks; (H) with a leakage contract 2–3 more; (S) 2–3 weeks; total 5–8 weeks. Calibrated on past slippage (T14.2: 1 day for 1–2 weeks estimated, formal-ni: two copies in a day), rather 2–4 weeks.
**Main risk**: the induction invariant on two copies of the full `mkTop.v`: inconsistent unreachable states (already met in T3, T6); the control invariant must be written by hand. Second risk: composition with T3/T6 (Verilog ≠ Rocq) leaves a hardware statement outside the Rocq theorem.

## 5. Recommendation
1. Start with (H) restricted to data: two copies, contract = pc/addresses/branch direction as hypotheses, set of rules and requests asserted equal; counter-check: wiring the secret into an address must fail.
2. Redo the measurement with MMIO stores and real programs (producer, consumer) to fix the list of classes.
3. (S) only if (H) passes. Secure boot (project 12) does not depend on it: it verifies public data.
