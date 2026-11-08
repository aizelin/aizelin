# Reducing what is assumed: verdict per link (2026-11-08)

[Français](reduire-la-confiance.md) · **English**

Branch `trust-reduce`. For each assumed link of [tcb.en.md](tcb.en.md): what can be done, what was tried, and a verdict: **reduced** (proof or reproducible test), **reducible** (costed plan) or **irreducible** (precise reason). Nothing here is "proved" in the Rocq sense unless stated; the two new scripts were not re-run from a fresh clone (they only depend on the pinned PDK and `verif/formal/gen/`).

## What was actually run

| Experiment | Command | Result |
|---|---|---|
| Logic function of sky130 cells: Liberty ≡ SPICE transistors | `python3 -I scripts/pdk-cell-check.py <sky130_fd_sc_hd.spice> <tt.lib> <ss.lib> <ff.lib> --cells <mkTop.pnl.v>` | **123 combinational cells of the ASIC core × 3 corners = 369 agreements, 0 mismatches** ([pdk-check.txt](trust-reduce/pdk-check.txt)). Ignored, listed: `dfxtp_2/4` (sequential), `decap_3`, `conb_1`, `tapvpwrvgnd_1`. `--mutant` control: 2,136 nfet↔pfet flips rejected out of 2,152, at least one per cell ([pdk-mutant.txt](trust-reduce/pdk-mutant.txt)); the 16 accepted are series transistors with no effect (e.g. `clkinvlp_4`). |
| Characterise C3's RTL/netlist flip-flop gap | `python3 -I scripts/t4-regmap.py verif/formal/gen/mkTop.v <bsc>/lib/Verilog <dir>` (3 min 30 s) | RTL 2,989 register bits, netlist 2,835; **no netlist bit is missing from the RTL** (names are preserved); 154 RTL bits vanish, all in three registers: `proc_m13_stalled` (101), `proc_m4_rf` (32), `proc_m13_priv` (21) ([regmap-classes.txt](trust-reduce/regmap-classes.txt)). 35 vanish at Yosys `opt -full`, **119 only at ECP5 synthesis**. |
| Second checker for the Coq kernel: `rocqchk` on `KHw` (finished tree `final-main`) | `rocqchk -silent -o -m -Q … KHw` | **accepted, exit code 0**: the whole context loaded by `KHw` (coqutil, riscv-coq, bedrock2, compiler, Kami, processor, `proofs/kernel`) re-checked in 21 min 51 s, 3.6 GB; no type-in-type, no unsafe fixpoint, no assumed positivity ([rocqchk-KHw.txt](trust-reduce/rocqchk-KHw.txt)). See the last section for how to read the axiom list. |

The count above (154) differs from C3's "268": C3 counted after flattening FIFOs and `RegFile`; this script counts `mkTop`'s own register bits. They are not comparable.

## Verdicts

**bsc (BSV → Verilog): reduced.** `bsc` is no longer trusted: the properties (ISA, M, traps, CSR, PMP, scheduler, `system.v` ∘ `mkTop.v`) are proved by SymbiYosys **on the text of `mkTop.v` itself**, and each of the 24 rules is checked against the matching Kami rule ([t3-fidelite-cadrage.en.md](t3-fidelite-cadrage.en.md) §5; SystemVerilog semantics of the text in Rocq, step 19). Remaining: the Kami → BSV printer (Coq proof of the evaluator in progress, blocked on PHOAS parametricity) and Yosys's Verilog front end reading `mkTop.v` for SymbiYosys (cross-checked with the Rocq semantics: 2,904 outputs, 0 mismatches).

**Yosys (RTL → netlist): reducible, work in progress elsewhere.** The diagnosis shows C3's gap is not lost names: the whole netlist is found in the RTL, 154 bits have no counterpart, concentrated in 3 registers. The 150 `eqy` counterexamples are more simply explained by matching same-named combinational wires; session `t4-regs` (worktree `RISC-V-t4`, uncommitted, hence **not counted here**) wrote a flow matching only flip-flops and ports (`t4-equiv.sh`). Costed plan to close T4: (1) classify the 154 bits as constant/alias by induction inside the RTL (3 registers, 1–2 h); (2) combinational equivalence with matched registers + invariants (the one known real obstacle: the 32×32 multiplier against the 10 `MULT18X18D`, handled by proving the decomposition identity separately, ≈ 1 day); (3) add the cut memories to the `system.v` check. Cheap variant: synthesise with all registers kept (`keep`, +154 flip-flops out of 2,835), making matching the identity and the check purely combinational, at the cost of changing the production flow.

**nextpnr / bitstream: reducible, in progress elsewhere.** Same session: routed netlist ↔ Yosys netlist equivalence (`t5-equiv.sh`) and `ecpunpack`/`ecppack` bitstream round trip (`bit-roundtrip.sh`), uncommitted, not counted. Irreducible limit once done: the meaning of configuration bits comes from the Project Trellis database (reverse engineered), which no proof connects to the Lattice silicon.

**sky130 PDK: reduced for logic function, reducible for timing.** Done: the `.lib` used by synthesis and the SPICE used by LVS describe the same logic functions for every combinational cell of the core. With the KLayout LVS (already done, [j9-asic.en.md](j9-asic.en.md) §9) the chain layout ≡ SPICE ≡ Liberty ≡ netlist is closed for logic. Reducible: `.lib` timing against SPICE simulation with the PDK's BSIM4 models. This needs ngspice, absent from the machine (download not done, consent required); ≈ 1 day for the 10 most used cells, one corner. Not reducible: that the BSIM4 models describe the fabricated transistors (see foundry).

**Foundry: irreducible, by construction.** Checkable: DRC (KLayout 0 violations on the full GDS; Magic partial), LVS (KLayout, lightened variant), STA. Not checkable: (a) that the PDK design rules suffice to make a working circuit — a statistical yield fact with no formal statement; (b) that the real transistor follows the model; (c) that the delivered mask is the supplied GDS; (d) that the chip has no added logic (a supplied GDS can be re-read by LVS, a chip cannot without destroying it). Such a statement is a physical hypothesis, not a theorem.

**Rocq kernel: partially reducible.** `rocqchk` re-checks the `.vo` files with separate kernel code derived from the same one (same team, language and design; no elaboration, no tactics). It removes tactic and elaboration bugs, not a kernel bug. A truly independent second kernel (MetaRocq, whose compatibility with Rocq 9.2 was not checked; Dedukti export, abandoned after 8.x) remains to be evaluated: ≈ 1 week for a miniature version, more for the whole bedrock2 stack. Irreducible: OCaml and extraction (T1 stays out of scope).

## Reading `rocqchk`

`rocqchk -o` lists the axioms of the **whole loaded context**, not those `KHw` depends on: the list therefore contains axioms present in loaded files but not used by the final theorem (`Kami.Lib.CommonTactics.cheat`, `compiler.SpillingMapGoals.map__putmany_spec` and `map__split_spec`, `MetricMinimalSatisfiesMetricPrimitives`, `proof_irrelevance`, the kernel's Int63 primitives) besides `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`. What `rocqchk` establishes: the `.vo` files are accepted by the second kernel code. What it does not establish: the list of axioms **used** by `KHw.hw_system`, which remains that of `Print Assumptions` ([tcb.en.md](tcb.en.md)); this was done (2026-11-08, `Print Assumptions KHw.hw_system` on `final-main`): **exactly `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`**, neither `cheat` nor the others ([pa-KHw.txt](trust-reduce/pa-KHw.txt)). One run, no fresh clone.

## Gaps

No axiom added; no line of `tcb.md` changed; both scripts are checks (`pdk-cell-check.py` covers neither timing nor sequential cells; `t4-regmap.py` is an approximate diagnostic without constant/alias classification).
