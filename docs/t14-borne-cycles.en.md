# T14 — cycle bound on the output

[Français](t14-borne-cycles.md) · **English**

## 1. Statement

From a processor state related to phase `k` of the program (`GoodO k`), the processor reaches, at most `9 · B` clock cycles later, a state related to phase `k + 1`, where `B = 37,440` is an explicit bound in specification steps. This figure holds for the three-process image **without interrupts** (commit `d131d5b3`); `KSafeN` and `KHwCycles` do not compile on the current image, for which this bound is not proved. The theorem does not say that a character leaves on port 0x1001200c within that time (§3). Two halves, which do not live in the same tool:

- **(L) software**, a Rocq theorem about the specification machine: from a `GoodO k` state, every execution reaches `GoodO (k+1)` in at most `B` steps.
- **(M) hardware**, a SymbiYosys property on the generated Verilog: at least one retirement every 9 cycles after loading.

The composition (clock cycle → Kami rule → specification step) is a **conditional** Rocq theorem: `KHwCycles.hw_char_cycles`. T14 stays open (§4).

## 2. Results

| Result | File | Statement |
|---|---|---|
| `output_char_steps_img` | `KSafeN` | (L): `B = 12 · (17 + Bk_img) = 37,440` steps, `Bk_img = 3,103`. At most twelve phases per character (three processes; measure `KOut.mu`, from 1 to 12); each: user phase ≤ 17 instructions, then a kernel cycle ≤ 3,103 (entry 42, trampoline 9, compiled kernel `2,466 + 133 · capn`, exit 54). No hardware hypothesis |
| `kernel_trap_compiled_N` | `KKernelCost`, `KKernelCostLog` | the compiled kernel runs in `KERNEL_COST_B capn = 2,466 + 133 · capn` steps of the base platform (bound of bedrock2's cost model, loose: 331 at most measured) |
| `p4mm_hwsimR`, `p4mm_cycles_bound` | `KamiHwSim`, `KernelHwSim` | a `p4mm` trace is a simulation of the specification (`HwSimR`); with a cycle `cyc` per step and `Hgap_K`, a specification state that reaches `P` in `n` steps is reached in `9 n` cycles |
| `loaded_stable` | `KamiHwLoaded` | "loaded stays loaded": `pgmInit`/`pgmInitEnd` require `pinit` false, the seven execution rules and `irqSample` leave it unchanged |
| `reset_boot_steps` | `KResetN` | from any reset state, `boot.s` reaches `GoodO 0` in 26 specification steps |
| `hw_served` | `KServed` | every `p4mm` trace from power-up is related to a machine whose memory has only addresses < 32,768 (RAM window of `system.v`) and whose log is an `outlog j` (writes to the port only); `KernelDom.sat_dom` is its core |
| `hw_char_cycles` | `KHwCycles` | see §3 |
| `full_gap_prove` | `verif/formal/top_gap_props.v` | (M), induction on `mkTop.v` with the real `system.v`: `f_gap ≤ 8` after loading, as long as no request targets an address `system.v` does not serve (`f_lost`) |
| `full_load_prove`, `full_load_mut` | same | during loading, a loading rule fires at least every 4 cycles (`LOAD_N = 3`); the counter-check (blind monitor, `LOAD_MUT_NOEV`: no loading rule seen) fails as expected; the `LOAD_N = 0` mutant cannot be refuted in the image at `IADDR = 14` (a loading rule fires every cycle) |

Axioms of the Rocq theorems: `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` (`KResetN.reset_boot_steps`: the first two only; full list in the `Print Assumptions` of `kernel-build.sh` at commit `d131d5b3`).

## 3. Statement of `hw_char_cycles`

For a run `os`, `us`, `ls` of the `p4mm` processor (one index per Kami step) and a clock cycle `cyc` per step, from an index `i` where `os i` is related to a machine `s` above a shadow machine `s0` with `GoodO k s0`, `Unch`, `IrqOff`: there is `d ≥ i` with `time d ≤ time i + 9 · 37,440` (336,960) such that `os d` is related to a machine above a `GoodO (k + 1)` shadow. `time i` is the cycle at which the state before step `i` is available. **Scope.** `RR` relates the program counter, registers and memory of the processor to those of the machine, but it does not relate the log of the machine to the labels `ls`: the trace that carries this log is existentially quantified. The theorem therefore bounds the move from one phase of the program to the next, not the output of a character. On the specification machine, `output_char_steps_img` does speak of the log. `KHwOut.hw_output` relates the labels to the log, with no time bound; the two are not composed.

Named hypotheses:

- `Hgap_K`: for every cycle `c ≥ c0`, a retiring Kami step (`retb`) has its cycle in `[c, c + 8]`. `c0` is the cycle at which loading is finished and the theorem requires `c0 ≤ time i`: the hardware property resets its counter while `pinit` is false, so it does not hold before.
- `Hstep`, `Hnext`: the trace is a run of `p4mm`, and `cyc` gives each step the Verilog cycle that realises it (T3, T6, outside Rocq).
- `Hre0`: `os 0` is reachable. `Hcyc_mono`: `cyc` is monotone.

The timer is an oracle: the shadow machine has interrupts disabled, so the bound holds for any value of the timer wire; a program that re-enabled interrupts would leave the scope.

## 4. What remains open

**From reset to the first character.** No single theorem composes start-up, loading and `hw_char_cycles`. The pieces: `boot.s` counted in 26 steps (Rocq); loading, bounded by `full_load_prove` (interval between two loading events, not the loading as a Rocq theorem) composed by hand with the `MuIs` measure of `KamiHwProg` (at most `2 · 4096 + 2` rules), that is at most `4 · (2 · 4096 + 2)` cycles (measured: ≈ 4,105); then `hw_char_cycles`. The link between these Verilog properties and the Rocq measures is of the same nature as `Hgap_K` (T3).

**`Hgap_K`.** The gap with the SymbiYosys property is not a renaming: `f_retire` of `top_gap_props.v` counts `repLd`, `repLdZ`, `repSt`, `reqLdF`, `reqStF`, `wbNm`, `wbNmZ` (rules of `mkTop.v`), whereas Kami's `retiring` (`KamiPipeProg`) counts `wbNm`, `wbNmZ`, `reqLdF`, `reqStF`, `processLd`, `processSt`; the last two are memory rules, which `system.v` realises and `mkTop.v` does not have. `Hgap_K` reduces to a single statement `HgapHw`, the conjunction of:

- **(a)** a SymbiYosys property: in every 9-cycle window after loading, the generated Verilog fires a rule of Kami's set (one of the four retirements `wbNm`/`wbNmZ`/`reqLdF`/`reqStF`, or the memory response `repLd`/`repLdZ`/`repSt` to a request accepted by `system.v` within a bounded delay); redo the induction of `top_gap_props.v` with the state of `system.v`: 1 to 2 weeks;
- **(b)** the T3/T6 link: the cycle where `WILL_FIRE_RL_*` is true is the cycle `cyc` of the corresponding Kami label (fidelity of the 24 rules `FidSVFinal.rule_fidelity_text`, `bsc` scheduler checked by SymbiYosys, `t3-ordonnanceur.en.md`) and `system.v` realises `sysMem` (`KSysMem`, not mechanised). Outside Rocq; closing it depends on T3 and T6, which are open.

Estimate: 3 to 5 weeks for (a) and writing the reduction; (b) cannot be estimated here. Not started.

## 5. Reproduction

`scripts/kernel-build.sh` compiles `proofs/kernel` and reads the `Print Assumptions` (among them `KHwCycles.hw_char_cycles`, `KResetN.reset_boot_steps`, `KServed.hw_served`, `KamiHwLoaded.loaded_stable`). The counting files `KernelUTN`, `KernelUProdN`, `KernelUConsN`, `KernelUSysN`, `KernelMTN`, `KernelSnipN`, `KernelMT2N`, `KernelBootN`, `KCycleN`, `KSafeN`, `KResetN` are generated by `scripts/mk-utn.py`, `mk-mtn.py`, `mk-bootn.py`, `mk-cyclen.py`, `mk-leafn.py`, `mk-resetn.py`; `KHwCycles.v` is maintained by hand. `KHwCycles`, `KResetN`, `KServed` and `KSafeN` are excluded from the default build (`DEFAULT_EXCLUDE`) and do not compile on the current image; replay them at commit `d131d5b3`. `KSafeN` was since edited by hand; `mk-leafn.py` still produces the 6-phase version. SymbiYosys properties: `scripts/formal-system.sh` (`top_gap_prove`, `full_gap_prove`); `full_load_prove` and `full_load_mut` (`verif/formal/top.sby`) are run by hand. The 4,255 cycles per character measured are in `t14-progres-pipeline.en.md`.

## 6. Replay of the merge with `main`

Commit 8eb6264 (merge of `main` 54426a0, `UCon` contract) was replayed on the second PC (`~/cc-mine`, bedrock2 base from `~/iso-clone-9f63f08`): `make processor` with no error (all counting files, `KamiHwLoaded` included), then the full `kernel-build.sh` with no error (`kernel-build rc=0`, 2026-11-14). The `Print Assumptions` of this replay (`~/cc-mine-kb.log`) are not read here; they are read by the fresh-clone verification before the merge into `main`.
