# Plan 2: when is the stack finished?

[Français](PLAN-2.fr.md) · **English**

[PLAN.md](PLAN.md) is closed for its scope (milestones J0–J9, 46 of 50 boxes ticked). Work since 2026-11-10 (three-process relay, interrupts and 64 KiB memory, proof against Sail, Ed25519 secure boot) is not in it. This document defines "stack finished" by criteria anyone can replay, each with its command. Written 2026-12-08.

## 1. Scope

The stack: C programs and bedrock2 kernel → RV32IM image → ISA specification → Kami processor `p4mm` → generated Verilog → ECP5 netlist. The admitted gaps remain those of [docs/tcb.md](docs/tcb.en.md) (`bsc`, Yosys, nextpnr, the Rocq kernel, the ISA specification outside Sail, physics). "Finished" does not mean "without assumptions": it means that list is written, true, and no longer growing.

## 2. Criteria

`scripts/verifier-tout.sh` ([source](scripts/verifier-tout.sh)) runs them and prints OK, ÉCHEC (failed), ABSENT (missing) or NON LANCÉ (not run) for each. The `--rapide` mode covers R1 to R3; `--complet --clone DIR` covers everything, on a fresh clone, in several hours.

| Id | Criterion | Command | Status on 2026-12-08 |
|---|---|---|---|
| R1 | bilingual documentation, valid links | `scripts/check-docs.py` | OK on `main` |
| R2 | every figure of `docs/tcb.md` tied to its source | `scripts/claims-check.py` | 40 figures, 0 discrepancies, on branch `claims2`; absent from `main` |
| R3 | headline statements read by someone other than their author | `docs/relecture-enonces.md` (`Relu par:` line) | absent |
| C1 | bedrock2 base built from a fresh clone | `scripts/j0-build.sh` | OK on `main` f7dc26f |
| C2 | kernel: full build, no module excluded, 0 failures | `scripts/kernel-build.sh` with `EXCLUDE=""` | OK on `main` f7dc26f; on `irq-phase2`, 19 modules excluded |
| C3 | only the three standard axioms on every `Print Assumptions` | `PA=1`, checked by the script | OK on `main`; on `irq-phase2` (rebuilt in a fresh clone, 50824eb): `functional_extensionality_dep` and `propositional_extensionality` only |
| C4 | second checker (`rocqchk`) on every `.vo` | `scripts/coqchk-all.sh` | kernel group (336 modules) OK on f7dc26f; remaining groups to do |
| C5 | non-vacuity: the `Smoke.v` mutants are rejected | `scripts/vacuity-mutants.py` | 5 of 5 on `vacuity-guard`; Verilog mutation: 52 of 53 at the execute stage (branch `mcy`) |
| F | light formal tasks on `system.v` and `mkTop.v` | `scripts/formal-system.sh`, `formal-tc.sh`, `formal-tc-sys.sh`, `formal-m.sh` (`RAPIDE=1`) | to replay at the 64 KiB size (`bram_ns.v`, scheduler, NI, miters) |

## 3. Required headline statements

| Statement | `main` (f7dc26f) | `irq-phase2` (3253285) |
|---|---|---|
| `KHw.hw_system`, `KHwIso.hw_system_iso` | proved, interrupts disabled | not rebuilt |
| `KHwOut.hw_output` | proved | replaced by `KHwOutQ.hw_system_Q_out`, under the named hypothesis `H_prol_irqoff` (not proved) |
| `KHwProg.p4mm_output_progress`, `KHwLive.hw_output_live` | proved | not rebuilt |
| `KFinalC.system_from_reset_C` | proved, 32 KiB image | in progress on the 64 KiB image (milestone 7) |
| isolation with interrupts | absent | `KStepIG.sysinvQI_step`, proved on the specification machine |

The stack is finished when these statements (or their replacements, with the list of what disappears) hold on a single base: three-process relay, interrupts, 64 KiB memory, secure boot. Still to record: whether liveness and the cycle bound are ported or dropped, with the justification.

## 4. Remaining work

Estimates of 2026-12-08, error margin around ×2.

| Order | Work | Duration |
|---|---|---|
| 1 | merge `irq-phase2` → `main`: family Q ported to the relay, T8 replay, fresh clone | 3 to 5 days |
| 2 | milestone 7: composing secure boot with the 64 KiB kernel | 1.5 to 2 weeks |
| 3 | finish T8: `T8*` modules depending on `KHw*`, replay in a fresh clone | 3 to 5 days |
| 4 | `rocqchk` on every library group; formal tasks at 64 KiB (in progress) | 3 to 5 days, mostly compute |
| 5 | T2: remaining instructions of the specification against Sail (SRET, 64-bit `mstatus`, fetch, interrupts) | 3 to 5 weeks, or limits listed |
| 6 | reproducible build (frozen container) | 1 to 2 weeks |
| 7 | trial on an FPGA board (UART, constraints, bitstream) | 2 to 3 weeks, purchase included |
| 8 | paper | 3 to 4 weeks |

Criteria C1 to C5, F and R1 to R3 of section 2 turn green after work item 4; items 5 to 8 close gaps of [docs/tcb.md](docs/tcb.en.md) without conditioning "finished" in the sense of this plan, unless a decision recorded here says otherwise.

## 5. What the verification does not cover

- The `--complet` mode of `scripts/verifier-tout.sh` has not yet run end to end: run it once on `main` after item 1, and fix any criterion found ill-posed.
- A green criterion says the proofs are accepted by Rocq and its second checker, not that the statements say what is wanted: that is R3, reading the statements of [README.md](README.md) ("The theorem" section) together with [docs/tcb.md](docs/tcb.en.md).
- The gaps of [docs/tcb.md](docs/tcb.en.md) remain admitted; [docs/reduire-la-confiance.md](docs/reduire-la-confiance.en.md) says what was reduced without being closed.
