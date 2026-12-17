# Robust scripts: a tool failure never becomes a success

[Français](scripts-robustes.md) · **English**

A verification script returns 0 only if the tool it calls succeeded. The typical defect: `sby … | grep | sed` returns the status of `sed`, hence 0 when `sby` fails, while `verifier-tout.sh` judges by exit status.

## Tools

| Tool | Purpose |
|---|---|
| `scripts/lint-scripts.py` | flags: a pipe without `set -o pipefail`, `| grep -q` or `| head` under `pipefail` (SIGPIPE, status 141), CRLF `.sh` files, `ulimit -v`, hard-coded `/home/<name>` or `D:/aizelin` paths, `pgrep` on `rocq c` without `rocqworker`. Exit 1 if anything is left. Justified exceptions (a reason is mandatory): `scripts/lint-scripts.allow`. |
| `scripts/test-echecs-forces.sh [ROOT]` | quick forced failures (stub `sby`, miter and `rocqchk` that fail; no proof is run); exit 0 if every failure propagates. For the "before" state: `git archive main scripts verif env \| tar -x -C D`, then `ROOT=D`. |
| `scripts/build-lock.sh` | to be sourced: N `flock` slots (`~/.cache/aizelin/slot-K.lock`, N = 3), refusal of a duplicate of the same target, wait for `MemAvailable`. Test: `scripts/test-build-lock.sh` (WSL). Wired into `formal-sched-parts.sh` and `kernel-build.sh` (one target per `OUT`; `BUILD_LOCK=0` to skip it). |

`pgrep -f "rocq c"` does not see `rocqworker --kind=compile`: the per-target lock replaces that check.

## Sibling tools (`OUTILS`)

Six tools extracted from this repository live in sibling repositories (`../outils/<name>`, or the folder named by `OUTILS`). A script with an internal equivalent delegates to the tool when it is present and keeps its internal check otherwise; `OUTILS=interne` forces the internal check. In a WSL clone (`~/risc-v`), `../outils` does not exist: set `OUTILS=/mnt/d/…/outils` or clone the tools next to it.

| Tool | Hooked into | Result on the project |
|---|---|---|
| `doc-claims` | `scripts/claims-check.py` (fallback: internal check) | `docs/claims.toml`: 40 claims, 0 discrepancy, by the tool and by the fallback |
| `rocq-ledger` | `scripts/kernel-build.sh`: `$OUT/kernel-build.ledger` (`fresh`, `cost` with `TIMING=1`); skipped without the tool | build of 150 `.vo`: 0 inconsistent, 0 stale; sum 8,174 s, critical path 6,892 s (ends at `KHwOutQ`) |
| `qed-bisect` | by hand (`proofs/CLAUDE.md`) | `check_windowm` (`KHwMie.v`, `Qed` from 30 to 81 s): `rewrite forallb_forall in S` +58 s, `split; lia` +22 s |
| `nextpnr-netlist-check` | `scripts/t5-struct.py` (fallback: internal check) | routed `clint.v`, `uart_tx.v`: 1,310 and 140 canonical forms, 0 discrepancy, six mutants refuted, tool and fallback identical |
| `bsc-sched-check` | by hand (`verif/CLAUDE.md`); `scripts/formal-sched.py` remains the check of `mkTop` | `mkTop` refused (sub-module `mkBramInst`); T6 glue `mkG` (`SysMem_8`) wrapped, relays as rules: accepted (11 registers, 2 rules, 17 assertions), two `--mutate-fire` mutants refuted, full proof not concluded in 25 min (yices) |
| `claude-guardrails` | hooks of `D:/aizelin/.claude/settings.json` (sessions opened on the parent folder) | 15 tests pass; denies `until … sleep` and `ulimit -v`, lets the rest through |

## Lint measurements

| | before (`main` fc24fd2) | after |
|---|---|---|
| tracked `.sh` files | 113 | 113 |
| files with a pipe and no `pipefail` | 52 (the figure 61 also counts `|` inside strings and `awk` programs) | 0 unexcused; 29 excused with a reason (display, measurement, build; verdict taken elsewhere) |
| `ulimit -v` | 1 (`hw/asic/drc/run_tiles.sh`) | excused (reason) |
| CRLF, hard-coded path, `pgrep` without `rocqworker` | 0 | 0 |
| `\| grep -q` under `pipefail` (rule added) | 4 fixed (`setup-bsc`, `setup-ubuntu`, `sail-setup`, `t4-mul-preuve`) | 0; 10 excused (one-line producer, display) |
| `free -m` reads | 2 | 0 (`/proc/meminfo`, `MemAvailable`) |

## Forced failures (before → after)

Exit status when the called tool fails.

| Script | Forced failure | Before | After |
|---|---|---|---|
| `formal-ni.sh` | `sby` returns 3 | **0** | 3 |
| `formal-tc.sh` | `sby` returns 3 | 3 | 3 |
| `fid-all.sh` | a rule's miter returns an error | **0** | 1 |
| `fid-mut.sh` | a mutant is not refuted | **0** | 1 |
| `coqchk-all.sh` | `rocqchk` returns 1 | **0** | 1 |
| `verifier-tout.sh --rapide` | `check-docs.py` returns 1 | 1 | 1 |

`verifier-tout.sh` aggregates correctly: each criterion is judged by its command's exit status (`crit`), the summary counts the non-OK criteria and exits 1 if any remain; C2 is judged on the `kernel-build.sh` summary.

Fixes of the same pattern, not exercised by a forced failure (they need generated Verilog, a built bedrock2 or a compiler chain): `formal-m.sh`, `formal-sched.sh`, `formal-system.sh` (`sby > sby.out`, `rc=$?`, the filter no longer judges), `formal-tc-sys.sh` (`exit $rc` added), `formal-sched-parts.sh`, `fid-gen.sh`, `fid-ns.sh`, `fid-ops.sh`, `fid-miter.sh` (`sby` status), `abi-compcert.sh`, `t8-validate*.sh`, `t8-replay.sh`, `t8-dump-coverage.sh`, `validate-user.sh`, `nproc-sim.sh`, `relais-step0.sh`, `spec-check.sh`, `irq-noyau.sh`.

Guards in `build-user.sh`, `boot-porte-test.sh`, `sha512-test.sh`: `{ awk …; } | grep -q .` said "nothing found" when `awk` failed (missing `.dis` file); each `awk` is now captured on its own (`g1=$(awk …)`), a failure stops the script. Same fix for the axiom checks (`abi-compcert.sh`, `fid-gen.sh`, `t8-validate.sh`).

## Pitfalls

- `cmd | grep -q` under `pipefail`: `grep -q` closes the pipe, `cmd` dies of SIGPIPE, the pipe returns 141 and the test is wrong. Write to a file or a variable.
- `cmd | filter || rc=${PIPESTATUS[0]}` sees a failure of `cmd` only if the filter fails too: write `cmd > f.out 2>&1 || rc=$?`, then filter `f.out`.
- `kernel-build.sh`: excused in the lint (the `make | tee | grep` pipe is meant to tolerate failures; the verdict is read from `kernel-build.summary`).

Proposed line for the light CI: `python3 scripts/lint-scripts.py` (a few hundred ms, no tool needed).
