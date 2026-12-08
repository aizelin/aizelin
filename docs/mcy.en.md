# RTL non-vacuity by mutation (`top_exec_prove`)

[Français](mcy.md) · **English**

Home-made variant of mcy (`mcy` ships in the OSS CAD Suite but is not used: operators are mutated by a Python script, the formal task is unchanged). Checks that task `top_exec_prove` (`verif/formal/top_exec_props.v`) rejects faults injected into the generated Verilog.

- Tool: `scripts/mcy-top.sh [N]` (WSL, `J` = parallelism); `scripts/mcy-top.py` generates mutants from `mkTop_exec.v` (frozen copy `verif/formal/gen/`, `formal-system.py --exec-inline`).
- Domain: the `assign`s and `always` blocks in the combinational cone of `x_6__h38590` (value deposited by `execNm`, the one the property compares): 29 definitions.
- Operators: `+`↔`-`, `&`↔`|`, `^`→`&`, `==`↔`!=`, `<`/`>`↔`>=`/`<=`, shifts, `*`→`+`, `1'b0`↔`1'b1`. One change per mutant.
- Check: depth-1 BMC, yices, as in `top_exec_prove`; the unmutated file passes (witness), the `--mute-exec` mutant is rejected.

| Mutants | Rejected | Survivors |
|---|---|---|
| 53 | 52 | 1 (equivalent) |

Survivor: `m0015`, in the `rem` branch: `a == 0x80000000` becomes `a != 0x80000000`; equivalent, since `a rem -1` is 0 in both branches.

Limits: one stage only (execution); other `top_*` tasks not covered; operators only (no multi-bit constants, no dropped assignments, no register mutation); campaign time ≈ 1 min.
