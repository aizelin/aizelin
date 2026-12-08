# RTL non-vacuity by mutation (`top_exec_prove`)

[Français](mcy.md) · **English**

Home-made variant of mcy (`mcy` ships in the OSS CAD Suite but is not used: operators are mutated by a Python script, the formal task is unchanged). Checks that task `top_exec_prove` (`verif/formal/top_exec_props.v`) rejects faults injected into the generated Verilog.

- Tool: `scripts/mcy-top.sh [N]` (WSL, `J` = parallelism); `scripts/mcy-top.py` generates mutants from `mkTop_exec.v` (frozen copy `verif/formal/gen/`, `formal-system.py --exec-inline`).
- Stages (`scripts/mcy-top.sh exec|dec|fetch`): mutation cone roots = the `execNm` value (`x_6__h38590`, `top_exec_prove`); the three values written to d2e by the decode rules (`top_dec_prove`); fetch `pc` and `pcUpdated` (`top_fetch_prove`) minus the cone of `proc_m7_pff_rv$port1__read`, which the property reads as an input (retire).
- Operators: `+`↔`-`, `&`↔`|`, `^`→`&`, `==`↔`!=`, `<`/`>`↔`>=`/`<=`, shifts, `*`→`+`, `1'b0`↔`1'b1`. One change per mutant.
- Check: depth-1 BMC, yices, as in the `top_*_prove` task; the unmutated file passes (witness), the `--mute-exec` mutant is rejected.

| Stage | Mutants | Rejected | Survivors |
|---|---|---|---|
| exec | 53 | 52 | 1 (equivalent) |
| dec | 7 | 7 | 0 |
| fetch (cone without the retire input) | 2 | 2 | 0 |
| fetch (wide cone, first pass) | 225 | 3 | 221 (out of stage), 1 unclassified |

exec survivor: `m0015`, `rem` branch: `a == 0x80000000` becomes `a != 0x80000000`; equivalent, since `a rem -1` is 0 in both branches (for `a = 0x80000000` the remainder by absolute values is 0 too).

Fetch, wide cone: the 221 survivors lie in the retire, memory-access and trap logic (`proc_m9_pff_rv…`, `x_16__h142724`, `WILL_FIRE_RL_proc_m13_repLd*`, register-file reads) that feeds `wnext`/`pc` but is not checked by `top_fetch_props.v` (read as an input); they belong to tasks `top_mem`/`top_wb`/`top_trap`. The three fetch-specific mutants (`m7` write, `pc[1:0]` address, sum in `x_6__h27791`) are rejected.

Limits: three stages out of twelve `top_*` tasks; narrow fetch cone (few mutants, BTB logic lives in registers); operators only (no multi-bit constants, no dropped assignments, no register mutation); campaign ≈ 1 to 5 min per stage.
