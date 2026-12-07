# Summary figures tied to commands (`claims-check`)

[Français](claims-check.md) · **English**

`docs/claims.toml` lists figures from `docs/tcb.md` and `docs/tcb.en.md` (modules built, excluded, `T8*` files, fidelity rules, simulated cycles, bounds); each entry carries the file, the quoted sentence, the expected value, a command and a tolerance. `scripts/claims-check.py` runs the commands, compares, prints a table and exits with code 1 on any mismatch.

```
python3 scripts/claims-check.py
CLAIMS_KB=path/kernel-build.summary python3 scripts/claims-check.py
```

- Allowed commands: `grep`, `wc`, `git` (`ls-files`, `log`, `rev-list`, `grep`, `show`, `cat-file`), `python -c`, `tr`, `sort`, `uniq`, `head`, `tail`, `cut`. Redirections, `;`, `&&`, `$(…)` are refused. No Rocq rebuild.
- `{kb}` is the `kernel-build.summary` of a freshly built clone (`CLAIMS_KB`, default `~/irq-neuf-r-out/kb/kernel-build.summary`); when absent, those entries are `SKIP`.
- The first numeric value of the output is compared with `expected` (absolute difference ≤ `tol`, default 0).

## State (clone `irq-phase2`, d7f3212)

15 claims: 14 match, 1 mismatch. Mismatch: `t8-fichiers` — `tcb.md` states 166 `T8*` files (167 at replay), `git ls-files` counts 168.

## Limits

Figures in `tcb-journal*.md` and other documents are not covered yet; a sentence moved within `tcb.md` goes undetected (the quote is not searched in the file).
