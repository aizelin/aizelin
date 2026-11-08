# Contributing to Aizelin

[Français](CONTRIBUTING.md) · **English**

Thanks for your interest. Aizelin is a verification project: a contribution is judged by how honest it leaves the **trusted base** ([docs/tcb-full.en.md](docs/tcb-full.en.md)).

## The four rules

1. **No admitted lemma, no new axiom.** A `Print Assumptions` on any new result must list only `propositional_extensionality`, `functional_extensionality_dep` and `eq_rect_eq`.
2. **A gap stays written down until it is closed.** "Verified end to end" is never written without citing its assumptions; every new assumption goes into `docs/tcb.md`.
3. **Bilingual documentation.** Every document `X.md` has its translation `X.en.md`, changed in the same commit. French is the reference. Check: `python3 scripts/check-docs.py --depuis main`.
4. **Verified in a fresh clone.** Before saying "done", replay from a clean clone (`scripts/j0-build.sh`, then `scripts/kernel-build.sh`) or the part you touched; a result seen only in a working tree does not count.

## Proposing a change

- Open an *issue* first if the change touches the specification, the kernel or the trusted base.
- One branch per topic; short commits, with a sentence on the *why*.
- Light checks replayed by CI: `python3 scripts/check-docs.py` and the fast SymbiYosys tasks.
- Heavy computations (full kernel, about 1 h; full reproduction, about 3 h) are run by hand: say in the pull request what was replayed.

## Building

See [README.en.md](README.en.md#getting-started) and [docs/setup-wsl.en.md](docs/setup-wsl.en.md). Clone under WSL's ext4, never under `/mnt/c`.

## Reporting a proof flaw

A counterexample to a theorem, a hidden axiom, a deviation from the specification: see [SECURITY.en.md](SECURITY.en.md).
