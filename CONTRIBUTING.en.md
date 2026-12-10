# Contributing to Aizelin

[Français](CONTRIBUTING.md) · **English**

Aizelin is a verification project: a change is judged by how honest it leaves the **trusted base** ([docs/tcb.en.md](docs/tcb.en.md)).

**For now the project does not accept code contributions**: pull requests are not reviewed. *Issues* are welcome.

## What is welcome

- **A gap**: a forgotten assumption, a sentence in the documentation stronger than the proof, a broken link, a difference between the French and the English. Open an *issue* with the "Écart ou erreur / Gap or error" template, giving the file, the statement and the commit.
- **A reproduction that fails**: the command run, the machine and the end of the log.
- **A proof or hardware flaw** (counterexample to a theorem, hidden axiom, Verilog deviating from the specification): privately first, see [SECURITY.en.md](SECURITY.en.md).
- **A proposed change**: describe it in an *issue*; if it is accepted, the project makes it itself.

## The four rules

They apply to every change to the repository. An *issue* showing that a rule is not kept is a gap to report.

1. **No admitted lemma, no new axiom.** A `Print Assumptions` on any new result must list only `propositional_extensionality`, `functional_extensionality_dep` and `eq_rect_eq`.
2. **A gap stays written down until it is closed.** "Verified end to end" is never written without citing its assumptions; every new assumption goes into `docs/tcb.md`.
3. **Bilingual documentation.** Every document `X.md` has its translation `X.en.md`, changed in the same commit. French is the reference. Check: `python3 scripts/check-docs.py --depuis main`.
4. **Verified in a fresh clone.** Before saying "done", replay from a clean clone (`scripts/j0-build.sh`, then `scripts/kernel-build.sh`) or the part you touched; a result seen only in a working tree does not count.

## Building and checking

See [README.en.md](README.en.md#getting-started) and [docs/setup-wsl.en.md](docs/setup-wsl.en.md). Clone under WSL's ext4, never under `/mnt/c`. Light checks replayed by CI: `python3 scripts/check-docs.py` and the fast SymbiYosys tasks. Heavy computations (full kernel, about 1 h; full reproduction, about 3 h) are run by hand.
