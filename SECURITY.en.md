# Reporting a security or proof issue

[Français](SECURITY.md) · **English**

Aizelin is a research project with no "production" release. Please still report, privately first:

- a **flaw in a proof**: a counterexample to a statement, an unlisted axiom or admitted lemma, a gap between what a document says and what the code proves;
- a **flaw in the generated hardware**: Verilog behaving differently from the specification;
- an **error in the trusted base** ([docs/tcb-full.en.md](docs/tcb-full.en.md)): an assumption forgotten or understated.

## How

Use GitHub's private reporting (*Security → Report a vulnerability*) on the repository. Failing that, open an *issue* without exploitable detail and ask for a contact. Give the commit, the statement concerned and, if possible, the command that reproduces it.

A fix or a note in `docs/tcb.md` is published crediting the reporter, if they wish.

## Out of scope

The project is not hardened against a physical attacker or side channels (timing, power). This is written in the trusted base: it is not a defect to report.
