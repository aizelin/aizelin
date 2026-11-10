# A second, independent kernel for Rocq: feasibility study (2026-11-10)

[Français](second-noyau.md) · **English**

Branch `second-kernel`. Question: can the `KHw.hw_system` stack be accepted by a checker that does not share Rocq's kernel code (T1), instead of `rocqchk` (a second kernel code, but derived from the same one)? Bounded study: state of the art read from the sources, an inventory of what the stack uses, one real trial of MetaRocq. Raw outputs: [trust-reduce/](trust-reduce/).

**Verdict: no, as things stand.** MetaRocq 1.5.1 builds with Rocq 9.2 and its checker runs, but it wrongly rejects, with a universe error, every constant that depends on a `Corelib` lemma quantified over `Type` (`eq_trans`, `f_equal`, lists), which covers nearly every proof of the stack; it turns Int63 operations into axioms; and its conversion replaces the VM very slowly (20,000: 2 min 40 s; 100,000: no verdict within 280 s), while the stack has 685 `vm_compute`. It is "partial" only in that small computational terms are accepted. Cost of a complete second kernel: §5.

## 1. MetaRocq: what exists, what it is

Facts read (opam repository `rocq-prover/opam`, GitHub `MetaRocq/metarocq`, README):

| Point | Fact |
|---|---|
| Version for Rocq 9.2 | `rocq-metarocq` **1.5.1+9.2**, tag `v1.5.1-9.2` of 2026-06-16; `rocq-core` ≥ 9.2 and < 9.3, `rocq-stdlib` ≥ 9.1, `rocq-equations` ≥ 1.3.2, `coq-ext-lib` ≥ 0.12. Earlier: 1.5.1-9.1 (2026-03-11), 1.4.1-9.1, 1.4-9.1. |
| What is proved | PCUIC metatheory (weakening, confluence, validity, subject reduction without the `case`/`cofix` cases, canonicity); **consistency of PCUIC under the assumption of strong normalization**; a "safe" type checker (reduction, conversion, typing) **correct and complete with respect to the PCUIC specification, under the same strong-normalization postulate**; verified Template-Rocq ↔ PCUIC translations; verified erasure. |
| What is not proved | Strong normalization of PCUIC (postulate); the quoting plugin (OCaml, reads Rocq's environment); the extraction of the checker to OCaml (T1 remains for that part); Template-Rocq typing excludes eta-expansion and template polymorphism (README). |
| Usage | `MetaRocq SafeCheck c.` quotes constant `c` of the running Rocq session with its dependencies and runs the extracted checker: it is not a `.vo` file checker. |

What would be gained: independence from Rocq's kernel code (conversion, universes, guard, positivity reimplemented and proved against PCUIC). What would remain: OCaml, the extraction of the checker, the quoting plugin, the strong-normalization postulate, and the fact that Rocq loaded the `.vo` files.

## 2. Other checkers (state on 2026-11-10)

| Tool | State found | Limits |
|---|---|---|
| `rocqchk` (shipped with Rocq) | Accepts `KHw` ([rocqchk-KHw.txt](trust-reduce/rocqchk-KHw.txt)) | Same team, derived kernel |
| CoqInE → Dedukti | `Deducteam/coqine`: branch `rocq-9.0`, last commit 2025-07-23 ("ported to rocq with coq compatibility package"); README: manual "outdated", work centred on universe polymorphism; Lambdapi active (pushed 2026-11-05) | No 9.1/9.2 branch. **Not tried here** (OCaml plugin tied to a Rocq version, Dedukti to install) |
| Kravanenn (Rust, `ppedrot/kravanenn`) | Last push 2017-12-04 | Abandoned |

No other `.vo` checker for Rocq 9.x was found.

## 3. What the `KHw` stack uses ([inventory](trust-reduce/inventaire-sources.txt))

Over 883 `.v` files (`proofs/` and `deps/bedrock2`, 259,537 lines) of the `final-main` clone:

| Feature | Occurrences |
|---|---|
| `vm_compute` (tactic) | 685 in 93 files (of which `Eval vm_compute`: 23 in 12); `vm_cast_no_check`: 2 |
| `native_compute`, SProp, PArray/Float/PrimString, `Cumulative`, `Unset Guard/Positivity/Universe Checking` | **0** |
| Polymorphic universes (`Polymorphic`, `universes(polymorphic)`) | 23 files |
| `Set Primitive Projections` | 1 file |
| Int63 | 745 occurrences, almost all in coqutil's compatibility files (`etc/coq-scripts`); the loaded context contains `Corelib`'s Int63 primitives ([rocqchk-KHw.txt](trust-reduce/rocqchk-KHw.txt)). **Not checked**: whether a dependency of `hw_system` closes over one |
| `Axiom`/`Parameter`/`Admitted` | 30 occurrences in 18 files (see [reduire-la-confiance.en.md](reduire-la-confiance.en.md) for the ones that matter) |

The hard point is `vm_compute`: Rocq's VM produces a cast checked by the kernel's VM; PCUIC has no VM, so conversion goes through the checker's conversion algorithm (§4).

## 4. Real trial

Installed in a **separate** `OPAMROOT` (`~/opam-mr`, switch `mr`, OCaml 4.14.2, Rocq 9.2.0, 2.9 GB); the `riscv-verified` switch was not touched. Durations: Rocq 9.2 in 30 min, MetaRocq in about 1 h ([metarocq-install.txt](trust-reduce/metarocq-install.txt)); coqutil (bedrock2's) rebuilt in this switch in 5 min 14 s. Then `MetaRocq SafeCheck` on about twenty constants ([trials 1](trust-reduce/metarocq-essais-1.txt), [2](trust-reduce/metarocq-essais-2.txt), [3](trust-reduce/metarocq-essais-3.txt), [universes](trust-reduce/metarocq-about-univ.txt)).

| Trial | Result |
|---|---|
| `fun n:nat => n+0`, `nat`, `Nat.add` | **accepted** (1 to 6 s, startup included) |
| `(Z.of_nat 3000 * 1000 = 3000000)%Z` by `vm_compute` | **accepted**, 6 s |
| same statement at 20,000 | accepted, **2 min 40 s** |
| same statement at 100,000 | **no verdict within 280 s** (`timeout`, 4 min CPU) |
| `eq_trans` (`Corelib.Init.Logic`) | **rejected**: `Types are not convertible: Type([Corelib.Init.Logic.39]) and Type([Corelib.Init.Logic.19])`, "while checking Corelib.Init.Logic.eq_trans" |
| `f_equal`, an `n+0=n` lemma by induction, `my_trans` written in the file | **rejected**, same error |
| `idL : list A -> list A` | rejected (`Type([l_stdlib.21])` vs `Corelib.Init.Datatypes.190`) |
| a coqutil lemma (`option_all_Some_iff`) | rejected (`coqutil.Datatypes.List.52` vs `Corelib.Init.Datatypes.34`) |
| `(1000000 + 2000000)%uint63 = 3000000%uint63` by `vm_compute` | **rejected**: "Quoting primitive add into an axiom", `add` no longer reduces |
| `Polymorphic Definition my_id@{u}`, `Definition my_id2 (A:Type)` | accepted (no dependency on `Corelib` at `Type`) |

`About eq_trans` with `Set Printing Universes` gives "not universe polymorphic" and `A : Type@{Logic_lemmas.equality.u0}`: a monomorphic lemma whose universe carries a section name. The error occurs while checking `eq_trans` itself, before any term of the stack. **Exact cause not established** (hypothesis: handling of `Corelib` 9.2's named universe levels by the quoting; unconfirmed, no upstream report checked).

## 5. Cost and smallest subset

| | Estimate |
|---|---|
| Smallest accepted subset (measured) | computational constants over `nat`/`Z`/functions using no monomorphic `Corelib` lemma at `Type`; none of the `proofs/kernel` or coqutil proofs tried belongs to it |
| Universe rejection | **not evaluated**: locate the cause (quoting or universe conversion); no honest estimate before diagnosis |
| Int63 | to be added to the checker's reduction; only needed if a dependency of `hw_system` closes over one |
| `vm_compute` | prohibitive as is (20,000: 160 s; 100,000: over 280 s); the stack's proofs compute on lists of 32,768 words, not measured |
| Quoting all of `KHw` | `SafeCheck` works inside a Rocq session: quote 675 `.vo` modules; memory and duration unknown, not tried |

Overall estimate: **several weeks** of engineering (universe diagnosis, Int63, replacing the VM) with an uncertain outcome; not feasible within this project. The gain would be kernel independence only.

## 6. Gaps and limits

- No axiom added, no line of `tcb.md` changed: T1 remains "out of scope".
- Not tried: CoqInE/Dedukti, all of `KHw`, a development version of MetaRocq.
- One trial per constant; durations on shared WSL (contended memory), indicative.
