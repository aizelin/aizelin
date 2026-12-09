# `-vos` / `-vok` trial for kernel proof development

[Français](vos-essai.md) · **English**

Question: an invariant change (KChain8, KStepIE…) recompiles the whole chain (hours). Can we compile with `-vos` (statements only, opaque proof bodies skipped) while iterating, then check proofs with `-vok`, keeping the full build for final validation?

## Protocol (2026-12-08)

Rocq 9.2, shared WSL, one `rocq c` at a time, private dirs `~/vos-test/{A,B}` (A: normal, B: `-vos`), sources and prerequisite `.vo` copied from `~/j7-kb`. Chain: KChain8 and the 21 modules depending on it up to KChain10, KFinalC, KIsoMem, KOutP, KIrqPhase, KReset (22 modules). Heavy modules (KLoopI 2,640 s, KIrqCycle 648 s, KOutQN 915 s…) are outside the chain: 121 modules depend on KChain8, ≈ 9,900 s in a normal build.

## Measurements (22 modules)

| Step | Time |
|---|---|
| (1) normal build (`.vo`) | 206 s |
| (2) `-vos` only | 58 s (3.6× faster) |
| (3) `-vok` afterwards, sequential | 196 s |
| (4) proof body of KChain8 changed: normal | 271 s (KChain8 + 21 dependents) |
| (4) same with `-vos` (KChain8 6 s + 21 dependents 31 s) + `-vok` of KChain8 (8 s) | 44 s, i.e. 6.1× |
| (5) statement changed (lemma added): normal | 210 s |
| (5) same with `-vos` (6 + 26 s) + `-vok` of KChain8 (6 s) | 38 s, i.e. 5.5× |

Spread: the same normal work took 182 to 271 s depending on WSL load; ratios are indicative.

## Findings

- `Require` works with `.vos`: `-vos` and `-vok` read dependencies as `.vos`; a plain `rocq c` does not find them ("Unable to locate library … while searching for a .vos file").
- In normal mode a dependent cannot be kept after a prerequisite changes: `KReset` recompiled alone against a fresh `KChain8.vo` fails (exit 1, digests).
- KChain8's `.vos` also changes when only a body changes (same size, different content): with date-based `make` all dependents recompile in `-vos`, but for 31 s instead of 264 s.
- Rocq 9.2: `-vok` succeeds (exit 0) without writing a `.vok`; the script keeps a `.vokstamp` witness.
- `Print Assumptions`: no output in `-vos`; in `-vok` the axiom list of `KChain8.live_all2` matches the normal build (output tails agree; not compared in full). Do not rely on it: validation remains the full build in a fresh OUT (`scripts/kernel-build.sh`, `PA=1`).
- Limit: `-vos` does not see an error in a dependent's proof; `-vok` does, and can run in parallel (each module reads only `.vos`), not measured here.

## Verdict

Net gain (> 2× on scenario 4: 6×). For the heavy modules of the full chain the extrapolation (≈ 3.6× on compilation, plus parallel `-vok`) is not measured.

## Proposed patch

`scripts/kernel-build-vos.sh` (variant of `kernel-build.sh`, not applied to the existing one): `.vos` targets; `VOK=1` adds parallel `-vok` passes (`JOBS`); no `Print Assumptions`. Written from the measurements; checked with `bash -n` only, not run on the full chain. The measurements above come from `~/vos-test/vosdrv.py`, not from this script.
