# vacuity-guard (prototype)

[Français](vacuity-guard.md) · **English**

> **Scope.** State as of 2026-12-07. Since 2026-12-11, `H_prol_irqoff` is no longer a hypothesis of the output theorem (`KOutQD12.hw_system_Q_out_D`, [tcb.md](tcb.en.md)).

Non-vacuity check: are the central hypotheses and invariants of the Q family (`HInvQO`, `SysInvQO`, `hw_system_Q_out`) satisfied by the real image and the real reset state? An invariant that is false on the initial state makes a theorem vacuous (precedents: `static_ok`, `init_not_in_RL`).

## Contents

- `proofs/kernel/Smoke.v`: new file, no existing proof modified. Compiles in a few seconds against already-built `.vo` files.
- `scripts/vacuity-mutants.py`: recompiles `Smoke.v` alone with one mutation per line marked `(* MUT:name *)`; a mutant is rejected if compilation fails. Output: a table; exit code 1 if a mutant survives or the base does not compile.

Run (WSL, `.vo` files of a fresh clone, read-only copy):

```
python3 scripts/vacuity-mutants.py [--kb ~/kernel-build] [--b2 deps/bedrock2] [name ...]
```

## What `Smoke.v` establishes

| Block | Statement | Means |
|---|---|---|
| A | expected image words: address 0 (`addi sp`), 0x270 (trampoline), 0x2074 (`ecall` of the first send, site of `ProlIrqU`); 8,192 words | `vm_compute` on `img_words` (never the 32,768-byte map) |
| B | Kami reset: `h_mie`, `h_mtie`, `pmpcfg0`, `pmpaddr0` zero | `eq_refl` |
| C | premises of `sysinvQO_reset` other than `H_prol_irqoff`, on the real reset: `hw_okM h_reset`, `MieR`, initialised registers, `incl xs_img2 (kamiXAddrs 12)`, `riscvMemInit 15 img_vec = img_mem` | existing lemmas assembled |
| D | `H_prol_irqoff -> HInvQO kreset`; pc 0, mode M | `hinvQO_reset` |

`Print Assumptions`: `smoke_reset_premises` axiom-free; `smoke_hinvQO_reset`: `propositional_extensionality`, `functional_extensionality_dep` (already listed in `docs/tcb.md`).

## Mutants (initial set)

`image-mot-boot`, `image-mot-tremplin`, `image-ecall-prologue` (image word or address changed), `reset-mie` (MIE = 1 at reset), `xaddrs-taille` (executable memory 12 → 11). Result of the last run: see "Results" below.

## Limits: what is not instantiated

- **`H_prol_irqoff`** is not proved and cannot be instantiated cheaply: its non-vacuity requires producing a state `s` with `QInfoAX cs_img s`, a prologue path `ProlIrqU s u` and a taken interrupt `irq_taken b u`, i.e. running the prologue 0x2000..0x2074 with MTIE = 1. Until then `hw_system_Q_out` is non-vacuous only up to this condition. To be handled in a proof session (explicit witness of the antecedent, like `T8StRetWitness.v`).
- `SysInvQO`, `GoodOQI`: not instantiated directly. `SysInvQO` of the reset state depends on `H_prol_irqoff` (`boot_sysinvQO`, `sysinvQO_reset`); `GoodOQI k s` comes from `QQIF cs_img s /\ QInfoI k s` for a kernel state, out of reach without running a kernel cycle.
- Mutants only touch `Smoke.v`: mutating a central definition (`KImageWords`, `KReset`) would require rebuilding about a hundred modules. The checks therefore compare the real image to expected values entered once.
- The `.vo` files come from a fresh clone at a different commit than `irq-phase2` (same files for `KHwOutQ`, `KOutQI`, `KImageHex2`, `KHwMem`, `KStepIE`, `KReset`, checked with `cmp`).

## Results (2026-12-07, `.vo` files of a fresh kernel build)

Base: compiles (34 s cold). 5/5 mutants rejected (1 s each: the error occurs when checking the statement, `Unable to unify` for image words, a typing failure for `h_mie` and `kamiXAddrs`). No non-vacuity defect found on the image and the reset; `H_prol_irqoff` remains the only uninstantiated point.
