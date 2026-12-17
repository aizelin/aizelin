# exec-invariants: proof invariants tested on the real execution

[Français](exec-invariants.md) · **English**

**This is a test, not a proof.** Each predicate is a hand-written Python translation of a Rocq statement; it may diverge from the original (lost abstraction, forgotten case). A predicate that holds over N steps proves nothing; a predicate that breaks points at a statement to review before proving it.

## Contents

- `scripts/image-emu.py`: RV32IM + Zicsr emulator of the real image (`proofs/kernel/KImageWords.v`, 64 KiB RAM), extended with the `mie` (0x304) and `mip` (0x344) CSRs, machine interrupt entry and a CLINT (`mtime` = step count, `mtimecmp`, `msip`). Semantics: `proofs/priv/PrivPlatform.v` l.279-313 (`irq_pend`, `irq_takenR`, `irq_code`, `irq_final`: `mepc` = pc, `mtval` = 0, `MPIE` ← `MIE`, `MIE` ← 0, `MPP` ← mode, mode M, pc ← `mtvec` base; MSI beats MTI; always taken in U mode, in M mode only if `MIE`) and `proofs/priv/CsrSpec.v` l.705, 740 (`mip`: only MSIP readable, read-only).
- `scripts/exec-invariants.py`: runs the image from reset, evaluates the predicates of `verif/invariants/*.py` after every step (each cites the Rocq file and lines it translates), reports for each predicate the first step that breaks it with the full state (registers, CSRs, mstatus, kernel: `cur`, saved context pcs, last 10 steps).
- Scenarios (`--scenario`, repeatable): `none`; `at:K` (`mtimecmp` = K: MTIP rises at step K and stays, like a CLINT); `pulse:K` (MTIP for one step, oracle); `rand:SEED[:P]` (random MTIP per step). The MTIP wire is an oracle in the specification (`PrivPlatform.v` l.281), hence these three forms.

```
python3 scripts/exec-invariants.py [--instrs N] [--scenario S]... [--only NAME,...] [--list]
```

Exit code 1 if a predicate breaks, except expected breaks (field `known`: `static_ok`, `mie_write_anywhere`, `ArmedHW_user`), reported as "expected". Default: 200,000 steps, seven scenarios.

## Predicates

| Name | Rocq statement translated | Result on this repository's image |
|---|---|---|
| `static_ok` | `KHwIrq.v` l.28-32, 51-54: no executable word (`xranges`) writes `mie` | **breaks** at step 94 (scenario `none`): `0x270 csrw mie, zero` (kernel entry trampoline); the statement is false |
| `mie_write_anywhere` | information (outside the statement) | `0xdc csrw mie, 0x80` (boot, MTIE = 1), outside `xranges` |
| `smoke_img`, `smoke_reset` | `Smoke.v` l.19-24, 27-29, 49-51: words 0, 0x270, 0x2074; reset (mie, pmpcfg0, pmpaddr0 zero, pc 0, mode M) | hold. Not translated: premises of `smoke_reset_premises` (`regs_initialized`, `xs_img2`, `riscvMemInit`), Rocq in nature |
| `MieR` | `KernelMie.v` l.43-45: in M mode, MIE = 0 and (MPP = 3 → MPIE = 0) | holds |
| `IrqOffI_after_kernel` | `KStepIA.v` l.36: MTIE = MSIE = 0 in every user state after the first kernel entry | holds |
| `HiNone_access` | `KMemHi.v` l.86, 99; `KChain8.v` l.99: no access outside RAM and the port | holds |
| `PmpAny_user` | `KernelUProd.v` l.40: pmpcfg0 ∈ {cfgP0, cfgP1, cfgP2} in U mode | holds |
| `ArmedHW_user` | `KStepIC.v` l.48-49, 58 (`ArmedHW`, `ArmedS`): pmpcfg0 = cfgP0, MEIE = 0, mtvec mode = 0, in every user state | breaks at step 355: pmpcfg0 = cfgP1 while the consumer (`cur` = 1) runs. `ArmedS` is therefore not true of every user state |
| `ArmedHW_user_cur0` | same statement, restricted to `cur` = 0 (only use: `KOutQD6.v` l.85-90, `KOutQD10.v` l.54 in the `RISC-V-portkhw-d` tree) | holds |
| `AXs_or_prolog` | `KOutQD.v` l.58-81 (`ProdSavedX`, `QXfld`, `AXsInfo`, `AXs`) and `QInfoAX` (`KUConProlQI.v` l.135), `RISC-V-portkhw-d` tree, read-only | holds (see below) |

`AXs_or_prolog`: at each `mret` to U mode, while the output port is empty and the producer has not made its `ecall` at 0x2074, either `cur` ∈ {1, 2} and the producer's saved pc (context 0, word 32, at 0x840 + 128) lies in 0x2000..0x2078, or `cur` = 0 and the pc lies in the prologue. Not translated: `Dyn`, the empty queues (`q0of`, `q1of`), `RchX`, `CfgInj`. Result: 66 `at:K` scenarios (K from 25 to 220, 30,000 steps), 6 of which actually take the prologue interrupt; no counterexample. Only the prologue runs with MTIE = 1: interrupts are possible there only in a short window.

## Limits

- Partial translations: a predicate that holds may hide a divergence from the Rocq statement (true of everything touching `Dyn`, the queues and the abstractions).
- One image, one trace per scenario; the kernel never rearms the timer, so MTIP stays high (`at:K`) or follows the chosen oracle.
- Abstract invariants (`init_not_in_RL`, `qi-rl.py`) are not translated.
- `image-emu.py`: same status of cross-check independent of Coq and Kami, not a proof.
