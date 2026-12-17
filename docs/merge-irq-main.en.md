# Merging irq-phase2 into main: design review and status

[Français](merge-irq-main.md) · **English**

Branch `mergetest` (worktree `RISC-V-mergetest`), started from `main` b0162fa; merges `irq-phase2` 3253285 (merge base 1871ba6b0a).
`main` is modified only after verification in a fresh clone (see the French version, section 3, step 5).

## 1. Image: the two lineages are independent

`KImageWords` changes against the merge base: main (relay N=3) touches 0xA54–0xA64 (endpoint tables TSRC = [0, 2], TDST = [2, 1]), 0x1C00–0x1C24 (5-instruction idle → 10-instruction relay) and 0x3028 (consumer `li a0, 1`); irq-phase2 touches 0x54, 0xD8–0xE4 (`boot_irq`), 0x270, 0x5D0–0x738 (kernel) and adds 8192 words above 0x8000 (64 KiB image, milestone 6b). No overlap: the merged image is irq-phase2's 16384 words with main's 13 words carried over (generated mechanically, `hex-to-coq.py --check` passes). Derived constants were carried over by hand (`KImageStat`, `KImageEx`, `KHwIrq`, `KHwMie`, and the irq-only files that bound the idle zone at 0x1C14: `KFootFine`, `KFrameL4c`, `KXProg`, `KUtRelC`, `KProgBytes`).

## 2. The hard part: the irq Q family assumes the old idle

Main's process 2 is a relay (receives on endpoint 0, sends on endpoint 1). The Q family of irq-phase2 (`KOutP`, `KOutQ*`, `KUConProlQ*`, `KHwOutQ`, `KNodeInv`…, about 5,000 lines) was written for an idle that only yields (resume points 0x1C08/0x1C10, `q0of qs = []`, `IdleRp`); with the relay these invariants are false. Main's rewritten `KOut` (measure `mu`, `q1of`) proves the relay output, but on the old `KHw*` family that the interrupts break (EXCLUDE in `scripts/kernel-build.sh`).
After the textual merge, neither chain proves the output of the merged image; merging into `main` before porting the Q family would lose `main`'s end-to-end output theorem. This blocks the merge.

## 3. Porting plan, T8, status

See the French version for the five steps. T8: irq-phase2's adaptations are mechanical (`Require KTrapIrq`, `boot_head` → `boot_regs`, `KHwOut` → `KHwOutCore`) and were carried over to main's files, including those main added. The merge is done; the build status is given in [tcb.en.md](tcb.en.md) (T16).
