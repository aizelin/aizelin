# Design review: `CtxAllS0` (2026-12-10)

[Français](port-khw-conception-ctxalls0.md) · **English**

(The French version, `port-khw-conception-ctxalls0.md`, carries the detailed path checks; this is the summary.)

**Problem.** `CtxAllS s` requires `CtxAll` (hence `USt3` on slot 32 of every process). A producer interrupted in the prologue (pc 0x2004..0x202c) is saved at that pc: false. `QInfoAX` (KUConProlQI l.135) also carries `CtxAll`, and the resumed producer (GoodIBrLF) keeps its stale slot 0, so `QInfoAX` is unrealisable after an interrupt in the prologue.

**Invariant kept.** `CtxAllS0 s := ∀ Dyn…, CtxAllI npn 0 ctxs ∧ (USt3 (slot 0) ∨ ProdSavedX ctxs)`; `QInfoAXI` = `QInfoAX` with `CtxAllI npn 0`; `QInfoAX → QInfoAXI` by `CtxAll_CtxAllI`. `ProdSavedX` depends only on the 36 words of slot 0, so it is carried across a cycle of a process ≠ 0 (slot 0 unchanged).

**Paths.** Real initial state (no interrupt): `CtxAll` of the boot `Good2L` gives the left disjunct. Interrupt in the prologue: `AXs` from `irq_AX0` gives `ProdSavedX`; `irq_AX0C` concludes `ArmedC ∧ CtxAllS0`. `axs_cons_okC`, the relay (`IB_after_cycle`, `relay_conv_IB`, `axs_prolI`) and the `QInfoI 0` branch were checked.

**Choice.** Minimal repair: new `CtxAllS0` and `QInfoAXI` in KOutQD11.v, adapted copies (suffix `I`/`0`) of the lemmas touched; D6-D10, KOutQD3, KUConProlQI intact.
