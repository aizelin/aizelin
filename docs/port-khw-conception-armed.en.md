# Design: invariant `ArmedC` (replaces `ArmedS` in the relay) (2026-12-10)

[Français](port-khw-conception-armed.md) · **English**

(The French version, `port-khw-conception-armed.md`, carries the detailed derivation; this is the summary.)

**Flaw.** `ArmedS s` = `ArmedHW ∧ CfgInj`, with `ArmedHW` ⊇ `pmpcfg0 = cfgP0`, which is the PMP config of the CURRENT process; it is false whenever consumer 2 runs (`armed_not_cons`). So the corrected `axs_relay_ok` had contradictory hypotheses.

**Fix.** `ArmedC s` := process-independent part (`meie = 0 ∧ mtvm = 0 ∧ CfgInj`). `ArmedS s'` at the producer is re-derived at relay exit from `ArmedC s` + `CsrKeepN` + `W0Same` (`CfgInj_W0Same`) + `PmpPc` of the resumed producer (`resume_pmp` direction reversed). `AXs`/`AXst` unchanged; D6/D8 stay intact; `ArmedC` is threaded through the chain prolog → cons → relay via new theorems `axs_cons_okC` (D11) and `axs_relay_ok` with `ArmedC s` (D9c).

**Checks.** Reset: `armed_hboot` + image `CfgInj` give `ArmedS ⇒ ArmedC`. First steps: the prologue runs at the producer with `ArmedS` true, `prolA_QOD_ok` derives `ArmedC`. Case `GoodIBnLF`: the conclusion becomes `QQLF cs_img s'`; `CtxAll` at the start is an extra hypothesis, discharged by the [`CtxAllS0` review](port-khw-conception-ctxalls0.en.md).
