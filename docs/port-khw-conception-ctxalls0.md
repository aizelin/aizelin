# Revue de conception : `CtxAllS0` (2026-12-10)

**Français** · [English](port-khw-conception-ctxalls0.en.md)

**Problème.** `CtxAllS s` exige `CtxAll` (donc `USt3` sur l'emplacement 32 de chaque processus). Un producteur interrompu en prologue (pc 0x2004..0x202c) est sauvé à ce pc : faux. De plus `QInfoAX` (KUConProlQI l.135) porte lui aussi `CtxAll`, or le producteur repris (GoodIBrLF) garde son emplacement 0 périmé (pc de prologue) : `QInfoAX` est donc aussi irréalisable après interruption en prologue.

**Où `CtxAll` sert vraiment.**
- `proj1 HCtx0 0` (cycle_CCtx, IB_after_cycle) : seulement pour refaire `CtxAll` après un cycle d'un processus ≠ 0 (emplacement 0 inchangé).
- `relay_conv_IB` : alimente le `CtxAll` de `QInfoAX`.
- `prolA_preQIFX` (KUConProlQI l.151-) : n'emploie `Hctx` que par `CtxAll_CtxAllI _ 0` (pour `ksafeGWI2_img`) ; `Good2L_of_CycPostI` ne prend que `HC` (le cycle du producteur réécrit l'emplacement 0 en 0x2078). `CtxAllI 0` suffit.
- `good2L_pre_offXIFC` : l'état est `Good2L`, qui contient `CtxAll` : l'invariant de sortie se déduit de l'état (pas de réduction à prouver).

**Invariant retenu.**
`CtxAllS0 s := ∀ Dyn…, CtxAllI npn 0 ctxs ∧ (USt3 (slot 0) ∨ ProdSavedX ctxs)` ; `QInfoAXI` = `QInfoAX` avec `CtxAllI npn 0` ; `QInfoAX → QInfoAXI` par `CtxAll_CtxAllI`.
`ProdSavedX` ne dépend que des 36 mots de l'emplacement 0 (`PCtxW`, `PrologCtx` : `ctxw ctxs 0 k`), donc se transporte par un cycle de processus ≠ 0 (emplacement 0 inchangé, `Hslots`).

**Vérification des chemins.**
1. État initial réel : D10 (non-interruption) : `CtxAll` du `Good2L` de boot ⇒ `CtxAllS0` (gauche). Interruption en prologue : `AXs` issu de `irq_AX0` : `ProdSavedX` (droite) ; `CtxAllI 0` vient du `CtxAll` d'avant l'interruption (emplacement 0 exempté) : `irq_AX0C` conclut `ArmedC ∧ CtxAllS0`.
2. `axs_cons_okC` : consommateur depuis `Good2L` (CtxAll ⇒ gauche) ou `GoodIBnLF` (cycle_CCtx : `CtxAllI` du cycle, disjonction transportée).
3. Relais : `IB_after_cycle` (même transport), `relay_conv_IB` ⇒ `QInfoAXI` (de `CtxAllS0.1`), `axs_prolI` (copie de `axs_prol` via `prolA_preQIFXI`).
4. Branche `QInfoI 0` : sans `CtxAll`.
Sûr : `CtxAllI 0 ∧ (USt3 ∨ ProdSavedX)` est vrai de tous les états AXs construits ; il ne sert qu'en lecture de `CtxAllI`.

**Choix.** Réparation minimale : nouveaux `CtxAllS0` et `QInfoAXI` dans KOutQD11.v, copies adaptées (suffixe `I`/`0`) des lemmes touchés ; D6-D10, KOutQD3, KUConProlQI intacts.
