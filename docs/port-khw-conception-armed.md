# Conception : invariant `ArmedC` (remplace `ArmedS` dans le relais) (2026-12-10)

**Français** · [English](port-khw-conception-armed.en.md)

## FR
**Défaut.** `ArmedS s` = `ArmedHW h0 ∧ CfgInj ctxs` avec `ArmedHW` = `pmpcfg0 = cfgP0 ∧ meie = 0 ∧ mtvm = 0` (KStepIC l.48-59). `pmpcfg0` est la config PMP du processus COURANT : `cfgP0` n'est vraie que si le producteur court. Dans `AXst 2` le consommateur 2 court (`cfgP2 ≠ cfgP0`) : `ArmedS s` y est faux (`armed_not_cons`, d18). Donc `axs_relay_ok` (d15) a des hypothèses contradictoires, et `relay_turn_G` (D9b) est vrai par absurde.

**Décomposition.** Seul `pmpcfg0 = cfgP0` dépend du processus courant ; les trois autres morceaux sont indépendants :
`ArmedC s := ∀ décomposition Dyn de s, r_meie = 0 ∧ r_mtvm = 0 ∧ CfgInj (pr_npn imgP) ctxs`.
- `ArmedS s ⇒ ArmedC s` (trivial).
- `ArmedC s ∧ Good2L-producteur(pc ∈ 0x2000..0x3000 ou prologue) ⇒ ArmedS s` : `pmpcfg0 = cfgP0` se tire de `PmpPc pc h0` + `Dyn_cfg_cur` + `PcCfg` du mot 0 du contexte 0 (même calcul que `resume_pmp`, KOutQS l.333, qui rend `PmpPc` ; on utilise la direction inverse `PmpPc ⇒ pmpcfg0 = cfgP0`, comme `Hc0` de `KHwOutQ.good2L_pre_offQIF` l.132).

**Réponse à la question.** `ArmedS s'` se déduit à la sortie du relais SANS hypothèse sur `s` autre que `ArmedC s` : `pmpcfg0 = cfgP0` par `PmpPc` du producteur repris (réécrit par `resume_pmp`), `meie = 0` par `CsrKeepN` (dernier conjunct), `mtvm = 0` par `CsrKeepN` (`r_mtvm c2 = r_mtvm c0`) depuis `mtvm = 0` de `ArmedC s`, `CfgInj ctxs'` par `CfgInj_W0Same` (`W0Same` est exporté par le contrat de cycle : KOutQS l.84, KSafeGI l.180, KOutQN l.79) depuis `CfgInj ctxs`. Aucun nouvel invariant sur `ctxs[0]` n'est nécessaire (`CfgInj` + `W0Same` suffisent).

**Où l'invariant vit.** `AXs`/`AXst` ne changent PAS (D6/D8 intacts). `ArmedC` est une hypothèse/conclusion de la chaîne `prolog → cons → relais` :
1. Départ : `prolA_QOD_ok` reçoit `ArmedS` (vrai : producteur courant, `KOutQP.Good2LAr_ArmedS`, ou `armed_hboot` + `CfgInj` de l'image au reset) ⇒ `ArmedC`.
2. `axs_prol` (D6, conclusion `ArmedS s' ∧ HiNone s'` sur `Good2L s'` au consommateur 1) : fournit `ArmedC s'` par (1).
   ATTENTION : cette conclusion dit `ArmedS s'` au consommateur 1 ; si `Good2L s'` y est consommateur, elle est elle aussi contradictoire ; à vérifier par `armed_not_cons` avant de s'en servir ; sinon on ne garde que `ArmedC`.
3. `axs_cons_ok` (D8) ne conclut pas `ArmedC` : nouveau `axs_cons_okC` (module D11) = même énoncé + `ArmedC s ⇒ ArmedC s'`, par `CsrKeepN` + `W0Same` du cycle (mêmes lemmes que ci-dessus). D8 reste intact.
4. `axs_relay_ok` corrigé (D9c) : hypothèse `ArmedC s` (au lieu de `ArmedS s`), conclusion `ArmedS s'` dans la branche `QInfoAX`, `ArmedC s'` dans l'autre.

**Vérifications.** État initial réel : `armed_hboot` (`pmpcfg0 = cfgP0`, `meie = 0`, `mtvm = 0` au reset), `CfgInj` de l'image statique ⇒ `ArmedS` ⇒ `ArmedC` : tient. Premiers pas : le prologue tourne au producteur avec `ArmedS` vrai ; `prolA_QOD_ok` en tire `ArmedC` (aucun consommateur n'a couru). `sysinvQOD_step`/`_log` (D6) : ne lisent `ArmedS` qu'à `QInfoAX` (producteur courant) : fourni par (4). États `GoodIBnLF`/`GoodIOLF` : leur corps porte déjà `CfgInj`, `CsrKeep`, `meie = 0` (KGoodIB l.107) : `ArmedC` s'y lit sans nouvelle preuve.

**Énoncé (2) : `GoodIBnLF`.** La conclusion `Good2L imgP cs_img s'` doit devenir `QQLF cs_img s'` ; dans le cas `GoodIBrLF` (producteur repris par `ResumeRelB`) `QInfoAX` exige `CtxAll` : décision : `CtxAll` à l'état de départ du relais est ajoutée comme hypothèse `Good2L`-ou-`CtxAll` via `AXsInfo` ? NON (changerait D6). Décision retenue : le relais est démontré sous l'hypothèse supplémentaire `CtxAll (pr_npn imgP) ctxs` (lue dans `Dyn`+`QXfld`), fournie ensuite par la revue [`CtxAllS0`](port-khw-conception-ctxalls0.md).

## EN
**Flaw.** `ArmedS s` = `ArmedHW ∧ CfgInj`, with `ArmedHW` ⊇ `pmpcfg0 = cfgP0`, which is the PMP config of the CURRENT process; it is false whenever consumer 2 runs (`armed_not_cons`). So the corrected `axs_relay_ok` had contradictory hypotheses.
**Fix.** `ArmedC s` := process-independent part (`meie = 0 ∧ mtvm = 0 ∧ CfgInj`). `ArmedS s' ` at the producer is re-derived at relay exit from `ArmedC s` + `CsrKeepN` + `W0Same` (`CfgInj_W0Same`) + `PmpPc` of the resumed producer (`resume_pmp` direction reversed). `AXs`/`AXst` unchanged; D6/D8 stay intact; `ArmedC` is threaded through the chain prolog → cons → relay via new theorems `axs_cons_okC` (D11) and `axs_relay_ok` with `ArmedC s` (D9c). Reset: `armed_hboot` + image `CfgInj` give `ArmedS ⇒ ArmedC`. Case `GoodIBnLF`: conclusion becomes `QQLF cs_img s'`; `CtxAll` at the start is an extra hypothesis, discharged by the `CtxAllS0` review.
