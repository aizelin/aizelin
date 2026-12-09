# Portage de la famille KHw sur l'invariant avec interruptions : cadrage

**Français** · [English](port-khw-cadrage.en.md)

État : cadrage (2026-12-09), `main` = cba0257, branche `port-khw`. Rien n'est prouvé ici ; les noms de lemmes ont été relevés par grep sur `proofs/kernel`, les estimations sont des ordres de grandeur. Contexte : [tcb.md](tcb.md) (T16), [tcb-journal.md](tcb-journal.md), [merge-irq-main-etat.md](merge-irq-main-etat.md), liste `DEFAULT_EXCLUDE` de `scripts/kernel-build.sh`.

## 0. Le problème

`KHwIrq.static_ok` énonce qu'aucune instruction de l'image dans les plages exécutables n'écrit `mie` (CSR 0x304). Depuis les interruptions elle est fausse (l'amorce 0xDC et le tremplin 0x270 l'écrivent). Tout ce qui s'appuie sur `IrqOff` (`mtie = msie = 0` conservé par la machine ombre `KHw.shadow_step`) est donc cassé : la famille des 19 modules. Les 19 ne sont importés par aucun module construit (grep de `Require` : seuls eux-mêmes se citent), donc les exclure ne perd rien d'autre que leurs théorèmes.

Les remplaçants prouvés :
- `KStepIG.hw_system_Q_iso` : `Behavior p4mm → ∃ t' s, KamiLabelSeqR t t' ∧ HInvQI s ∧ traces_related`, depuis `hinvQI_reset`, pas `hinvQI_step` (`sat_step_irq b` : `b` = ligne du timer quelconque). `HInvQI s := ∃ s0, XLeM s0 s ∧ SysInvQI s0` ; `SysInvQI s := runsTo XSI s (QQI cs_img)`. Sans hypothèse.
- `KHwOutQ.hw_system_Q_out (HP : H_prol_irqoff)` : comme `hw_output`, avec `HInvQO` et `∃ j, journal = outlog j`. `SysInvQO s := runsTo XSI s QOfin`, `QOfin := ∃ k, GoodOQI k s`.
- `KSafeNQ` : seule la partie noyau de `KSafeN` (`KSafeGWN`, `ksafeGWN_img_final`).
Axiomes de ces théorèmes : `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`.

Fait structurant : `XSI` (pas avec interruptions) remplace `XS` ; la forme générique `p4mm_priv_sound … HInv hinv_reset hinv_step` ne demande que `sat_step_irq b` pour tout `b`, donc **tout invariant de la forme `∃ s0, XLeM s0 s ∧ Sys s0` se branche sans toucher à Kami**. Un port = trouver `Sys` Q-ifié + trois lemmes (`_step`, `_reset`, projection).

## 1. Inventaire

Légende : **T** se transporte presque tel quel (renommage `HInvX → HInvQX`, `XS → XSI`) ; **R** à réécrire sur la famille Q ; **A** à abandonner / remplacer par une hypothèse nommée.

| Module | Énonçait | Dépend de | Sort |
|---|---|---|---|
| KHwIrq (153 l) | `static_ok : check_l img_bytes = true` ; `mieb`, `xranges`, `xs_img2_in` | KImageHex/2, KernelIrq/Run | **A** (faux). `xs_img2_in`, `word_at`, `windows` : ne servent qu'à lui. |
| KHw (136 l) | `IrqOff`, `HInv`, `shadow_step`, `hw_system` (sûreté mémoire de p4mm depuis le reset) | KHwIrq, KHwInv, KamiPrivEnd | **A** : remplacé par `hw_system_Q_iso`. Garder `s_shadow`, `xs_img2_kami` si utilisés (déjà réutilisés par `hinvQI_reset`). |
| KHwL (159 l) | `cs_img`, `system_from_reset_L`, `SysInvL`, `HInvL`, **`hw_system_abs`** (lien abstrait A5.2) | KHw, KHwIrq, KernelIrqRun | **R** : `cs_img` déjà dans la famille Q ; `hw_system_abs` à re-dériver de `SysInvQI` (lot B). |
| KHwSys (65 l) | `p4sysD` (modèle avec périphériques), `p4sysD_refines`, `hw_system_sys` : `HInv` sur le système complet | KHw, KSysDev/Mem/Proc | **T** : mêmes arguments avec `HInvQI`, si `p4sysD_refines` ne nomme pas `HInv` (à vérifier). |
| KHwSysOut (55 l) | `hw_output_sys`, `hw_system_iso_sys` | KHwSys, KHwOut, KHwIso | **T** (lot A) sur `hw_system_Q_out` / `hw_system_Q_iso`. |
| KHwOut (209 l) | `outlog`, `SysInvO`, `HInvO`, `hw_output` (journal = `outlog j`) | KHw, KOut | **Remplacé** par `KHwOutQ` (`outev`, `outlog_S`, `outlog_suffix`, `sysinvQO_log`, `hw_system_Q_out`). Rien à porter ; reste `HP`. |
| KHwIso (148 l) | `GoodI`, `SysInvI`, `HInvI`, `hw_system_iso` | KHw, KHwL, KIsoMem | **Remplacé** par `KStepIG.hw_system_Q_iso`. |
| KHwNI (101 l) | `NIPhase`, `GoodN`, `SysInvN`, `HInvN`, `hw_system_ni` (non-interférence des programmes utilisateur, hérite d'`iso`) | KHwIso, KernelUserNI | **R** (lot B) : `hw_system_ni` se déduit de `hw_system_iso` ; il faut un `PhaseNI` à travers l'interruption. Risque : la NI avec temps d'interruption observable doit être reformulée. |
| KServed (141 l) | `HInvOD`, `hw_served` : journal `outlog j` **et** mémoire hors `[0, 65536)` jamais écrite | KHwOut, KernelDom | **R** (lot C) : lemme de domaine `hinvOD_dom` à refaire sur `HInvQO` ; chercher d'abord ce que `KIrqMem` couvre. |
| KSpecRun (55 l) | `spec_run_inv`, `spec_run_output` : l'exécutable `SpecExec.exec_steps` depuis `s_reset` garde `HInvO` | KHwOut, SpecExec | **T** (lot C) : `SpecExec.exec_steps_inv` demande `∀ s, inv s → sat_step_irq b …`, exactement `hinvQO_step` ; `hinvQO_reset HP`, `hinvQO_log`. Hérite de `HP`. |
| KHwProg (140 l) | `liveI_ev`, `hinvO_ev`, `hw_output_progress` (le processeur pipeliné progresse) | KLive, KHwLive, KHwOut | **R** conditionnel (lot E). |
| KLive (105 l) | `goodO_reach(_n)`, `system_output_live` : depuis le reset, toute exécution `XS` atteint `GoodO n` | KHwOut, KOut | **A en l'état**, hypothèse nommée `H_output_live` (voir §4). |
| KHwLive (125 l) | `sysinvO_live`, `hinvO_live`, `hw_output_live` | KLive, KHwOut | idem, dépend de KLive. |
| KHwSimN (81 l) | `liveI_evN` (transport d'une exécution ombre en ≤ n pas `pstep` avec interruptions) | KHwLive | **A** avec les bornes, sauf si le lot E est fait. |
| KBoundSys (160 l), KBoundDischarge (145 l), KHwCycles (119 l) | `Bounded`, `KernelBound`, `output_char_cycles_final` (≤ `12·(17+Bk)` pas), `hw_char_cycles` (≤ `9·12 480` cycles par caractère, hypothèse matérielle `Hgap_K`) | KSafeN, KLive, KHwSimN | **A** sans hypothèse sur le timer (§4) ; remplacer par un énoncé sous hypothèse nommée sur la période du timer, si on le veut. |
| KResetN (76 l) | `system_from_reset_ON`, `reset_boot_steps` : 26 pas depuis le reset jusqu'à `GoodO 0` | KernelBootN, KHwOut | **R** (lot D) : l'amorce a changé (0xDC) ; le compte de pas est à recalculer, et `GoodO 0` devient `GoodOQI 0`, **que l'état initial n'atteint pas via `QInfoI`** (§2). |
| KSafeN (319 l) | `KSafeGWN`, `ksafeGWN_img_final`, `output_char_cycles_img` (partie journal) | KOut, KLive, KBoundDischarge | Partie noyau **faite** (`KSafeNQ`) ; partie `output_char_*` **A** avec les bornes. |

Comptes : 19 modules ; 4 remplacés sans reste (KHw, KHwOut, KHwIso, KHwIrq), 4 à porter (KHwSys, KHwSysOut, KSpecRun, KServed), 3 à réécrire (KHwL, KHwNI, KResetN), 8 liés à la vivacité/aux bornes (KLive, KHwLive, KHwProg, KHwSimN, KBoundSys, KBoundDischarge, KHwCycles, KSafeN partie sortie).

## 2. Revue de conception (une page) : l'invariant visé

Invariant visé, par famille : `HInvQ* s := ∃ s0, XLeM s0 s ∧ SysInvQ* s0`, `SysInvQ* s := runsTo XSI s Φ*` (Φ_I = `QQI cs_img`, Φ_O = `QOfin`). On rejoue la liste de contrôle de la leçon `init_not_in_RL` / `static_ok` :

1. **État initial réel (image, reset).** `hinvQI_reset` est démontré depuis `s_reset … img_vec` avec `s_shadow`, `hw_ok_reset`, `mie_reset`, `regs_init_kami` (KStepIG 551–617) : **tenu pour Φ_I**. Pour Φ_O : `boot_sysinvQO`/`sysinvQO_reset` ont besoin de `H_prol_irqoff`. Raison exacte (KOutQI `RL`, KUConProlQI `init_not_in_RL`) : le premier envoi du producteur est précédé du prologue 0x2000..0x2074 exécuté avec MTIE = 1 ; une interruption y mène à un consommateur courant avec le producteur sauvé avant son premier envoi, tuple initial `(0, 0x3000, f, 0, f, 0x1C00)` hors de `RL`. **C'est précisément le piège `init_not_in_RL`** : l'invariant de régime ne contient pas l'état d'amorce. Tout nouvel invariant (vivacité, domaine, NI) doit être vérifié sur cet état avant d'être écrit.
2. **Premiers pas.** Boot 26 pas (KResetN) puis `mret` en U avec `mie = 0x80`. Les interruptions deviennent prenables au premier pas utilisateur, avant tout envoi. Les 26 pas du boot s'exécutent en mode M sans interruption (MIE = 0) : `XS` suffit là, d'où l'idée de ne recompter que `boot_RTN` (constantes `length boot_head`, `boot_stub1`) et d'enchaîner `XSI`.
3. **Tous les chemins connus.** À contrôler par invariant : (a) prologue interrompu (`ProlIrqU`) ; (b) interruption pendant une trap/relais (zone idle 0x1C28, tremplin 0x270, sites 0x1C10/0x1C24) ; (c) interruption sur chaque site de `RL` (8 tuples) ; (d) état `Unch img_mem xs_img2` (code de l'image non modifié : doit être conservé par `XSI`, acquis dans `KStepIG`) ; (e) `PmpAny`, `UHi` (mémoire haute inaccessible) ; (f) pour KServed : le domaine mémoire pendant le handler d'interruption (écrit-il dans les contextes, au-delà de `[0,65536)` ?).
4. **Vivacité : l'invariant ne suffit pas.** `XSI` quantifie sur toute ligne `b`. Un timer adverse qui interrompt à chaque pas empêche le progrès ; aucune borne de cycles ou de pas ne peut être dérivée de `HInvQ*` seul. La vivacité demande une hypothèse sur `b` (équité : le timer ne tire pas plus d'une fois par quantum ; la reprogrammation de `mtimecmp` par le tremplin en est le mécanisme réel). Voilà pourquoi KLive / bornes ne sont pas un « port » mais une nouvelle spécification.
5. **Garde-fou général.** Chaque lot commence par un `Example`/`Lemma` de non-vacuité sur `kreset` (instancier l'invariant sur l'état initial et sur un état post-interruption du prologue) avant de démontrer le pas.

## 3. Plan en lots

| Lot | Contenu | Lemmes/chemins utiles | Estimation |
|---|---|---|---|
| A | Port `KHwSys`, `KHwSysOut` sur `HInvQI` / `HInvQO` (nouveau `KHwSysQ.v`) | `KHwSys.p4sysD`, `p4sysD_refines`, `sys_transfer` ; `KStepIG.hw_system_Q_iso`, `hinvQI_step`, `hinvQI_reset` ; `KamiPrivEnd.p4mm_priv_sound` | 1 session |
| B | `KHwL.hw_system_abs` re-dérivé ; `KHwNI.hw_system_ni` sur Q | `KStepIG.sysinvQI_armedAr`, `boot_sysinvQI`, `phase_isoL`, `IsoNextQ` ; `KernelUserNI`, `KHwNI.NIPhase/GoodN` ; `KHwL.hw_system_abs` | 2 à 3 sessions (la NI est le risque) |
| C | `KSpecRun` (`spec_run_inv/output`) sur `HInvQO` ; `KServed.hw_served` | `SpecExec.exec_steps_inv` ; `KHwOutQ.hinvQO_step`, `hinvQO_reset`, `hinvQO_log` ; `KServed.hinvOD_dom`, `getMem_withX`, `KernelDom` ; `KIrqMem` | 1,5 session (hérite de `HP`) |
| D | Démontrer `H_prol_irqoff` (§4), puis `KResetN` recompté | `KHwOutQ.ProlIrqU`, `H_prol_irqoff`, `boot_ctx`, `prolA_QO` ; `KOutQI.RL`, `QInfoI`, `AutoQI` ; `KUConProlQI.QInfoAX`, `QInfoAX_entry`, `init_not_in_RL`, `RchA_facts` ; `KernelBootN`, `KResetN.boot_RTN` | 3 à 5 sessions |
| E (optionnel) | Vivacité sous hypothèse d'équité du timer : `H_timer_fair` nommée, puis `goodOQI_reach`, `hw_output_live_Q`, `hw_output_progress_Q` | `KLive.goodO_reach` (modèle : mesure `KOut.mu` décroissante), `KHwProg.liveI_ev`, `KHwSimN.liveI_evN`, `T8ConsMsgAll.H_output_live` | 3 à 4 sessions, après D |
| F (optionnel) | Bornes de cycles sous la même hypothèse : `KSafeNQ` partie sortie, `KBound*`, `KHwCycles` | `KSafeNQ.ksafeGWN_img_final`, `KBoundDischarge.output_char_cycles_final`, `KHwCycles.hw_char_cycles` (`Hgap_K`) | 2 à 3 sessions, après E |
| Fin | Mettre à jour `DEFAULT_EXCLUDE`, tcb/tcb-journal, relancer le build en clone neuf | `scripts/kernel-build.sh` | 0,5 session |

Ordre de valeur/coût : A → C (hors `HP`) → B → D → fin ; E et F seulement sur décision (voir §4). Les lots A, B, C sont indépendants de D. Total A–D + fin : 8 à 12 sessions ; avec E–F : 13 à 19.

Sort des modules à la fin : les remplacés (KHwIrq, KHw, KHwOut, KHwIso) restent dans l'arbre sous un en-tête « OBSOLÈTE : remplacé par… » et dans `DEFAULT_EXCLUDE` (le tag `avant-fusion-irq-2026-12-09` garde leur état compilable) ; ceux de E/F idem si abandonnés. Aucun n'est supprimé.

## 4. Positions

**`H_prol_irqoff`.** À garder nommée jusqu'au lot D, puis démontrer (lot D, 3 à 5 sessions). Raisons : (i) tous les autres lots l'ignorent (isolation, NI, mémoire, système), elle ne bloque que le journal ; (ii) elle est honnête et bornée : elle ne dit pas « pas d'interruption » mais `SysInvQO` à l'entrée de l'interruption, sur le chemin `ProlIrqU` ; (iii) elle couvre des états conformes au chemin mais non atteignables, donc elle est peut-être trop forte et la démontrer telle quelle peut échouer : le premier geste du lot D est de **resserrer** `ProlIrqU` aux états atteignables depuis `QInfoAX cs_img`, puis d'étendre `RL` du tuple initial et des tuples du prologue (nouveau cas dans `QIfld`, pas du producteur depuis les nœuds du prologue). Alternative écartée : modifier l'amorce pour armer `mie` après le premier envoi (supprime `HP` par construction) : change l'image (`KImageWords`, hex, T8 174 fichiers, tables du relais), plus cher que la preuve.

**Vivacité et bornes (KLive, KHwLive, KHwProg, KBound*, KHwCycles, KHwSimN, KSafeN sortie).** Abandonnées en l'état : elles sont fausses ou vides sous un timer quelconque (§2.4). `T8ConsMsgAll` continue de prendre `H_output_live` en hypothèse nommée (énoncé inchangé, sur `XS` depuis le reset : à reformuler sur `XSI` avec `H_timer_fair` si E est fait). Décision : ne pas lancer E et F avant D ; les ouvrir seulement si on veut une revendication de vivacité dans le tcb. À la clôture, tcb dit « vivacité : hypothèse nommée », sans prétendre plus.

**KResetN.** Recompté dans D (le résultat « 26 pas » est un fait du boot, pas une propriété d'interruption).

## 5. Vérification

Ce document ne compile rien. Le build par défaut (152 modules) n'est pas touché. Contrôle : `scripts/check-docs.py`.

## 6. Lot D : revue de conception de `H_prol_irqoff` (2026-12-09, session `port-khw-d`)

**Constat : l'hypothèse est démontrable seulement si l'on change `SysInvQO`, pas en resserrant `ProlIrqU`.** `SysInvQO s := runsTo XSI s QOfin` demande d'atteindre `QOfin` (`∃ k, GoodOQI k`) en un nombre fini de pas pour toute ligne `b`. Après une interruption prise dans le prologue, le système repasse par le consommateur (0x3000), le relais (0x1C00), puis le producteur reprend **dans le prologue** (`QInfoAX`), où `b` peut tirer de nouveau aussitôt ; la branche infinie (interruption à chaque reprise) ne rencontre jamais `QOfin`, car (i) un contexte sauvé à un pc de `ProlPc` (0x2000..0x202c) n'est pas un `PCtxW` (`ProdPcOK` commence à 0x2030 : `r8` n'existe pas encore), donc `QIfld` ne tient pas, et (ii) le multiplet `(1, f, 0x3000, f, 0x1C00, f, 0, 0)` n'est pas dans `RL`. Dans le cas ordinaire (producteur interrompu après le premier envoi) l'état d'arrivée est dans `QOfin` tout de suite, d'où le succès de `runsTo` ; ici il ne l'est pas. Resserrer `ProlIrqU` aux états atteignables ne change rien : l'obstruction est dans le but, pas dans l'ensemble des `u`. (Le défaut n'est pas mécanisé comme réfutation ; l'argument est structurel, par lecture de `KOutQO.good2L_pre_armedQIFI`, `KOutQJ.autoQI_irq`, `KOutQN.irq_post_autoQI`.)

**Invariant juste.** `QOfinD := QOfin ∨ AX0 ∨ AXs`, `SysInvQOD s := runsTo XSI s QOfinD`, avec :
- `AX0` : producteur courant dans le prologue, avant le premier envoi : `QInfoAX cs_img` plus `QQIF` ; il contient l'état initial.
- `AXs` : consommateur (t = 1) ou relais (t = 2) courant, producteur sauvé dans le prologue (`ctxw ctxs 0 32 = pcZ n`, `ProlPc n`, registres sauvés avec `ProlRegs`), journal `outlog 0`, files vides, multiplet dans `RchX t f cp f rp f 0 0`.

Multiplets (module `proofs/kernel/KHwOutD.v`, **compilé, sans axiome**) : `RLX0` = {`(0,f,0x3000,f,0x1C00,f,0,0)`, `(1,f,0x3000,f,0x1C00,f,0,0)`, `(2,f,0x3068,f,0x1C00,f,0,0)`}, aucun dans `RL` (`RLX0_not_in_RL`) ; `RchX_nxt` : un tour sans interruption mène dans `RL ++ RLX0` ; `RchX_irq` : un tour perdu du producteur envoie `RchX 0` sur `RchX 1` ; `init_in_RchX`, `RchA_RchX` : non-vacuité sur l'état initial (`init_not_in_RL` contourné).

Transitions à démontrer : `AX0` →(interruption)→ `AXs` t=1 ; `AX0` →(premier envoi)→ `QOfin` (existe : `KUConProlQI.case_QPSAX`, `prolA_preQIFX`) ; `AXs` t=1 → `AXs` t=2 (`nxt` : `(2,f,0x3068,f,0x1C00)`) ; `AXs` t=2 → `AX0` avec `RchA cp rp` (`(0,f,0x3068,f,0x1C10,f,0,0)` est la première ligne de `RL`). Le résultat final se déduit sans `H_prol_irqoff` : `hinvQOD_reset` (état initial déjà dans `AX0`), `sysinvQOD_step`, `sysinvQOD_log`, puis `hw_system_Q_out` sans hypothèse ; les lots A et C se rebranchent en renommant `HInvQO` en `HInvQOD`.

**Reste (état de la passation, rien de ce qui suit n'est écrit)** :
1. `irq_post_AXs` : l'entrée d'interruption sur `QInfoAX` mène à `AXs` t=1. Modèle : `KOutQJ.autoQI_irq` (l.69) et `KOutQN.irq_post_autoQI` (l.283) ; les contrats `IrqBody`/`IrqExtra` sont déjà fournis par `irq_obligation` (voir `KOutQO.good2L_pre_armedQIFI`, branche `irq`) ; le champ producteur `PCtxW` est remplacé par le contexte de prologue.
2. Tours du consommateur et du relais depuis `AXs` : copies de `KOutQL.cons_next` (l.209) et du lemme du relais, avec la donnée du producteur remplacée ; les `UT` sont ceux de `KHwOutQ.good2L_pre_offQIF` (branche consommateur, l.171).
3. Reprise du producteur : depuis l'état d'arrivée du relais, `QInfoAX` (`PmpAny`, `UHi`, `NextPc`, `ProlRegs` depuis le contexte sauvé) ; puis `prolA_QO` sans `HP` (interruption → 1, envoi → `QOfin`).
4. `sysinvQOD_step` (modèle `KHwOutQ.sysinvQO_step`, l.224), `sysinvQOD_log` (l.265), `hinvQOD_*`, `hw_system_Q_out_D`, `Print Assumptions`.
5. Seconde partie : `KResetN` recompté (`KernelBootN`, `KResetN.boot_RTN`, 26 pas, amorce 0xDC) : non commencée.
Estimation : 3 à 4 sessions ; le module des tours de `AXs` est le plus lourd (Qed de 10 à 30 minutes).

**Passation 2 (2026-12-09, session `port-khw-d` bis, contexte à 200 k).** Fait et compilé (commit `bc84a50`, `proofs/kernel/KOutQD.v`, sans axiome) : `ProdSavedX ctxs` (producteur sauvé avant le premier envoi : `PCtxW` en 0x2030..0x2074, site 0x2074, index 0, ou `PrologCtx`), `QXfld`, `AXsInfo`, `AXs s := QQIF cs_img s ∧ AXsInfo s`, et `irq_post_AXs_fld` (contrat `IrqExtra` + champs de l'ancien état + `ProdSavedX ctxs'` ⇒ `QXfld` au processus 1). Constat de conception : une interruption en 0x2030..0x2074 sauve un `PCtxW` (pas `PrologCtx`) ; `PNode_ctx` (KUConProl l.355) donne la disjonction. À la reprise : producteur sauvé en `PCtxW` ⇒ arrivée dans `QOfin` (première ligne de `RL`, `RchA`), sauvé en `PrologCtx` ⇒ arrivée dans `QInfoAX` (AX0).
**Reste, dans l'ordre** : (1b) `irq_AX0` : brancher `irq_post_AXs_fld` dans la branche irq de `prolA_QO` en remplaçant `UT_XSI_TAUP` par `KOutQO.UT_XSI_TAULHQI` avec `Inv := PNode lg h0` (`KUConProl.pnode_step` l.316 ; `ProlNode_irq` l.325 ; `SavedFromSp` + `PNode_ctx` pour `ProdSavedX` : `SavedFromSp` se déduit de `IrqBody` champs 11–13 et de `IrqExtra` E1) ; modèle : `KOutQO` l.394–461 (`irq_obligation`, `ksafeGIW_img`, `IrqPostGW`) ; but : `r_mtvm = 0 ∧ runsTo XSI (irq_entry u) QOfinD` par `runsToDone` sur `AXs`. (2) tours consommateur et relais depuis `AXs` (copies de `KOutQL.cons_next` l.209 et du relais avec `RchX` ; `UT` de `KHwOutQ.good2L_pre_offQIF` l.171 ; branche irq : interruption dans le consommateur/relais reste `AXs` au processus suivant ; `RchX_nxt`, `RchX_irq`). (3) reprise du producteur depuis le relais (`QInfoAX` depuis `PrologCtx`, `QOfin` depuis `PCtxW`). (4) `QOfinD`, `SysInvQOD`, `sysinvQOD_step/_log`, `hinvQOD_*`, `hw_system_Q_out_D`, `Print Assumptions`. Compilation : `~/pkd-c.sh Module` (copie `~/portkhw-d-kb`, 190 fichiers, opam switch `riscv-verified`), `bash -c` WSL.

**Passation 3 (2026-12-09, session `port-khw-d` ter, contexte à 212 k).** Fait, compilé, commité (axiomes : `propositional_extensionality`, `functional_extensionality_dep` seulement) : (1b) terminé. `KOutQD2.v` (e41c768) : `PNodeX lg h u` (nœud du prologue, ou `ProdNodeQ … 0x2074 0` : producteur avant le premier envoi), `prolnodeX_succ`, `pnodeX_succ`, `pnodeX_step` (forme de `pnode_step`), `PNodeX_ctx : PNodeX → SavedFromSp ctxs u → ProdSavedX ctxs`. Constat : `PNode` seul ne suffit pas (le `ProdNode` n'impose ni site 0x2074 ni indice 0) ; on renforce l'invariant avec `ProdNodeQ` (entrée en 0x2030, s0 = 0). `KOutQD3.v` (ca1596b) : `irq_AX0` — hypothèses = champs de `QInfoAX` dépliés + `ArmedHW h0`, `CfgInj`, `PmpPc (getPc m0) h0`, `P` avec `P t → mpmode t = Machine ∧ TrapAny (phase_log …) h0 t`, `PC … s0 u`, `UT u P`, `Unch/NN/AlPc/LogSame/MemLo/MemHi u`, `PNodeX (getLog m0) h0 u`, `irq_taken b u` ; conclusion `r_mtvm (mpcsrs u) = 0 ∧ runsTo XSI (irq_entry u) AXs`. Au site d'appel (dans `prolA_QOD`, à écrire) : remplacer `UT_XSI_TAUP` par `KOutQO.UT_XSI_TAULHQI` avec `Inv := PNodeX (getLog m0) h0` (étape pas : `pnodeX_step`, entrée `Inv s0` : `left; ProlNode` depuis `n`, `Hrg`, `HEc`, `HUst`), `P` = `HUT` de `prolA_QO` (KHwOutQ l.373), `HPP` par `TrapAny_mode`, `HPc0` par `node_pmppc_A`.
**Reste, dans l'ordre** : (2) tours consommateur et relais depuis `AXs` (copies de `KOutQL.cons_next` l.209 et du relais, `RchX`, `RchX_nxt`, `RchX_irq` ; `UT` de `KHwOutQ.good2L_pre_offQIF` l.171 ; une interruption dans le consommateur/relais reste `AXs` au processus suivant) ; (3) reprise du producteur (`PrologCtx` ⇒ `QInfoAX`/AX0, `PCtxW` (site 0x2074, indice 0) ⇒ `QOfin`) ; (4) `AX0 := QInfoAX ∧ QQIF` (vérifier QQIF sur l'état initial : `IrqOffI` est faux au boot, `GoodOffCL` à lire d'abord), `QOfinD`, `SysInvQOD`, `prolA_QOD` (branche irq : `irq_AX0` ; branche envoi : comme `prolA_QO`), `sysinvQOD_step/_log`, `hinvQOD_*`, `hw_system_Q_out_D`, `Print Assumptions`. Compilation : `MSYS_NO_PATHCONV=1 wsl -d Ubuntu-24.04 -- bash -c '~/pkd-c.sh Module'` ; les `.vo` de KOutQD, KOutQD2, KOutQD3 sont dans `~/portkhw-d-kb`. Piège : `subst t` après la décomposition d'`IrqBody` avant d'utiliser `HCKN` ; `ex_intro` avec prédicat explicite pour `node_pmppc_A`.
