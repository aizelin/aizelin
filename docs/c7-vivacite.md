# C7 — vivacité de la sortie : le système écrit effectivement le message (cadrage, 2026-10-25)

**Français** · [English](c7-vivacite.en.md)

> **Portée.** Vaut pour la version sans interruptions (tag `v0.5-t9-abi`) ; non démontré sur l'image actuelle.

**But.** C6 (`KHwOut.hw_output`) est une propriété de sûreté : la sortie observée est toujours un préfixe du message répété, mais rien ne dit qu'elle avance. C7 démontre qu'elle avance : depuis le reset, pour tout `n`, **toute exécution** de la machine (plateforme privilégiée, pas `XS` = un `run1`) atteint un état dont le journal vaut `outlog n` — `n` caractères écrits.

**Pourquoi c'est vrai.** L'automate de `KOut` (six états A–F dans cette version à deux processus ; trois processus : voir plus bas) avance d'une transition par phase (phase utilisateur puis cycle du noyau) ; l'écriture a lieu sur la transition D → E. Mesure : le nombre de phases avant la prochaine écriture (D : 1 ; C : 2 ; B, F : 3 ; A, E : 4). Chaque phase sans écriture fait strictement décroître la mesure ; donc au plus quatre phases séparent deux écritures, et chaque phase est finie (`UT`, `RT` sont des « toute exécution atteint »).

**Étapes.**
1. `mu` (mesure, par le pc du processus courant) ; `auto_next` renforcé : la phase écrit (`GoodO (k + 1)`) ou garde `k` en faisant décroître la mesure.
2. `goodO_reach` : depuis `GoodO k`, toute exécution atteint `GoodO (k + 1)` (récurrence sur la mesure, `UT_XS`, `RT_XS`).
3. `system_output_live` : depuis le reset, pour tout `n`, toute exécution atteint `GoodO n` (donc `logOf s = outlog n`).

**Ce que C7 ne couvre pas.** La vivacité est démontrée sur la machine de spécification (`run1`), pas sur le processeur Kami : la sémantique de Kami (`Behavior`) n'impose aucune équité (une trace où aucune règle ne s'exécute est permise), et `p4mm_priv_sound` ne relie que les préfixes d'exécution. Relier la progression du pipeline à celle de la spécification demanderait une preuve de progrès du processeur, hors de ce chantier. Le complément `KHwLive.hw_output_live` (ci-dessous) relie néanmoins la vivacité à chaque trace du processeur : quel que soit le point où le matériel en est, la suite de la sortie est inévitable au niveau de la spécification ; ce qui manque, et seulement cela, est que le matériel exécute effectivement des instructions (écart T14 de [docs/tcb.md](tcb.md)). **Fermé le 2026-10-27** au niveau de la sémantique de Kami : `KHwProg.p4mm_output_progress` (T14.5, [t14-progres-pipeline.md](t14-progres-pipeline.md) §9) — toute trace du processeur pipeliné se prolonge en une trace qui écrit au moins `n` caractères, pour tout `n`.

## Résultat (2026-10-25)

- `KOut.mu` / `muS` : la mesure, d'après le pc du processus courant (`mu_bounds` : entre 1 et 4). `auto_next` renforcé : sans écriture, `muS s' < mu pc` ; **`KOut.goodO_step_m`** : depuis `GoodO k`, toute exécution fait une phase et atteint `GoodO (k + 1)`, ou `GoodO k` avec une mesure strictement plus petite (`goodO_step` en est l'affaiblissement).
- `proofs/kernel/KLive.v` : `goodO_reach_m` (récurrence sur la mesure), **`goodO_reach`** : depuis `GoodO k`, toute exécution atteint `GoodO (k + 1)` ; `goodO_reach_n` : `GoodO (n + k)` ; **`system_output_live`** : depuis tout état de reset (pc 0, mode M, CSR valides, registres définis, RAM = l'image, journal vide), pour tout `n`, toute exécution atteint `GoodO n` ; **`system_output`** : depuis le reset, `SysInvO` (donc, en tout état atteint, journal `outlog j`, C6) **et**, pour tout `n`, toute exécution atteint un état de journal `outlog n`.
- Axiomes (`Print Assumptions`) : `goodO_step_m`, `goodO_reach`, `system_output_live`, `system_output` : `propositional_extensionality`, `functional_extensionality_dep`.

« Toute exécution atteint » est `runsTo XS` : toutes les exécutions de la machine de spécification (pas `run1`, issues normales et traps), en un nombre fini de pas ; avec `sat_step_nv` (tout pas a une issue, C6), il en existe toujours au moins une. Le nombre de pas n'est pas borné par l'énoncé (au plus quatre phases par caractère à deux processus, douze à trois).

## Complément : vu du processeur (`KHwLive.hw_output_live`, 2026-10-25)

**Question.** `system_output_live` part du reset de la machine de spécification. Le processeur Kami, lui, n'est relié à cette machine que trace par trace (`KHwOut.hw_output`) : à chaque trace `t` de `p4mm` correspond une machine `s` dont le journal est celui de `t` (`outlog j`). Que peut-on dire de la suite ?

**Réponse** (`proofs/kernel/KHwLive.v`). `HInvO s` fournit une machine ombre `s0` (mêmes registres, mémoire, CSR, mode et journal ; adresses exécutables en moins, `XLeM s0 s`) telle que toute exécution depuis `s0` atteint un bon état `GoodO k` (`SysInvO`). `sysinvO_live` : de là, pour tout `n`, toute exécution atteint `GoodO (n + k)` (`KLive.goodO_reach_n`). `runsTo_xle` transporte une exécution « toute exécution atteint » de la machine ombre à la machine de Kami : chaque pas de `s` est le pas correspondant de `s0` (`KernelXLe.sat_xle`), et le journal est le même (`XLeM_log`). D'où `hinvO_live` : depuis tout état qui vérifie `HInvO`, pour tout `n`, toute exécution atteint un état de journal `outlog k`, `k ≥ n`.

**`hw_output_live`** : pour toute trace `t` de `p4mm` depuis la mise sous tension, il existe `t'`, `s`, `j` avec `KamiLabelSeqR t t'`, `HInvO s`, `traces_related t' (getLog s)`, `getLog s = outlog j` (C6) **et**, pour tout `n`, `runsTo XS s (fun u => exists k, n <= k /\ getLog u = outlog k)` : quel que soit le point où le matériel en est, toute exécution de la spécification depuis ce point écrit au moins `n` caractères, pour tout `n`. Axiomes : `XLeM_log` aucun ; `runsTo_xle` : `functional_extensionality_dep` ; `sysinvO_live`, `hinvO_live` : `propositional_extensionality`, `functional_extensionality_dep` ; `hw_output_live` : de plus `eq_rect_eq` (ceux de `hw_output`).

**Ce qui reste, et pourquoi.** L'énoncé parle des exécutions de la spécification depuis la machine reliée, pas des traces futures du processeur. Pour conclure que le matériel écrit `n` caractères il faut encore que le processeur exécute des instructions : la sémantique de Kami (`Behavior`) admet des pas sans règle, et le raffinement `p4mm_priv_sound` est une inclusion de traces, donc une trace où le pipeline n'avance plus est une trace légale. Une vivacité inconditionnelle sur les traces de `p4mm` est donc fausse telle quelle ; la forme vraie serait « toute trace se prolonge en une trace qui écrit `n` caractères » (absence d'interblocage du pipeline), ce qui demande des invariants sur les règles de `p4mm` et dépasse ce chantier. C'est l'écart **T14** de [docs/tcb.md](tcb.md), constaté en simulation (703 caractères en 3 000 000 cycles, `scripts/demo.sh`) et attendu du scheduler Bluespec (toute règle activable tire à chaque cycle).

Vérifié depuis un clone neuf le 2026-10-25 (`~/risc-v-fresh12` : `c7-live` à `8728c4f`, 48 fichiers, 0 erreur, 24 min, démo RTL complète ; puis `c7-hw` à `8a0aed4`, `kernel-build.sh` rejoué en entier, 49 fichiers, 0 erreur, 23 min, mêmes axiomes) ; détail dans [docs/tcb.md](tcb.md).

**À trois processus** (branche `n3-etape2`, [cadrage](n-processus-cadrage.md) §6) : l'automate de `KOut` compte neuf états (A–F plus GB, GD, GF pour le processus 2) et la mesure `mu` va de 1 à 6 (`mu_bounds`) ; les bornes deviennent `6 (17 + Bk)` pas. Avec le relais à trois processus, ajouté ensuite, `mu` va de 1 à 12 et la borne est `12 (17 + Bk)` pas.
