# C7 — vivacité de la sortie : le système écrit effectivement le message (cadrage, 2026-10-25)

**But.** C6 (`KHwOut.hw_output`) est une propriété de sûreté : la sortie observée est toujours un préfixe du message répété, mais rien ne dit qu'elle avance. C7 démontre qu'elle avance : depuis le reset, pour tout `n`, **toute exécution** de la machine (plateforme privilégiée, pas `XS` = un `run1`) atteint un état dont le journal vaut `outlog n` — `n` caractères écrits.

**Pourquoi c'est vrai.** L'automate de `KOut` (six états A–F) avance d'une transition par phase (phase utilisateur puis cycle du noyau) ; l'écriture a lieu sur la transition D → E. Mesure : le nombre de phases avant la prochaine écriture (D : 1 ; C : 2 ; B, F : 3 ; A, E : 4). Chaque phase sans écriture fait strictement décroître la mesure ; donc au plus quatre phases séparent deux écritures, et chaque phase est finie (`UT`, `RT` sont des « toute exécution atteint »).

**Étapes.**
1. `mu` (mesure, par le pc du processus courant) ; `auto_next` renforcé : la phase écrit (`GoodO (k + 1)`) ou garde `k` en faisant décroître la mesure.
2. `goodO_reach` : depuis `GoodO k`, toute exécution atteint `GoodO (k + 1)` (récurrence sur la mesure, `UT_XS`, `RT_XS`).
3. `system_output_live` : depuis le reset, pour tout `n`, toute exécution atteint `GoodO n` (donc `logOf s = outlog n`).

**Ce que C7 ne couvre pas.** La vivacité est démontrée sur la machine de spécification (`run1`), pas sur le processeur Kami : la sémantique de Kami (`Behavior`) n'impose aucune équité (une trace où aucune règle ne s'exécute est permise), et `p4mm_priv_sound` ne relie que les préfixes d'exécution. Relier la progression du pipeline à celle de la spécification demanderait une preuve de progrès du processeur, hors de ce chantier.

## Résultat (2026-10-25)

- `KOut.mu` / `muS` : la mesure, d'après le pc du processus courant (`mu_bounds` : entre 1 et 4). `auto_next` renforcé : sans écriture, `muS s' < mu pc` ; **`KOut.goodO_step_m`** : depuis `GoodO k`, toute exécution fait une phase et atteint `GoodO (k + 1)`, ou `GoodO k` avec une mesure strictement plus petite (`goodO_step` en est l'affaiblissement).
- `proofs/kernel/KLive.v` : `goodO_reach_m` (récurrence sur la mesure), **`goodO_reach`** : depuis `GoodO k`, toute exécution atteint `GoodO (k + 1)` ; `goodO_reach_n` : `GoodO (n + k)` ; **`system_output_live`** : depuis tout état de reset (pc 0, mode M, CSR valides, registres définis, RAM = l'image, journal vide), pour tout `n`, toute exécution atteint `GoodO n` ; **`system_output`** : depuis le reset, `SysInvO` (donc, en tout état atteint, journal `outlog j`, C6) **et**, pour tout `n`, toute exécution atteint un état de journal `outlog n`.
- Axiomes (`Print Assumptions`) : `goodO_step_m`, `goodO_reach`, `system_output_live`, `system_output` : `propositional_extensionality`, `functional_extensionality_dep`.

« Toute exécution atteint » est `runsTo XS` : toutes les exécutions de la machine de spécification (pas `run1`, issues normales et traps), en un nombre fini de pas ; avec `sat_step_nv` (tout pas a une issue, C6), il en existe toujours au moins une. Le nombre de pas n'est pas borné par l'énoncé (au plus quatre phases par caractère).
