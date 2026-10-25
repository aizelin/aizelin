# C7 — vivacité de la sortie : le système écrit effectivement le message (cadrage, 2026-10-25)

**But.** C6 (`KHwOut.hw_output`) est une propriété de sûreté : la sortie observée est toujours un préfixe du message répété, mais rien ne dit qu'elle avance. C7 démontre qu'elle avance : depuis le reset, pour tout `n`, **toute exécution** de la machine (plateforme privilégiée, pas `XS` = un `run1`) atteint un état dont le journal vaut `outlog n` — `n` caractères écrits.

**Pourquoi c'est vrai.** L'automate de `KOut` (six états A–F) avance d'une transition par phase (phase utilisateur puis cycle du noyau) ; l'écriture a lieu sur la transition D → E. Mesure : le nombre de phases avant la prochaine écriture (D : 1 ; C : 2 ; B, F : 3 ; A, E : 4). Chaque phase sans écriture fait strictement décroître la mesure ; donc au plus quatre phases séparent deux écritures, et chaque phase est finie (`UT`, `RT` sont des « toute exécution atteint »).

**Étapes.**
1. `mu` (mesure, par le pc du processus courant) ; `auto_next` renforcé : la phase écrit (`GoodO (k + 1)`) ou garde `k` en faisant décroître la mesure.
2. `goodO_reach` : depuis `GoodO k`, toute exécution atteint `GoodO (k + 1)` (récurrence sur la mesure, `UT_XS`, `RT_XS`).
3. `system_output_live` : depuis le reset, pour tout `n`, toute exécution atteint `GoodO n` (donc `logOf s = outlog n`).

**Ce que C7 ne couvre pas.** La vivacité est démontrée sur la machine de spécification (`run1`), pas sur le processeur Kami : la sémantique de Kami (`Behavior`) n'impose aucune équité (une trace où aucune règle ne s'exécute est permise), et `p4mm_priv_sound` ne relie que les préfixes d'exécution. Relier la progression du pipeline à celle de la spécification demanderait une preuve de progrès du processeur, hors de ce chantier.
