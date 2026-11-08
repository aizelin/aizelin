# Contribuer à Aizelin

**Français** · [English](CONTRIBUTING.en.md)

Merci de l'intérêt. Aizelin est un projet de vérification : une contribution se juge à ce qu'elle laisse d'honnête dans la **base de confiance** ([docs/tcb.md](docs/tcb.md)).

## Les quatre règles

1. **Aucun lemme admis, aucun axiome nouveau.** Un `Print Assumptions` sur tout résultat nouveau ne doit lister que `propositional_extensionality`, `functional_extensionality_dep` et `eq_rect_eq`.
2. **Un écart reste écrit tant qu'il n'est pas fermé.** On n'écrit jamais « vérifié de bout en bout » sans citer ses hypothèses ; toute nouvelle hypothèse entre dans `docs/tcb.md`.
3. **Documentation bilingue.** Chaque document `X.md` a sa traduction `X.en.md`, modifiée dans le même commit. Le français fait référence. Contrôle : `python3 scripts/check-docs.py --depuis main`.
4. **Vérifié en clone neuf.** Avant de dire « fait », rejouer depuis un clone propre (`scripts/j0-build.sh`, puis `scripts/kernel-build.sh`) ou la partie touchée ; un résultat vu seulement dans un arbre de travail ne compte pas.

## Proposer un changement

- Ouvrir d'abord une *issue* si le changement touche la spécification, le noyau ou la base de confiance.
- Une branche par sujet ; des commits courts, avec une phrase sur le *pourquoi*.
- Contrôles légers rejoués par la CI : `python3 scripts/check-docs.py` et les tâches SymbiYosys rapides.
- Les gros calculs (noyau complet, environ 1 h ; reproduction complète, environ 3 h) se lancent à la main : dire dans la demande de fusion ce qui a été rejoué.

## Construire

Voir [README.md](README.md#démarrer) et [docs/setup-wsl.md](docs/setup-wsl.md). Cloner sous l'ext4 de WSL, jamais sous `/mnt/c`.

## Signaler une faille de preuve

Contre-exemple à un théorème, axiome caché, écart à la spécification : voir [SECURITY.md](SECURITY.md).
