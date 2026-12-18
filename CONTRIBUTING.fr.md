# Contribuer à Aizelin

**Français** · [English](CONTRIBUTING.md)

Aizelin est un projet de vérification : un changement se juge à ce qu'il laisse d'honnête dans la **base de confiance** ([docs/tcb.md](docs/tcb.md)).

**Pour l'instant, le projet n'accepte pas de contributions de code** : les demandes de fusion (*pull requests*) ne sont pas examinées. Les *issues* sont bienvenues.

## Ce qui est bienvenu

- **Un écart** : une hypothèse oubliée, une phrase de la documentation plus forte que la preuve, un lien cassé, une différence entre le français et l'anglais. Ouvrir une *issue* avec le modèle « Gap or error » (en anglais ; les *issues* peuvent être rédigées en français), en donnant le fichier, l'énoncé et le commit.
- **Une reproduction qui échoue** : la commande lancée, la machine et la fin du journal.
- **Une faille de preuve ou de matériel** (contre-exemple à un théorème, axiome caché, Verilog qui s'écarte de la spécification) : d'abord en privé, voir [SECURITY.fr.md](SECURITY.fr.md).
- **Une proposition de changement** : la décrire dans une *issue* ; si elle est retenue, le projet la traite lui-même.

## Les quatre règles

Elles valent pour tout changement du dépôt. Une *issue* qui montre qu'une règle n'est pas tenue est un écart à signaler.

1. **Aucun lemme admis, aucun axiome nouveau.** Un `Print Assumptions` sur tout résultat nouveau ne doit lister que `propositional_extensionality`, `functional_extensionality_dep` et `eq_rect_eq`.
2. **Un écart reste écrit tant qu'il n'est pas fermé.** On n'écrit jamais « vérifié de bout en bout » sans citer ses hypothèses ; toute nouvelle hypothèse entre dans `docs/tcb.md`.
3. **Documentation bilingue.** Chaque page de `docs/` est `X.md` (français) avec sa traduction `X.en.md` ; les fichiers de façade (`README`, `CONTRIBUTING`, `SECURITY`, `PLAN`, `PLAN-2`) sont `X.md` (anglais) avec `X.fr.md` (français). Une traduction est modifiée dans le même commit. Le français fait référence. Contrôle : `python3 scripts/check-docs.py --depuis main`.
4. **Vérifié en clone neuf.** Avant de dire « fait », rejouer depuis un clone propre (`scripts/j0-build.sh`, puis `scripts/kernel-build.sh`) ou la partie touchée ; un résultat vu seulement dans un arbre de travail ne compte pas.

## Construire et contrôler

Voir [README.fr.md](README.fr.md#installation) et [docs/setup-wsl.md](docs/setup-wsl.md). Cloner sous l'ext4 de WSL, jamais sous `/mnt/c`. Contrôles légers rejoués par la CI : `python3 scripts/check-docs.py` et les tâches SymbiYosys rapides. Les gros calculs (noyau complet, environ 1 h ; reproduction complète, environ 3 h) se lancent à la main.
