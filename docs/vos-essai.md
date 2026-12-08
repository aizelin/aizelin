# Essai `-vos` / `-vok` pour la mise au point des preuves du noyau

**Français** · [English](vos-essai.en.md)

Question : un changement d'invariant (KChain8, KStepIE…) recompile toute la chaîne (heures). Peut-on compiler en `-vos` (énoncés, corps opaques sautés) pendant la mise au point, puis vérifier les preuves en `-vok`, et garder le build complet pour la validation finale ?

## Protocole (2026-12-08)

Rocq 9.2, WSL partagé, un seul `rocq c` à la fois (`-j 1`), dossiers privés `~/vos-test/{A,B}` (A : normal, B : `-vos`), sources et `.vo` des prérequis copiés de `~/j7-kb`. Chaîne : KChain8 et les 21 modules qui en dépendent jusqu'à KChain10, KFinalC, KIsoMem, KOutP, KIrqPhase, KReset (22 modules). Les modules lourds (KLoopI 2 640 s, KIrqCycle 648 s, KOutQN 915 s…) sont hors chaîne : 121 modules dépendent de KChain8, ≈ 9 900 s en build normal.

## Mesures (22 modules)

| Étape | Durée |
|---|---|
| (1) build normal (`.vo`) | 206 s |
| (2) `-vos` seul | 58 s (3,6× plus rapide) |
| (3) `-vok` ensuite, séquentiel | 196 s |
| (4) corps d'une preuve de KChain8 modifié : normal | 271 s (KChain8 + 21 dépendants) |
| (4) idem en `-vos` (KChain8 6 s + 21 dépendants 31 s) + `-vok` de KChain8 (8 s) | 44 s, soit 6,1× |
| (5) énoncé modifié (lemme ajouté) : normal | 210 s |
| (5) idem en `-vos` (6 + 26 s) + `-vok` de KChain8 (6 s) | 38 s, soit 5,5× |

Dispersion : le même travail normal a pris 182 à 271 s selon la charge de WSL ; les rapports sont indicatifs.

## Constats

- `Require` marche avec les `.vos` : en `-vos` et `-vok`, les dépendances sont lues en `.vos` ; un `rocq c` ordinaire ne les trouve pas (« Unable to locate library … while searching for a .vos file »).
- En mode normal, un dépendant ne peut pas être gardé après modification d'un prérequis : `KReset` recompilé seul avec un `KChain8.vo` neuf échoue (code 1, digests).
- Le `.vos` de KChain8 change aussi quand seul un corps change (même taille, contenu différent) : avec `make` à dates, tous les dépendants se recompilent en `-vos`, mais pour 31 s au lieu de 264 s.
- Rocq 9.2 : `-vok` réussit (code 0) sans écrire de `.vok` ; le script tient un témoin `.vokstamp`.
- `Print Assumptions` : en `-vos`, aucune sortie ; en `-vok`, la liste d'axiomes de `KChain8.live_all2` est celle du build normal (les fins de sortie coïncident ; non comparée en entier). Ne pas s'y fier : la validation reste le build complet en OUT neuf (`scripts/kernel-build.sh`, `PA=1`).
- Limite : `-vos` ne voit pas une erreur dans la preuve d'un dépendant ; `-vok` la montre, en parallèle possible (chaque module ne lit que des `.vos`), non mesuré ici.

## Verdict

Gain net (> 2× sur le scénario 4 : 6×). Pour les modules lourds de la chaîne complète, l'extrapolation (≈ 3,6× sur la compilation, plus `-vok` parallèle) n'est pas mesurée.

## Patch proposé

`scripts/kernel-build-vos.sh` (variante de `kernel-build.sh`, non appliquée à l'existant) : cibles `.vos` ; `VOK=1` ajoute les passes `-vok` en parallèle (`JOBS`) ; pas de `Print Assumptions`. Écrit d'après les mesures ; vérifié par `bash -n` seulement, non exécuté sur la chaîne complète. Les mesures ci-dessus viennent de `~/vos-test/vosdrv.py`, pas de ce script.
