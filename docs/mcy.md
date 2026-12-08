# Non-vacuité du RTL par mutation (`top_exec_prove`)

**Français** · [English](mcy.en.md)

Variante maison de mcy (`mcy` existe dans l'OSS CAD Suite, non utilisé : opérateurs mutés par script Python, tâche formelle inchangée). Contrôle que la tâche `top_exec_prove` (`verif/formal/top_exec_props.v`) rejette des défauts introduits dans le Verilog engendré.

- Outil : `scripts/mcy-top.sh [N]` (WSL, `J` = parallélisme) ; `scripts/mcy-top.py` génère les mutants à partir de `mkTop_exec.v` (copie figée `verif/formal/gen/`, `formal-system.py --exec-inline`).
- Domaine : les `assign` et blocs `always` du cône combinatoire de `x_6__h38590` (valeur déposée par `execNm`, celle que la propriété compare), soit 29 définitions.
- Opérateurs : `+`↔`-`, `&`↔`|`, `^`→`&`, `==`↔`!=`, `<`/`>`↔`>=`/`<=`, décalages, `*`→`+`, `1'b0`↔`1'b1`. Un seul changement par mutant.
- Vérification : BMC de profondeur 1, yices, comme `top_exec_prove` ; le fichier non muté passe (témoin), le mutant `--mute-exec` est rejeté.

| Mutants | Rejetés | Survivants |
|---|---|---|
| 53 | 52 | 1 (équivalent) |

Survivant : `m0015`, dans la branche `rem` : `a == 0x80000000` devient `a != 0x80000000` ; équivalent, car `a rem -1` vaut 0 dans les deux branches.

Limites : un seul étage (exécution) ; les autres tâches `top_*` ne sont pas couvertes ; opérateurs seulement (ni constantes multi-bits, ni suppression d'assignations, ni mutation des registres) ; temps de campagne ≈ 1 min.
