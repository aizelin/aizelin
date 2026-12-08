# Non-vacuité du RTL par mutation (`top_exec_prove`)

**Français** · [English](mcy.en.md)

Variante maison de mcy (`mcy` existe dans l'OSS CAD Suite, non utilisé : opérateurs mutés par script Python, tâche formelle inchangée). Contrôle que la tâche `top_exec_prove` (`verif/formal/top_exec_props.v`) rejette des défauts introduits dans le Verilog engendré.

- Outil : `scripts/mcy-top.sh [N]` (WSL, `J` = parallélisme) ; `scripts/mcy-top.py` génère les mutants à partir de `mkTop_exec.v` (copie figée `verif/formal/gen/`, `formal-system.py --exec-inline`).
- Étages (`scripts/mcy-top.sh exec|dec|fetch`) : racines du cône de mutation = valeur d'`execNm` (`x_6__h38590`, `top_exec_prove`) ; les trois valeurs écrites dans d2e par les règles de décodage (`top_dec_prove`) ; `pc` et `pcUpdated` du fetch (`top_fetch_prove`) sans le cône de `proc_m7_pff_rv$port1__read`, que la propriété lit comme entrée (retrait).
- Opérateurs : `+`↔`-`, `&`↔`|`, `^`→`&`, `==`↔`!=`, `<`/`>`↔`>=`/`<=`, décalages, `*`→`+`, `1'b0`↔`1'b1`. Un seul changement par mutant.
- Vérification : BMC de profondeur 1, yices, comme la tâche `top_*_prove` ; le fichier non muté passe (témoin), le mutant `--mute-exec` est rejeté.

| Étage | Mutants | Rejetés | Survivants |
|---|---|---|---|
| exec | 53 | 52 | 1 (équivalent) |
| dec | 7 | 7 | 0 |
| fetch (cône sans l'entrée de retrait) | 2 | 2 | 0 |
| fetch (cône large, première passe) | 225 | 3 | 221 (hors étage), 1 non classé |

Survivant d'exec : `m0015`, branche `rem` : `a == 0x80000000` devient `a != 0x80000000` ; équivalent, car `a rem -1` vaut 0 dans les deux branches (pour `a = 0x80000000` le reste par valeurs absolues vaut aussi 0).

Fetch, cône large : les 221 survivants sont dans la logique de retrait, d'accès mémoire et de trap (`proc_m9_pff_rv…`, `x_16__h142724`, `WILL_FIRE_RL_proc_m13_repLd*`, lectures du banc de registres) qui alimente `wnext`/`pc` mais que `top_fetch_props.v` ne vérifie pas (relevée comme entrée) ; ils relèvent des tâches `top_mem`/`top_wb`/`top_trap`. Les trois mutants propres au fetch (`m7` en écriture, adresse `pc[1:0]`, somme de `x_6__h27791`) sont rejetés.

Limites : trois étages sur douze tâches `top_*` ; cône de `fetch` étroit (peu de mutants, la logique de la BTB est en registres) ; opérateurs seulement (ni constantes multi-bits, ni suppression d'assignations, ni mutation des registres) ; campagne de ≈ 1 à 5 min par étage.
