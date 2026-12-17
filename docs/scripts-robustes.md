# Scripts robustes : un échec d'outil ne devient jamais un succès

**Français** · [English](scripts-robustes.en.md)

Un script de vérification rend 0 seulement si l'outil qu'il appelle a réussi. Le cas typique du défaut : `sby … | grep | sed` rend le code de `sed`, donc 0 quand `sby` échoue ; `verifier-tout.sh` juge au code de sortie.

## Outils

| Outil | Rôle |
|---|---|
| `scripts/lint-scripts.py` | repère : tube sans `set -o pipefail`, `| grep -q` ou `| head` sous `pipefail` (SIGPIPE, code 141), `.sh` en CRLF, `ulimit -v`, chemin en dur `/home/<nom>` ou `D:/aizelin`, `pgrep` sur `rocq c` sans `rocqworker`. Code 1 s'il reste une trouvaille. Exceptions motivées (motif obligatoire) : `scripts/lint-scripts.allow`. |
| `scripts/test-echecs-forces.sh [RACINE]` | échecs forcés rapides (bouchons `sby`, miter, `rocqchk` qui échouent, aucune preuve lancée) ; code 0 si tous remontent. Pour l'état d'avant : `git archive main scripts verif env \| tar -x -C D`, puis `RACINE=D`. |
| `scripts/build-lock.sh` | à sourcer : N places `flock` (`~/.cache/aizelin/slot-K.lock`, N = 3), refus d'un doublon de la même cible, attente de `MemAvailable`. Test : `scripts/test-build-lock.sh` (WSL). Branché dans `formal-sched-parts.sh` et `kernel-build.sh` (cible propre à chaque `OUT` ; `BUILD_LOCK=0` pour s'en passer). |

`pgrep -f "rocq c"` ne voit pas `rocqworker --kind=compile` : le verrou par nom de cible remplace ce contrôle.

## Outils frères (`OUTILS`)

Six outils tirés de ce dépôt vivent dans des dépôts frères (`../outils/<nom>`, ou le dossier que nomme `OUTILS`). Un script qui en a un équivalent interne délègue à l'outil s'il est présent et garde son contrôle interne sinon ; `OUTILS=interne` force le contrôle interne. Dans un clone WSL (`~/risc-v`), `../outils` n'existe pas : donner `OUTILS=/mnt/d/…/outils` ou cloner les outils à côté.

| Outil | Branché dans | Résultat sur le projet |
|---|---|---|
| `doc-claims` | `scripts/claims-check.py` (repli : contrôle interne) | `docs/claims.toml` : 40 affirmations, 0 écart, par l'outil et par le repli |
| `rocq-ledger` | `scripts/kernel-build.sh` : `$OUT/kernel-build.ledger` (`fresh`, `cost` avec `TIMING=1`) ; sauté sans l'outil | build de 150 `.vo` : 0 incohérent, 0 périmé ; somme 8 174 s, chemin critique 6 892 s (fin `KHwOutQ`) |
| `qed-bisect` | à la main (`proofs/CLAUDE.md`) | `check_windowm` (`KHwMie.v`, `Qed` de 30 à 81 s) : `rewrite forallb_forall in S` +58 s, `split; lia` +22 s |
| `nextpnr-netlist-check` | `scripts/t5-struct.py` (repli : contrôle interne) | `clint.v`, `uart_tx.v` routés : 1 310 et 140 formes canoniques, 0 écart, six mutants réfutés, outil et repli identiques |
| `bsc-sched-check` | à la main (`verif/CLAUDE.md`) ; `scripts/formal-sched.py` reste le contrôle de `mkTop` | `mkTop` refusé (sous-module `mkBramInst`) ; colle T6 `mkG` (`SysMem_8`) enveloppée, relais en règles : acceptée (11 registres, 2 règles, 17 assertions), deux mutants `--mutate-fire` réfutés, preuve complète non conclue en 25 min (yices) |
| `claude-guardrails` | crochets de `D:/aizelin/.claude/settings.json` (sessions ouvertes sur le dossier parent) | 15 tests passent ; refuse `until … sleep` et `ulimit -v`, laisse passer le reste |

## Mesures du lint

| | avant (`main` fc24fd2) | après |
|---|---|---|
| fichiers `.sh` suivis | 113 | 113 |
| fichiers avec tube sans `pipefail` | 52 (la mesure à 61 compte aussi les `|` des chaînes et des programmes `awk`) | 0 non excusé ; 29 excusés avec motif (affichage, mesure, construction ; verdict pris ailleurs) |
| `ulimit -v` | 1 (`hw/asic/drc/run_tiles.sh`) | excusé (motif) |
| CRLF, chemin en dur, `pgrep` sans `rocqworker` | 0 | 0 |
| `\| grep -q` sous `pipefail` (règle ajoutée) | 4 corrigés (`setup-bsc`, `setup-ubuntu`, `sail-setup`, `t4-mul-preuve`) | 0 ; 10 excusés (producteur d'une ligne, affichage) |
| lecture de `free -m` | 2 | 0 (`/proc/meminfo`, `MemAvailable`) |

## Échecs forcés (avant → après)

Code de sortie quand l'outil appelé échoue.

| Script | Échec forcé | Avant | Après |
|---|---|---|---|
| `formal-ni.sh` | `sby` rend 3 | **0** | 3 |
| `formal-tc.sh` | `sby` rend 3 | 3 | 3 |
| `fid-all.sh` | le miter d'une règle rend une erreur | **0** | 1 |
| `fid-mut.sh` | un mutant n'est pas réfuté | **0** | 1 |
| `coqchk-all.sh` | `rocqchk` rend 1 | **0** | 1 |
| `verifier-tout.sh --rapide` | `check-docs.py` rend 1 | 1 | 1 |

`verifier-tout.sh` agrège bien : chaque critère est jugé au code de sortie de sa commande (`crit`), le résumé compte les critères non OK et sort 1 s'il en reste ; C2 est jugé au résumé de `kernel-build.sh`.

Corrections de même patron, non éprouvées par échec forcé (elles demandent un Verilog engendré, bedrock2 ou une chaîne de compilation) : `formal-m.sh`, `formal-sched.sh`, `formal-system.sh` (`sby > sby.out`, `rc=$?`, le filtre ne juge plus), `formal-tc-sys.sh` (`exit $rc` ajouté), `formal-sched-parts.sh`, `fid-gen.sh`, `fid-ns.sh`, `fid-ops.sh`, `fid-miter.sh` (code de `sby`), `abi-compcert.sh`, `t8-validate*.sh`, `t8-replay.sh`, `t8-dump-coverage.sh`, `validate-user.sh`, `nproc-sim.sh`, `relais-step0.sh`, `spec-check.sh`, `irq-noyau.sh`.

Gardes de `build-user.sh`, `boot-porte-test.sh`, `sha512-test.sh` : `{ awk …; } | grep -q .` rendait « rien trouvé » quand `awk` échouait (fichier `.dis` absent) ; chaque `awk` est maintenant capturé seul (`g1=$(awk …)`), l'échec arrête le script. Même correction pour les contrôles d'axiomes (`abi-compcert.sh`, `fid-gen.sh`, `t8-validate.sh`).

## Pièges

- `cmd | grep -q` sous `pipefail` : `grep -q` ferme le tube, `cmd` meurt par SIGPIPE, le tube rend 141 et le test est faux. Écrire dans un fichier ou une variable.
- `cmd | filtre || rc=${PIPESTATUS[0]}` ne voit un échec de `cmd` que si le filtre échoue aussi : écrire `cmd > f.out 2>&1 || rc=$?`, puis filtrer `f.out`.
- `kernel-build.sh` : excusé dans le lint (tube `make | tee | grep` voulu tolérant, verdict lu dans `kernel-build.summary`).

Ligne proposée pour la CI légère : `python3 scripts/lint-scripts.py` (quelques centaines de ms, sans outil).
