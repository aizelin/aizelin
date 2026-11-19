#!/usr/bin/env bash
# Rejeu de la preuve Sail en UNE passe, dans un clone neuf (celui qui compte pour la relecture).
#
# Usage : scripts/sail-replay-neuf.sh SOURCE REV BED CACHE SORTIE [JOBS]
#   SOURCE : dépôt git ou paquet (bundle) d'où cloner ;  REV : commit à rejouer (sha complet ou court)
#   BED    : bedrock2 construit (processor/end2end et scripts/mk-priv-bridge.sh faits, SpecExec.vo présent)
#   CACHE  : répertoire de travail d'un rejeu précédent dont on ne reprend que les étapes 1 à 3 de sail-proof.sh
#            (sources de Sail patchées, sortie Rocq retouchée, bibliothèques stdpp/SailStdpp, modèle compilé) : sail-riscv, gen, lib, model, .stamp,
#            config-coeur.json ; aucun journal ni .vo de preuve n'est repris
#   SORTIE : répertoire à créer (clone, répertoire de travail et journal y sont mis)
#   JOBS   : travailleurs de la préconstruction parallèle (défaut 3 : cinq modules pèsent 5 Go résidents) ; mémoire : jusqu'à 10 Go virtuels chacun (5 Go résidents pour les plus lourds : un plafond virtuel de 6,5 Go fait échouer Rocq en silence : on ne pose plus de plafond virtuel, scripts/rocq-guard.py tue au-delà de 9 Go résidents sans vidage)
#
# Le clone est neuf : aucun .vo ni journal de preuve ne préexiste ; scripts/sail-proof.sh est lancé une fois, avec JOBS (préconstruction
# parallèle intégrée, voir son en-tête) puis ses contrôles ; la ligne finale du journal est « EXIT=<code> elapsed=<s> ».
set -euo pipefail
ulimit -c 0
SRC="${1:?source}"; REV="${2:?rev}"; BED="${3:?bedrock2}"; CACHE="${4:?cache}"; OUT="${5:?sortie}"; JOBS="${6:-3}"
test ! -e "$OUT" || { echo "ERREUR : $OUT existe déjà (un clone neuf demande un répertoire neuf)"; exit 1; }
mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"
if [ -f "$SRC" ]; then
  git init -q "$OUT/clone"; git -C "$OUT/clone" fetch -q "$SRC" "+refs/heads/*:refs/remotes/src/*"
else
  git clone -q --no-checkout "$SRC" "$OUT/clone"
fi
git -C "$OUT/clone" checkout -q --detach "$REV"
echo "tête rejouée : $(git -C "$OUT/clone" log --oneline -1)" | tee "$OUT/replay.log"
test -z "$(git -C "$OUT/clone" status --porcelain --ignored | grep -E '\.(vo|glob|vos|vok)$' || true)" || { echo "ERREUR : le clone contient des .vo"; exit 1; }
mkdir -p "$OUT/work"
for d in sail-riscv gen lib model; do test -e "$CACHE/$d" && cp -a "$CACHE/$d" "$OUT/work/$d"; done
for f in .stamp config-coeur.json; do test -e "$CACHE/$f" && cp -a "$CACHE/$f" "$OUT/work/$f"; done
ls "$OUT/work" | grep -E '\.log$' && { echo "ERREUR : journaux repris du cache"; exit 1; } || true
start=$(date +%s)
cd "$OUT/clone"
export WORK="$OUT/work" BED="$BED" JOBS="$JOBS"
set +e
timeout "${TIMEOUT:-14400}" scripts/sail-proof.sh 2>&1 | tee -a "$OUT/replay.log"
code="${PIPESTATUS[0]}"
set -e
echo "EXIT=$code elapsed=$(( $(date +%s) - start ))" | tee -a "$OUT/replay.log"
exit "$code"
