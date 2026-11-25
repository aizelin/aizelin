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
for f in .stamp .contenu config-coeur.json; do test -e "$CACHE/$f" && cp -a "$CACHE/$f" "$OUT/work/$f"; done
ls "$OUT/work" | grep -E '\.log$' && { echo "ERREUR : journaux repris du cache"; exit 1; } || true
# Cache : vide (la chaîne Sail refait tout), ou muni de .contenu dont l'empreinte (gen, lib, model) est RECALCULÉE ici et doit l'égaler ;
# un cache sans .contenu, ou modifié depuis, est refusé (le .stamp seul ne contrôle que les entrées).
if [ -e "$OUT/work/gen" ] || [ -e "$OUT/work/model" ] || [ -e "$OUT/work/lib" ]; then
  test -f "$OUT/work/.contenu" || { echo "ERREUR : cache sans .contenu (empreinte du contenu) : refusé" | tee -a "$OUT/replay.log"; exit 1; }
  mes="$( cd "$OUT/work" && find gen lib model -type f ! -name '*.aux' ! -name '.lia.cache' 2>/dev/null | LC_ALL=C sort | xargs -r sha256sum | sha256sum | cut -d' ' -f1 )"
  test "$mes" = "$(cat "$OUT/work/.contenu")" || { echo "ERREUR : le cache n'a pas l'empreinte annoncée par .contenu ($mes)" | tee -a "$OUT/replay.log"; exit 1; }
  echo "cache : $CACHE, empreinte gen+lib+model = $mes" | tee -a "$OUT/replay.log"
else
  echo "cache : VIDE (la chaîne Sail refait les étapes 1 à 3)" | tee -a "$OUT/replay.log"
fi
echo "BED : $BED" | tee -a "$OUT/replay.log"
# variables de mise au point neutralisées : un rejeu ne reprend rien d'un autre, ne saute aucune contre-épreuve
unset REUSE FORCE ARRET_MODELE
export MUTANT=1
start=$(date +%s)
cd "$OUT/clone"
export WORK="$OUT/work" BED="$BED" JOBS="$JOBS"
set +e
timeout "${TIMEOUT:-14400}" scripts/sail-proof.sh 2>&1 | tee -a "$OUT/replay.log"
code="${PIPESTATUS[0]}"
set -e
echo "EXIT=$code elapsed=$(( $(date +%s) - start ))" | tee -a "$OUT/replay.log"
exit "$code"
