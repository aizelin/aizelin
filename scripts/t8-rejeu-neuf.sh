#!/bin/bash
ulimit -c 0
# T8 (lot L6) : rejeu complet de la validation de traduction dans un CLONE NEUF, en une commande.
# Clone le dépôt à la révision demandée, construit (ou réutilise) CompCert patché, lance scripts/t8-validate.sh
# (dont la couverture du dumper et, par défaut, la validation des programmes de test), garde le journal et relève
# les axiomes de chaque théorème (Print Assumptions) dans un fichier à part.  Ne modifie ni le dépôt appelant ni main.
#
# Usage : B=<racine bedrock2 construite> KB=<dossier des .vo du noyau> scripts/t8-rejeu-neuf.sh [REF]
#   REF         révision à rejouer (défaut : origin/t8-compcert-riscv-coq)
#   B           (obligatoire) racine de bedrock2 : deps/coqutil, deps/riscv-coq, processor, deps/kami, compiler, LiveVerif construits,
#               dans le MÊME univers de .vo que KB
#   KB          (obligatoire) dossier des .vo du noyau (scripts/kernel-build.sh) ; sans lui T8Kernel n'est pas compilé et le rejeu est refusé
#   CCDIR       CompCert déjà construit ET patché (patches/compcert/0001-*.patch) ; sinon il est construit dans $WORK/compcert
#               par scripts/setup-compcert.sh (révision épinglée de env/versions.env ; ~20 min)
#   WORK        dossier de travail (défaut : ~/t8-rejeu-AAAAMMJJ-HHMM), créé neuf
#   REPO        dépôt à cloner (défaut : l'origine du dépôt qui contient ce script)
#   VALIDATE_TESTS=0   saute la validation des programmes de test (~10 min)
#   JOBS        parallélisme de la construction de CompCert (défaut 4)
# Sorties dans $WORK : src/ (clone), out/ (fichiers Rocq et journaux), rejeu.log (journal complet), axiomes.txt (Print Assumptions
# de chaque théorème nommé et axiomes distincts), resume.md (révision, versions, nombre de théorèmes, durée, verdict).
# Code de sortie : 0 si tout passe ; 1 sinon (le journal dit où).
set -e
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REF=${1:-origin/t8-compcert-riscv-coq}
: "${B:?B (racine bedrock2) est obligatoire}"; : "${KB:?KB (dossier des .vo du noyau) est obligatoire}"
[ -f "$KB/KChain9.vo" ] || { echo "KB=$KB sans KChain9.vo : le noyau n'est pas construit (scripts/kernel-build.sh)" >&2; exit 1; }
[ -f "$B/processor/src/processor/PrivPlatform.vo" ] || { echo "B=$B sans processor/PrivPlatform.vo" >&2; exit 1; }
WORK=${WORK:-$HOME/t8-rejeu-$(date +%Y%m%d-%H%M)}
REPO=${REPO:-$(git -C "$here" remote get-url origin)}
[ ! -e "$WORK" ] || { echo "$WORK existe déjà : choisir un dossier neuf" >&2; exit 1; }
mkdir -p "$WORK"; LOG="$WORK/rejeu.log"
exec > >(tee -a "$LOG") 2>&1
t0=$(date +%s)
grep -E '^(MemTotal|MemAvailable):' /proc/meminfo
avail=$(awk '/^MemAvailable:/ {printf "%d", $2 / 1024}' /proc/meminfo)
[ "${avail:-0}" -ge 5000 ] || echo "ATTENTION : moins de 5 Go disponibles (${avail} Mo) ; les autres sessions partagent la mémoire de WSL"

echo "== 1. clone neuf de $REPO à $REF"
git clone -q "$REPO" "$WORK/src"
git -C "$WORK/src" checkout -q "$REF" 2>/dev/null || git -C "$WORK/src" checkout -q "origin/$REF"
REV=$(git -C "$WORK/src" rev-parse HEAD)
[ -z "$(git -C "$WORK/src" status --porcelain)" ] || { echo "clone sale" >&2; exit 1; }
echo "révision rejouée : $REV ($(git -C "$WORK/src" log -1 --format=%s))"

source "$WORK/src/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")" 2>/dev/null

echo "== 2. CompCert patché"
if [ -z "$CCDIR" ]; then
  CCDIR="$WORK/compcert"; export CCDIR
  JOBS=${JOBS:-4} "$WORK/src/scripts/setup-compcert.sh"
else
  echo "CCDIR réutilisé : $CCDIR"
  (cd "$WORK/src" && git apply --check --reverse patches/compcert/0001-riscv-asmtojson.patch 2>/dev/null) || true
  # le dumper doit être celui du dépôt rejoué : le fichier de CompCert doit être identique au résultat du patch
  tmp=$(mktemp -d); mkdir -p "$tmp/riscV"; git -C "$CCDIR" show HEAD:riscV/AsmToJSON.ml > "$tmp/riscV/AsmToJSON.ml"
  (cd "$tmp" && git init -q . && git add riscV && git -c user.email=x@x -c user.name=x commit -qm o && git apply "$WORK/src/patches/compcert/0001-riscv-asmtojson.patch")
  cmp -s "$tmp/riscV/AsmToJSON.ml" "$CCDIR/riscV/AsmToJSON.ml" || { echo "CCDIR/riscV/AsmToJSON.ml n'est pas celui du patch de $REV" >&2; exit 1; }
  rm -rf "$tmp"
fi
"$CCDIR/ccomp" --version
rocq --version | head -1

echo "== 3. t8-validate.sh (clone neuf, KB=$KB)"
set +e
( cd "$WORK/src" && CCDIR="$CCDIR" OUT="$WORK/out" KB="$KB" VALIDATE_TESTS=${VALIDATE_TESTS:-1} DUMP_COVERAGE=1 bash scripts/t8-validate.sh "$B" )
rc=$?
set -e
echo "t8-validate.sh : rc=$rc"

echo "== 4. axiomes"
AX="$WORK/axiomes.txt"
{
  echo "# Print Assumptions de chaque énoncé nommé par t8-validate.sh ($REV)"
  [ -f "$WORK/out/rocq/T8Assump.log" ] && cat "$WORK/out/rocq/T8Assump.log"
  [ -f "$WORK/out/rocq/T8Assump2.log" ] && cat "$WORK/out/rocq/T8Assump2.log"
} > "$AX"
echo "axiomes distincts :"
grep -E '^[A-Za-z_.]+ *:' "$AX" | grep -v '^Axioms' | sed -E 's/ *:.*//' | sort | uniq -c | sort -rn | sed 's/^/  /'
nthm=$(grep -o 'T8 : [0-9]* théorèmes' "$LOG" | head -1 | sed -E 's/T8 : ([0-9]+) .*//')

dt=$(( $(date +%s) - t0 ))
{
  echo "# Rejeu T8 en clone neuf"
  echo
  echo "- révision : \`$REV\` ($REF)"
  echo "- date : $(date -Iseconds)"
  echo "- CompCert : $("$CCDIR/ccomp" --version | head -1) ; Rocq : $(rocq --version | head -1)"
  echo "- théorèmes comptés par t8-validate.sh : ${nthm:-inconnu}"
  echo "- programmes de test : ${VALIDATE_TESTS:-1}"
  echo "- durée : $((dt/60)) min"
  echo "- code de sortie de t8-validate.sh : $rc"
  echo "- journal : \`rejeu.log\` ; axiomes : \`axiomes.txt\`"
} > "$WORK/resume.md"
cat "$WORK/resume.md"
[ "$rc" = 0 ] && echo "REJEU OK" || { echo "REJEU ÉCHEC (voir $LOG)"; exit 1; }
