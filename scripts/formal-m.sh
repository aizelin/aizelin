#!/bin/bash
# Vérification formelle de l'extension M telle que compilée par bsc (écart T3 de docs/tcb.md : patch kami/0005, diviseurs
# de MulDiv.bsv ramenés à la largeur n, et imprimeur Kami → Bluespec pour la branche M) avec SymbiYosys + yices
# (~/formal-tools) : l'enveloppe verif/formal/MCheck.bsv — la branche M de l'expression d'exécution de Proc.bsv, avec les
# fonctions de MulDiv.bsv — est compilée par bsc comme mkTop.v, puis comparée pour toute entrée à une référence Verilog
# écrite d'après l'ISA (verif/formal/m_props.v). Contre-épreuve : remu remplacé par divu. À largeur réduite (8 et 12
# bits) : la définition de la division signée de la référence égale les opérateurs signés de Verilog (divdef.v), et
# MulDiv.bsv patché égale MulDiv.bsv d'origine (muldiv_miter.v, si le Kami épinglé est là). Détail : docs/t3-m-formel.md.
#
# Usage : scripts/formal-m.sh      (dans un clone construit : hw/rtl/generated/work/bsv/MulDiv.bsv de regen-verilog.sh)
#   OUT=<dossier de travail>  BSC=<bsc>  MULDIV=<MulDiv.bsv patché>  KAMI=<dépôt Kami épinglé>  TASKS="m_prove ..."
#   (BSC : ~/bsc-src/inst/bin/bsc, sinon le bsc du PATH ; sans MulDiv.bsv patché, il est reconstruit depuis le Kami épinglé
#    et patches/kami/0005 comme regen-verilog.sh le fait — c'est ainsi que la CI légère lance ce script —, et s'il est là,
#    il doit égaler cette reconstruction)
#   LONG=1 : ajoute m_patch12 (égalité patché/origine à 12 bits, neuf minutes)
#   Sortie : OUT/mkMCheck_formal.v, OUT/mkMCheck_mut.v, OUT/mkMulDivW_*.v, OUT/m_<tâche>/, résumé sur stdout.
set -e
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
w=${OUT:-$root/tmp/formal-m}
FORMAL_TOOLS=${FORMAL_TOOLS:-$HOME/formal-tools/inst}
export PATH=$FORMAL_TOOLS/bin:$PATH
BSC=${BSC:-$HOME/bsc-src/inst/bin/bsc}; [ -x "$BSC" ] || BSC=$(command -v bsc || echo "$BSC")
GEN=${GEN:-$root/hw/rtl/generated}
MULDIV=${MULDIV:-$GEN/work/bsv/MulDiv.bsv}
KAMI=${KAMI:-$root/deps/bedrock2/deps/kami}
for t in sby yosys yices-smt2 python3; do command -v $t >/dev/null || { echo "outil absent : $t" >&2; exit 2; }; done
[ -x "$BSC" ] || { echo "bsc introuvable : $BSC (env/setup-bsc.sh)" >&2; exit 2; }
mkdir -p "$w"; cd "$w"; rm -rf bsv_* m_* patch0005
# MulDiv.bsv d'origine (Kami épinglé) et sa version patchée (patch 0005, appliqué comme dans regen-verilog.sh)
have_orig=0
if git -C "$KAMI" show HEAD:Kami/Ext/BluespecFrontEnd/verilog/MulDiv.bsv > MulDiv_orig.bsv 2>/dev/null; then
  have_orig=1; mkdir -p patch0005/Kami/Ext/BluespecFrontEnd/verilog
  cp MulDiv_orig.bsv patch0005/Kami/Ext/BluespecFrontEnd/verilog/MulDiv.bsv
  ( cd patch0005 && patch -p1 < "$root/patches/kami/0005-muldiv-diviseurs-de-largeur-n.patch" > /dev/null )
  if [ -f "$MULDIV" ]; then
    cmp -s "$MULDIV" patch0005/Kami/Ext/BluespecFrontEnd/verilog/MulDiv.bsv || { echo "$MULDIV diffère du Kami épinglé + patch 0005" >&2; exit 3; }
  else
    MULDIV=$w/MulDiv_patched.bsv; cp patch0005/Kami/Ext/BluespecFrontEnd/verilog/MulDiv.bsv "$MULDIV"
    echo "== MulDiv.bsv patché reconstruit depuis le Kami épinglé ($(git -C "$KAMI" rev-parse --short HEAD)) et le patch 0005"
  fi
else rm -f MulDiv_orig.bsv; fi
[ -f "$MULDIV" ] || { echo "MulDiv.bsv patché introuvable : $MULDIV (lancer scripts/regen-verilog.sh, ou donner KAMI)" >&2; exit 2; }
compile() { # $1 dossier  $2 MulDiv.bsv  $3 fichier .bsv  $4 module  $5 sortie Verilog  [$6 options bsc]
  mkdir -p "$1"; cp "$2" "$1/MulDiv.bsv"; cp "$3" "$1/$(basename "$3")"
  # shellcheck disable=SC2086
  ( cd "$1" && "$BSC" -verilog -g "$4" -u ${6-} "$(basename "$3")" > bsc.log 2>&1 ) || { cat "$1/bsc.log" >&2; exit 3; }
  cp "$1/$4.v" "$5"
}
echo "== bsc : $("$BSC" -v 2>&1 | head -1) ; MulDiv.bsv patché : $(sha256sum "$MULDIV" | cut -c1-16)… $(date +%T)"
compile bsv_m "$MULDIV" "$root/verif/formal/MCheck.bsv" mkMCheck mkMCheck_raw.v
python3 "$root/scripts/formal-system.py" --m mkMCheck_raw.v mkMCheck_formal.v
sed 's/remainder_unsigned(x_4, x_5)/divide_unsigned(x_4, x_5)/' "$root/verif/formal/MCheck.bsv" > MCheck_mut.bsv
cmp -s MCheck_mut.bsv "$root/verif/formal/MCheck.bsv" && { echo "mutation de remu non appliquée" >&2; exit 3; }
compile bsv_mut "$MULDIV" MCheck_mut.bsv mkMCheck mkMCheck_mut_raw.v
python3 "$root/scripts/formal-system.py" --m mkMCheck_mut_raw.v mkMCheck_mut.v
tasks="m_prove m_mut m_divdef8 m_divdef12"
if [ $have_orig = 1 ]; then
  echo "== MulDiv.bsv d'origine (Kami $(git -C "$KAMI" rev-parse --short HEAD)) : enveloppes de largeur 8 et 12"
  for n in 8 12; do
    compile "bsv_w$n" "$MULDIV" "$root/verif/formal/MulDivW.bsv" mkMulDivW "mkMulDivW_$n.v" "-D N=$n"
    compile "bsv_o$n" MulDiv_orig.bsv "$root/verif/formal/MulDivW.bsv" mkMulDivW "mkMulDivW_orig_$n.v" "-D N=$n"
    sed -i 's/\bmkMulDivW\b/mkMulDivW_orig/g' "mkMulDivW_orig_$n.v"
  done
  tasks="$tasks m_patch8"; [ "${LONG-0}" = 1 ] && tasks="$tasks m_patch12"   # m_patch12 : neuf minutes
else
  for n in 8 12; do : > "mkMulDivW_$n.v"; : > "mkMulDivW_orig_$n.v"; done
  echo "== MulDiv.bsv d'origine indisponible ($KAMI) : tâches m_patch* non lancées"
fi
[ -n "${TASKS-}" ] && tasks=$TASKS
cp "$root/verif/formal/m.sby" "$root/verif/formal/divdef.v" "$root/verif/formal/muldiv_miter.v" .
echo "== sby $(date +%T) (yosys $(yosys -V | cut -d' ' -f2), $(yices-smt2 --version | head -1)) : $tasks"
rc=0
# shellcheck disable=SC2086
sby -f m.sby $tasks > sby.out 2>&1 || rc=$?   # le code de sby est le verdict (jamais celui de grep/sed)
{ grep -E "^SBY.*(DONE|FAIL|PASS|ERROR|Assert|summary|BMC|Checking)|^(ERROR|Error)" sby.out || true; } | sed 's/^SBY *[0-9:]* //'
echo "== résumé"
for d in m_*; do test -d "$d" && printf "%-12s %s\n" "$d" "$(grep -h "DONE\|^summary: \(Elapsed\|engine\)" "$d/logfile.txt" 2>/dev/null | tail -1 | sed 's/^SBY *[0-9:]* //')"; done
exit $rc
