#!/usr/bin/env bash
# C3 : équivalence RTL <-> netlist ECP5 de mkTop avec eqy (partition + induction, SBY/Yices).
# Usage : scripts/eqy-rtl-netlist.sh
#   MODE=fine (défaut) : 261 partitions, points de coupe internes supposés équivalents (rapide,
#                        ~35 min, mais des coupes insuffisantes peuvent donner des contre-exemples
#                        parasites) ; MODE=mono : une seule partition, aucune coupe interne.
#   TIMEOUT : secondes par preuve (défaut 900 en fine, 2400 en mono).
# Variables : GEN (répertoire du Verilog régénéré, défaut hw/rtl/generated),
#             FORMAL_TOOLS (défaut ~/formal-tools, voir scripts/eqy-env.sh),
#             WORK (répertoire de travail, défaut ~/formal-tools/work/eqy-rtl-netlist : doit être
#             sur le disque WSL natif, pas sous /mnt/c).
# Périmètre : mkTop aplati avec ses FIFO ; la mémoire programme (RegFile) est COUPÉE : ses sorties
# deviennent des entrées communes, ses entrées (adresses, données, écritures) sont comparées.
# Les multiplieurs MULT18X18D sont simulés par eqy/mult18x18d-model.v (modèle écrit ici).
# Code de sortie 0 seulement si eqy déclare tous les points équivalents.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=eqy-env.sh
source "$root/scripts/eqy-env.sh"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
lib="$BSC_HOME/lib/Verilog"
gen="${GEN:-$root/hw/rtl/generated}"
w="${WORK:-$FORMAL_TOOLS/work/eqy-rtl-netlist}"

for t in yosys eqy sby yices-smt2; do
  command -v "$t" > /dev/null || { echo "outil absent : $t (voir docs/j2-synthese-ecp5.md §2 ter)" >&2; exit 1; }
done
[ -f "$gen/mkTop.v" ] || { echo "Verilog absent : lancer scripts/regen-verilog.sh ou fixer GEN" >&2; exit 1; }

rm -rf "$w"; mkdir -p "$w"; cd "$w"
cp "$gen/mkTop.v" "$gen/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" .
cp "$root/eqy/mult18x18d-model.v" .
mode="${MODE:-fine}"
apply=""
case "$mode" in
  fine) to="${TIMEOUT:-900}" ;;
  mono) to="${TIMEOUT:-2400}" ;;
  # mulprobe : seules les partitions des produits du multiplieur, avec les définitions des opérandes
  # (amend) pour que les relations d'extension de signe soient visibles de la preuve
  mulprobe) to="${TIMEOUT:-3000}"
            # (eqy compare le nom de partition en entier : un « apply » par partition)
            apply='apply mkTop._0_CONCAT_SEXT_proc_m6_pff_rv_port0__read__74_B_ETC___d578.32
apply mkTop._0_CONCAT_SEXT_proc_m6_pff_rv_port0__read__74_B_ETC___d581.32
apply mkTop._0_CONCAT_proc_m6_pff_rv_port0__read__74_BITS_1_ETC___d572.0
apply mkTop._0_CONCAT_proc_m6_pff_rv_port0__read__74_BITS_1_ETC___d584.32

[strategy skip]
use dummy' ;;
  *) echo "MODE inconnu : $mode" >&2; exit 1 ;;
esac
{
  cat "$root/eqy/rtl-netlist.eqy"
  printf '
[strategy sby]
use sby
engine smtbmc yices
depth 5
timeout %s
%s
' "$to" "$apply"
  cat "$root/eqy/part-$mode.inc"
} > rtl-netlist.eqy

# Netlist hiérarchique, comme scripts/synth-ecp5.sh (même commande de synthèse).
yosys -q -l synth.log -p "read_verilog -sv mkTop.v mkBramInst.v FIFO2.v SizedFIFO.v RegFile.v; \
hierarchy -check -top mkTop; synth_ecp5 -top mkTop -noflatten; write_verilog -noattr gate.v" > /dev/null

{
  echo "eqy le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V)"
  echo "eqy : $(git -C "$FORMAL_TOOLS/src/eqy" rev-parse HEAD)  sby : $(git -C "$FORMAL_TOOLS/src/sby" rev-parse HEAD)"
  echo "yices : $(yices-smt2 --version | head -1), $(git -C "$FORMAL_TOOLS/src/yices2" rev-parse HEAD)"
  sha256sum mkTop.v mkBramInst.v gate.v mult18x18d-model.v rtl-netlist.eqy
} > PROVENANCE.txt

set +e
eqy -f rtl-netlist.eqy 2>&1 | grep -v "Warning: " | tee eqy.out
rc=${PIPESTATUS[0]}
set -e
echo "code eqy : $rc (sortie complète dans $w)"
exit "$rc"
