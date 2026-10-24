#!/usr/bin/env bash
# C3 : contrôle BORNÉ d'équivalence RTL <-> netlist ECP5 de mkTop depuis le reset, avec ABC (bmc3) sur un
# AIG du miter. Beaucoup plus économe en mémoire que scripts/bmc-equiv.sh (sat de Yosys) : profondeur 60
# en 134 s et 0,5 Go, profondeur 140 en 28 min, contre 9 Go dès la profondeur 4.
# Usage : scripts/abc-bmc-equiv.sh [profondeur]   (défaut 60)
# Variables : GEN (Verilog régénéré), WORK (défaut ~/formal-tools/work/abc-bmc-equiv, disque WSL natif),
#             TIMEOUT (secondes pour bmc3, défaut 2400). La construction de l'AIG prend ~35 min et ~6 Go
#             (aplatissement + techmap du miter), le BMC lui-même peu.
# Périmètre : celui de scripts/bmc-equiv.sh (mkBramInst coupé, FIFO comprises ; reset maintenu aux 2
# premiers cycles par eqy/reset-wrapper.v, puis toutes les entrées libres ; registres à 0).
# Réserve : `setundef -zero` remplace par 0 les bits indéfinis restants des DEUX côtés ; le modèle de
# multiplieur est celui de eqy/mult18x18d-model.v (écrit ici).
# Résultat : « SUCCESS » = aucune séquence d'entrées de cette longueur ne distingue les deux. Pas une
# preuve non bornée.
set -euo pipefail

K="${1:-60}"
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
lib="$BSC_HOME/lib/Verilog"
gen="${GEN:-$root/hw/rtl/generated}"
ysh="$(dirname "$(command -v yosys)")/../share/yosys"
w="${WORK:-$HOME/formal-tools/work/abc-bmc-equiv}"; rm -rf "$w"; mkdir -p "$w"; cd "$w"
command -v yosys-abc > /dev/null || { echo "yosys-abc absent" >&2; exit 1; }
[ -f "$gen/mkTop.v" ] || { echo "Verilog absent : lancer scripts/regen-verilog.sh ou fixer GEN" >&2; exit 1; }

sub="$gen/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v"
prep="proc; setattr -mod -unset lib_whitebox -unset abc9_box -unset whitebox *; flatten; \
expose -evert t:FIFO2 t:SizedFIFO t:mkBramInst t:RegFile; opt_clean; async2sync"

yosys -q -p "read_verilog -sv $gen/mkTop.v; read_verilog -sv -lib $sub; hierarchy -check -top mkTop; \
synth_ecp5 -top mkTop -noflatten; write_verilog -noattr gate.v" > /dev/null 2>&1

yosys -l miter.log -p "
read_verilog -sv $gen/mkTop.v; read_verilog -sv -lib $sub;
hierarchy -check -top mkTop; $prep; rename mkTop gold; design -stash g;
read_verilog -sv gate.v; read_verilog -sv $ysh/ecp5/cells_sim.v; read_verilog -sv $root/eqy/mult18x18d-model.v; read_verilog -sv -lib $sub;
hierarchy -check -top mkTop; $prep; rename mkTop gate; design -stash t;
design -copy-from g -as gold gold; design -copy-from t -as gate gate;
miter -equiv -flatten -ignore_gold_x gold gate miter;
hierarchy -top miter; opt_clean; write_rtlil miter.il" > /dev/null 2>&1

yosys -l aig.log -p "read_rtlil miter.il; read_verilog -sv $root/eqy/reset-wrapper.v; proc; hierarchy -top top; flatten; \
opt_clean; setundef -init -zero; dffunmap; opt_clean; techmap; opt -fast; aigmap; opt_clean; \
dffunmap; aigmap; setundef -zero; opt_clean; stat; write_aiger -zinit design.aig" > /dev/null 2>&1
[ -s design.aig ] || { echo "AIG non produit : voir $w/aig.log" >&2; exit 1; }

{
  echo "abc-bmc le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V), profondeur $K"
  sha256sum "$gen/mkTop.v" "$gen/mkBramInst.v" gate.v design.aig "$root/eqy/reset-wrapper.v" "$root/eqy/mult18x18d-model.v"
} > PROVENANCE.txt

yosys-abc -c "read_aiger design.aig; print_stats; bmc3 -F $K -T ${TIMEOUT:-2400} -v" > bmc3.out 2>&1 || true
if grep -q "No output asserted in $K frames" bmc3.out; then
  echo "SUCCESS : RTL et netlist indiscernables sur $K cycles après reset (toutes entrées)"; exit 0
else
  echo "ÉCHEC ou délai dépassé : voir $w/bmc3.out" >&2; grep -E "asserted|Time" bmc3.out | tail -2 >&2; exit 1
fi
