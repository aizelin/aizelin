#!/usr/bin/env bash
# J2 : contrôle BORNÉ d'équivalence RTL <-> netlist ECP5 de mkTop (miter + SAT de Yosys).
# Usage : scripts/bmc-equiv.sh [profondeur]   (défaut 4 ; 12 demande ~18 min et ~10 Go de RAM)
# Variables : GEN (Verilog régénéré), WORK (répertoire de travail, mettre sur le disque WSL natif). Le modèle
# eqy/mult18x18d-model.v est lu pour le matériel avec extension M (les MULT18X18D de Yosys 0.33 sont vides).
# Périmètre : mkTop seul. FIFO2, SizedFIFO, mkBramInst et RegFile sont coupés (expose -evert) :
# leurs sorties deviennent des entrées communes au RTL et à la netlist. Le reset est maintenu aux
# 2 premiers cycles, puis toutes les entrées sont libres.
# Résultat : « SUCCESS » = aucune séquence d'entrées de cette longueur ne distingue les deux.
# Ce n'est PAS une preuve non bornée (voir docs/j2-synthese-ecp5.md).
set -euo pipefail

K="${1:-4}"
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
lib="$BSC_HOME/lib/Verilog"
gen="${GEN:-$root/hw/rtl/generated}"
ysh="$(dirname "$(command -v yosys)")/../share/yosys"
w="${WORK:-$root/tmp/bmc-equiv}"; rm -rf "$w"; mkdir -p "$w"; cd "$w"

[ -f "$gen/mkTop.v" ] || { echo "Verilog absent : lancer scripts/regen-verilog.sh" >&2; exit 1; }
sub="$gen/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v"
# Les modèles de cellules ECP5 marquent CCU2C « lib_whitebox » : sans retrait de cet attribut,
# flatten laisse les additionneurs opaques et leurs sorties deviennent libres.
prep="proc; setattr -mod -unset lib_whitebox -unset abc9_box -unset whitebox *; flatten; \
expose -evert t:FIFO2 t:SizedFIFO t:mkBramInst t:RegFile; opt_clean; async2sync"

yosys -q -p "read_verilog -sv $gen/mkTop.v; read_verilog -sv -lib $sub; hierarchy -check -top mkTop; \
synth_ecp5 -top mkTop -noflatten; write_verilog -noattr gate.v" > /dev/null 2>&1

yosys -l bmc.log -p "
read_verilog -sv $gen/mkTop.v; read_verilog -sv -lib $sub;
hierarchy -check -top mkTop; $prep; rename mkTop gold; design -stash g;
read_verilog -sv gate.v; read_verilog -sv $ysh/ecp5/cells_sim.v; read_verilog -sv $root/eqy/mult18x18d-model.v; read_verilog -sv -lib $sub;
hierarchy -check -top mkTop; $prep; rename mkTop gate; design -stash t;
design -copy-from g -as gold gold; design -copy-from t -as gate gate;
miter -equiv -flatten -make_assert -ignore_gold_x gold gate miter;
hierarchy -top miter; opt_clean;
sat -verify -prove-asserts -seq $K -set-init-zero -set-at 1 in_RST_N 0 -set-at 2 in_RST_N 0 miter" > bmc.out 2>&1 || true

if grep -q "no model found: SUCCESS" bmc.out; then
  echo "SUCCESS : RTL et netlist indiscernables sur $K cycles après reset (toutes entrées)"; exit 0
else
  echo "ÉCHEC ou délai dépassé : voir $w/bmc.out" >&2; grep -E "FAIL|model found|ERROR" bmc.out | head -3 >&2; exit 1
fi
