#!/usr/bin/env bash
# J2 : équivalence formelle RTL <-> netlist ECP5 d'un module, avec le flux natif de Yosys
# (equiv_make / equiv_simple / equiv_induct), sans eqy.
# Usage : scripts/equiv-module.sh <wrapper.v> <top> [fichiers_rtl...]
#   Le wrapper instancie le module avec des paramètres figés ; les valeurs initiales de
#   Bluespec (blocs initial) sont conservées des deux côtés, comme sur le FPGA.
# Sortie : tmp/equiv-<top>/ ; code 0 seulement si TOUS les points sont démontrés.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
lib="$BSC_HOME/lib/Verilog"
ysh="$(dirname "$(command -v yosys)")/../share/yosys"

wrapper="$(realpath "$1")"; top="$2"; shift 2
rtl="$wrapper $*"
w="$root/tmp/equiv-$top"; rm -rf "$w"; mkdir -p "$w"; cd "$w"

yosys -q -p "read_verilog -sv $rtl; hierarchy -top $top; synth_ecp5 -top $top; write_verilog -noattr gate.v" > /dev/null 2>&1

yosys -l eq.log -p "
read_verilog -sv $rtl; hierarchy -top $top; proc; flatten; opt_clean; async2sync;
rename $top gold; design -stash gold;
read_verilog -sv gate.v; read_verilog -sv $ysh/ecp5/cells_sim.v;
hierarchy -top $top; proc; flatten; opt_clean; async2sync;
rename $top gate; design -stash gate;
design -copy-from gold -as gold gold; design -copy-from gate -as gate gate;
equiv_make gold gate equiv; hierarchy -top equiv;
equiv_simple -seq 5; equiv_induct -seq 5; equiv_status -assert" > eq.out 2>&1 \
  && { echo "ÉQUIVALENTS : $top"; grep -E "are proven" eq.out | tail -1; exit 0; } \
  || { echo "NON PROUVÉ : $top"; grep -E "are proven|Found a total" eq.out | tail -2; exit 1; }
