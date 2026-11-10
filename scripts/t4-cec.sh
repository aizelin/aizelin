#!/bin/bash
# T4 (partiel) : la traduction en portes ECP5 faite par Yosys conserve les fonctions du circuit.
#
# La synthèse du flux FPGA (scripts/fpga-demo.sh : synth_ecp5 -top top) est rejouée avec deux instantanés :
#   s1 : juste avant l'étape map_gates (cellules larges de Yosys, blocs RAM DP16KD et multiplieurs déjà choisis) ;
#   s2 : netlist finale, juste avant le renommage (autoname).
# Contrôles :
#   1. la synthèse rejouée jusqu'au bout redonne exactement la netlist du flux (cellules, paramètres, connexions) ;
#   2. s1, traduit en portes simples (techmap, simplemap), et s2 sont comparés par scripts/t4-cec.py et ABC (cec) :
#      prochaine valeur de chaque bascule, chaque broche d'entrée des blocs RAM et multiplieurs, chaque sortie ;
#   3. contre-épreuves : une table de LUT faussée, une validation de bascule inversée doivent être refusées.
# Couvert : map_gates, map_ffs, map_luts, map_cells (techmap arithmétique, opt, dfflegalize, abc, cells_map).
# NON couvert : l'étape « coarse » et map_ram (proc, opt, fsm, wreduce, share, inférence des mémoires, mul2dsp),
# la lecture du Verilog par Yosys, techmap/simplemap (appliqués au circuit de référence), autoname.
#
# Usage : scripts/t4-cec.sh <dossier fpga de fpga-demo.sh (system.v, program?.hex, system.json)> [dossier de travail]
# Variables : GEN (Verilog engendré, défaut $CLONE/hw/rtl/generated-iaddr12), CLONE (défaut ~/risc-v), BSC_HOME.
# Code de sortie 0 seulement si les trois contrôles passent.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
F=$(cd "$1" && pwd); W=${2:-$HOME/t4-cec}
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
mkdir -p "$W"; cd "$W"; rm -rf cec mut-lut mut-ff; mkdir cec mut-lut mut-ff
cp "$F"/system.v "$F"/program?.hex .
src="system.v $root/hw/rtl/ecp5_top.v $GEN/mkTop.v $GEN/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v"
{ echo "t4-cec le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V), $(yosys-abc -c 'version' 2>/dev/null | grep -o 'UC Berkeley, ABC [^ ]*' | head -1)"
  sha256sum $src "$F/system.json" "$root/scripts/t4-cec.py"; } > PROVENANCE.txt
echo "==> synthèse rejouée avec instantanés"
yosys -q -l synth.log -p "
read_verilog -sv $src
synth_ecp5 -top top -run begin:map_gates
write_rtlil s1.il
synth_ecp5 -top top -run map_gates:check
design -save full
blackbox =A:whitebox
write_json s2.json
design -load full
synth_ecp5 -top top -run check:blif
write_json s3.json
" > /dev/null 2>&1
rc=0
python3 -I - "$W/s3.json" "$F/system.json" <<'PY' || rc=1
import json, sys
def strip(p):
    m = json.load(open(p))["modules"]["top"]
    return ({n: (c["type"], c["parameters"], c["connections"]) for n, c in m["cells"].items()},
            {n: v["bits"] for n, v in m["netnames"].items()}, {n: (p["direction"], p["bits"]) for n, p in m["ports"].items()})
same = strip(sys.argv[1]) == strip(sys.argv[2])
print("1. synthèse rejouée = netlist du flux (cellules, paramètres, connexions, noms, ports) :", "oui" if same else "NON")
sys.exit(0 if same else 1)
PY
echo "==> circuit de référence en portes simples"
yosys -q -l gates.log -p "
read_rtlil s1.il
dffunmap
techmap
dffunmap
simplemap
opt_clean
blackbox =A:whitebox
write_json s1g.json
" > /dev/null 2>&1
echo "==> comparaison"
python3 -I "$root/scripts/t4-cec.py" s1g.json s2.json cec | tee cec/prep.txt || rc=1
yosys-abc -c "cec cec/gold.aig cec/gate.aig" 2>&1 | grep -E "Networks|failed" | cut -c1-200 | tee cec/abc.txt
grep -q "^Networks are equivalent" cec/abc.txt && echo "2. circuits équivalents (ABC cec)" || { echo "2. ÉCART"; rc=1; }
echo "==> contre-épreuves"
for m in lut ff; do
  python3 -I "$root/scripts/t4-cec.py" s1g.json s2.json mut-$m --mutant $m | grep "^mutant" | cut -c1-120
  yosys-abc -c "cec cec/gold.aig mut-$m/gate.aig" 2>&1 | grep -E "Networks" | tee mut-$m/abc.txt
  grep -q "NOT EQUIVALENT" mut-$m/abc.txt && echo "3. contre-épreuve $m : refusée" || { echo "3. contre-épreuve $m : ACCEPTÉE"; rc=1; }
done
echo "code : $rc (dossier $W)"
exit $rc
