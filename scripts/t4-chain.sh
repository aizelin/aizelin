#!/bin/bash
# T4 : la netlist ECP5 du flux FPGA est un raffinement du circuit que Yosys a lu, étape par étape.
#
# synth_ecp5 est rejoué pas à pas (mêmes passes, dans l'ordre de « help synth_ecp5 ») avec six instantanés :
#   p0  après proc, flatten, tribuf, deminout          (le circuit lu, sans aucune optimisation)
#   p1  après opt, fsm, wreduce, peepopt               (optimisations larges ; 35 bascules supprimées)
#   p2  après share                                    (4 multiplications, 2 divisions, 2 restes mis en commun)
#   p2m p2 où mul2dsp seul est rejoué                  (multiplication de 64 bits découpée en 10 blocs 18 x 18)
#   p3  après cmp2lut, opt_expr, mul2dsp               (comparé à p2m)
#   p4  après alumacc, opt, memory -nomap              (registres de lecture absorbés par les mémoires)
#   p5  après memory_libmap, brams_map, memory_map     (mémoires devenues blocs RAM DP16KD)
# puis la netlist finale s2 (synth_ecp5 d'un bloc, avant autoname), dont la suite redonne system.json.
# Chaque étape est démontrée par scripts/t4-step.py (scripts/t4-miter.py + ABC cec), avec une contre-épreuve.
#
# RESTE ADMIS (voir docs/tcb.md, T4) :
#   - la lecture du Verilog par Yosys (read_verilog, proc, flatten) : p0 est déjà une netlist de Yosys ; celle du
#     processeur est recoupée par un second lecteur (scripts/t4-lecteur.sh), pas celle de system.v ni de RegFile.v ;
#   - pour mul2dsp : le lemme de distributivité écrit dans scripts/t4-miter.py (--mul-lemma) et le modèle du bloc
#     MULT18X18D (produit non signé, combinatoire) ;
#   - techmap, simplemap, dffunmap, memory_collect, qui traduisent chaque instantané en portes pour le comparer ;
#   - autoname (renommage final) ; le modèle du bloc DP16KD et des cellules ECP5 (scripts/t4-miter.py).
#
# Usage : scripts/t4-chain.sh <dossier fpga de fpga-demo.sh (system.v, program?.hex, system.json)> [dossier de travail]
# Variables : GEN (défaut $CLONE/hw/rtl/generated-iaddr12), CLONE (défaut ~/risc-v), BSC_HOME, TMO (s par étape).
# Code de sortie 0 seulement si tout passe.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
F=$(cd "$1" && pwd); W=${2:-$HOME/t4-chain}
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"; tmo=${TMO:-1800}
rm -rf "$W"; mkdir -p "$W"; cd "$W"
cp "$F"/system.v "$F"/program?.hex .
src="system.v $root/hw/rtl/ecp5_top.v $GEN/mkTop.v $GEN/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v"
{ echo "t4-chain le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V)"
  sha256sum $src "$F/system.json" "$root/scripts/t4-miter.py" "$root/scripts/t4-step.py"; } > PROVENANCE.txt
rc=0
DSP='techmap -map +/mul2dsp.v -map +/ecp5/dsp_map.v -D DSP_A_MAXWIDTH=18 -D DSP_B_MAXWIDTH=18 -D DSP_A_MINWIDTH=2 -D DSP_B_MINWIDTH=2 -D DSP_NAME=$__MUL18X18
chtype -set $mul t:$__soft_mul'
echo "==> synthèse d'un bloc (netlist finale) et synthèse pas à pas (instantanés)"
yosys -q -l synth.log -p "
read_verilog -sv $src
synth_ecp5 -top top -run begin:check
design -save full
blackbox =A:whitebox
write_json s2.json
design -load full
synth_ecp5 -top top -run check:blif
write_json s3.json
" > /dev/null 2>&1 || { echo "ÉCHEC de la synthèse"; exit 1; }
yosys -q -l steps.log -p "
read_verilog -sv $src
read_verilog -lib -specify +/ecp5/cells_sim.v +/ecp5/cells_bb.v
hierarchy -check -top top
proc
flatten
tribuf -logic
deminout
write_rtlil p0.il
opt_expr
opt_clean
check
opt -nodffe -nosdff
fsm
opt
wreduce
peepopt
opt_clean
write_rtlil p1.il
share
write_rtlil p2.il
techmap -map +/cmp2lut.v -D LUT_WIDTH=4
opt_expr
opt_clean
$DSP
write_rtlil p3.il
alumacc
opt
memory -nomap
opt_clean
write_rtlil p4.il
memory_libmap -lib +/ecp5/lutrams.txt -lib +/ecp5/brams.txt
techmap -map +/ecp5/lutrams_map.v -map +/ecp5/brams_map.v
opt -fast -mux_undef -undriven -fine
memory_map
opt -undriven -fine
write_rtlil p5.il
" > /dev/null 2>&1 || { echo "ÉCHEC de la synthèse pas à pas"; exit 1; }
yosys -q -p "read_rtlil p2.il
$DSP
write_rtlil p2m.il" > /dev/null 2>&1 || { echo "ÉCHEC de mul2dsp rejoué"; exit 1; }
python3 -I - s3.json "$F/system.json" <<'PY' || rc=1
import json, sys
def strip(p):
    m = json.load(open(p))["modules"]["top"]
    return ({n: (c["type"], c["parameters"], c["connections"]) for n, c in m["cells"].items()},
            {n: v["bits"] for n, v in m["netnames"].items()}, {n: (p["direction"], p["bits"]) for n, p in m["ports"].items()})
same = strip(sys.argv[1]) == strip(sys.argv[2])
print("synthèse rejouée = netlist du flux (cellules, paramètres, connexions, noms, ports) :", "oui" if same else "NON")
sys.exit(0 if same else 1)
PY
echo "==> instantanés en portes (multiplications, divisions et restes gardés entiers ; p5g : tout en portes)"
K='t:$mul %d t:$div %d t:$mod %d'
for f in p0 p1 p2 p2m p3 p4 p5; do
  yosys -q -l $f-u.log -p "read_rtlil $f.il; memory_collect; dffunmap; techmap * $K; techmap * $K; techmap * $K; dffunmap; simplemap; opt_clean; blackbox =A:whitebox; write_json ${f}u.json" > /dev/null 2>&1 || { echo "ÉCHEC : $f"; rc=1; }
done
yosys -q -l p5-g.log -p "read_rtlil p5.il; dffunmap; techmap; dffunmap; simplemap; opt_clean; blackbox =A:whitebox; write_json p5g.json" > /dev/null 2>&1 || rc=1
step() {  # $1 nom, $2 gold, $3 gate, $4 contre-épreuve, $5 option de t4-miter.py
  echo "==> étape $1"
  python3 -u -I "$root/scripts/t4-step.py" "$2" "$3" "st-$1" --timeout "$tmo" ${5:-} > "st-$1.log" 2>&1
  local r=$?
  grep -E "^(bascules du seul|blocs RAM|opérateurs|découpage|entrées|note|ABC|ÉCART|ERREUR|   )" "st-$1.log" | sort -u | cut -c1-260
  if [ $r -ne 0 ]; then echo "    ÉCHEC de l'étape $1"; rc=1; return; fi
  # contre-épreuve : l'arrivée est faussée (une porte ET devient OU, deux sorties d'un bloc multiplieur sont
  # échangées, une table de LUT change) ; la comparaison doit échouer
  mkdir -p "mut-$1"; cp "st-$1/xsel.txt" "mut-$1/" 2>/dev/null
  python3 -I "$root/scripts/t4-miter.py" "$2" "$3" "mut-$1" --mutant "$4" ${5:-} > "mut-$1.log" 2>&1
  yosys-abc -c "cec mut-$1/miter.aig mut-$1/zero.aig" > "mut-$1/abc.txt" 2>&1
  if grep -q "NOT EQUIVALENT" "mut-$1/abc.txt"; then
    echo "    contre-épreuve : refusée"
  else echo "    contre-épreuve : ACCEPTÉE ($(grep '^mutant' mut-$1.log | head -1 | cut -c1-80))"; rc=1; fi
}
step p0-p1 p0u.json p1u.json porte
step p1-p2 p1u.json p2u.json porte
step p2-p2m p2u.json p2mu.json mult --mul-lemma
# sans le lemme, la même comparaison doit échouer (le lemme n'est pas décoratif)
mkdir -p nolem; python3 -I "$root/scripts/t4-miter.py" p2u.json p2mu.json nolem > nolem.log 2>&1
yosys-abc -c "cec nolem/miter.aig nolem/zero.aig" > nolem/abc.txt 2>&1
if grep -q "NOT EQUIVALENT" nolem/abc.txt; then echo "    sans le lemme du multiplieur : refusée, comme attendu"
else echo "    sans le lemme du multiplieur : ACCEPTÉE"; rc=1; fi
step p2m-p3 p2mu.json p3u.json porte
step p3-p4 p3u.json p4u.json porte
step p4-p5 p4u.json p5u.json porte
step p5-final p5g.json s2.json lut
echo "code : $rc (dossier $W)"
exit $rc
