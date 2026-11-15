#!/bin/bash
# T4, lecture du Verilog : deux lecteurs indépendants donnent le même circuit pour le processeur.
#
# Yosys (read_verilog, proc, flatten : le point de départ de scripts/t4-chain.sh) et Icarus Verilog (iverilog -S,
# synthèse vers BLIF : autre analyseur, autre élaboration, autre synthèse des processus) lisent les mêmes fichiers,
# préparés par scripts/t4-lecteur-prep.py. Les deux circuits sont comparés par scripts/t4-step.py (ABC cec) :
# prochaine valeur de chaque bascule, sorties.
#
# Périmètre : mkTop.v, mkBramInst.v, FIFO2.v, SizedFIFO.v (le processeur engendré et ses files).
# NON couvert : system.v et ecp5_top.v (mémoires écrites en ligne, qu'Icarus ne synthétise pas), le corps de
# RegFile.v, le sens des huit opérateurs * / % de mkTop.v (remplacés par des instances ; recoupé par simulation : scripts/t4-ops.sh), les régions de simulation
# retirées. Yosys sert encore à relire le BLIF d'Icarus (format de tables de vérité) et à le traduire en portes.
# Icarus 12 n'écrit pas ses tampons « BUFT » dans le BLIF (ligne « ERROR: Logic type 24 ») : ils sont rétablis
# ici comme tampons (ivl_target.h : IVL_LO_BUFT = 24, « transparent bufz »), et toute autre erreur arrête le script.
#
# Usage : scripts/t4-lecteur.sh [dossier de travail]
# Variables : GEN (défaut $CLONE/hw/rtl/generated-iaddr12), CLONE (défaut ~/risc-v), BSC_HOME, TMO.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
W=${1:-$HOME/t4-lecteur}
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"; tmo=${TMO:-3600}
rm -rf "$W"; mkdir -p "$W"; cd "$W"
python3 -I "$root/scripts/t4-lecteur-prep.py" src "$GEN/mkTop.v" "$GEN/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" || exit 1
{ echo "t4-lecteur le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V), $(iverilog -V 2>/dev/null | head -1)"
  sha256sum "$GEN/mkTop.v" "$GEN/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" src/*.v; } > PROVENANCE.txt
rc=0
echo "==> Icarus Verilog : synthèse vers BLIF"
iverilog -g2005 -S -tblif -DBSV_NO_INITIAL_BLOCKS -s mkTop -o icarus.blif src/*.v > icarus.log 2>&1
nerr=$(grep -c "ERROR" icarus.blif); nbuft=$(grep -c "^# ERROR: Logic type 24 not handled" icarus.blif)
grep -v "^error: Code generation had" icarus.log | head -5
if [ "$nerr" != "$nbuft" ] || grep -q "sorry\|Unable" icarus.log; then echo "ÉCHEC : Icarus signale autre chose que des tampons BUFT"; exit 1; fi
sed -i -e 's/^# ERROR: Logic type 24 not handled$/1 1/' -e '/^\./s/ # .*$//' -e '/^#/d' icarus.blif
sed -i -e '/^\.names [^ ]*$/{n;/^0$/d}' icarus.blif
# (commentaires de fin de ligne retirés : Yosys les compterait comme des entrées ; constante 0 écrite « 0 » par
# Icarus : en BLIF c'est une table vide)
echo "    tampons BUFT rétablis : $nbuft ; bascules : $(grep -c '^.latch' icarus.blif) ; tables : $(grep -c '^.names' icarus.blif)"
echo "==> traduction en portes des deux lectures"
yosys -q -l icarus-g.log -p "read_blif -sop -wideports icarus.blif; rename mkTop top; techmap; dffunmap; simplemap; opt_clean; write_json icarus.json" > /dev/null 2>&1 || { echo "ÉCHEC : lecture du BLIF"; tail -3 icarus-g.log; exit 1; }
yosys -q -l yosys-g.log -p "read_verilog -sv -DBSV_NO_INITIAL_BLOCKS src/mkTop.v src/mkBramInst.v src/FIFO2.v src/SizedFIFO.v src/az_stubs.v
hierarchy -check -top mkTop
proc
flatten
rename mkTop top
dffunmap; techmap; dffunmap; simplemap; opt_clean
write_json yosys.json" > /dev/null 2>&1 || { echo "ÉCHEC : lecture par Yosys"; tail -3 yosys-g.log; exit 1; }
echo "==> comparaison (départ : lecture de Yosys ; arrivée : lecture d'Icarus)"
python3 -u -I "$root/scripts/t4-step.py" yosys.json icarus.json cmp --timeout "$tmo" > cmp.log 2>&1 || rc=1
grep -E "^(gold|gate|bascules|entrées|note|ABC|ÉCART|ERREUR|   )" cmp.log | sort -u | cut -c1-260
if [ $rc -eq 0 ]; then
  mkdir -p mut; cp cmp/xsel.txt mut/ 2>/dev/null
  python3 -I "$root/scripts/t4-miter.py" yosys.json icarus.json mut --mutant ou > mut.log 2>&1
  yosys-abc -c "cec mut/miter.aig mut/zero.aig" > mut/abc.txt 2>&1
  if grep -q "NOT EQUIVALENT" mut/abc.txt; then echo "    contre-épreuve : refusée"; else echo "    contre-épreuve : ACCEPTÉE"; rc=1; fi
fi
echo "code : $rc (dossier $W)"
exit $rc
