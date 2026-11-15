#!/bin/bash
# T4, lecture du Verilog, partie « système » : Yosys et Icarus Verilog lisent le même sommet de carte (ecp5_top.v,
# system.v avec le CLINT et l'émetteur série, mkTop.v, mkBramInst.v, FIFO2.v) et leurs circuits sont comparés
# (scripts/t4-step.py, ABC cec) : prochaine valeur de chaque bascule, sorties.
#
# Préparation par scripts/t4-lecteur-prep.py --ram : le module `ram` (tableaux d'octets), le corps de RegFile et les
# opérateurs * / % sont remplacés par des bouchons, les valeurs initiales des registres retirées, deux affectations
# de tranche récrites (Icarus ne les synthétise pas). Ce qui n'est pas relu ici l'est par simulation
# (scripts/t4-lecteur-sim.sh : ram, RegFile, valeurs initiales, système entier).
#
# Usage : scripts/t4-lecteur-sys.sh [dossier de travail]
# Variables : GEN (défaut $CLONE/hw/rtl/generated-iaddr12, le Verilog de production ; FIFO2 vient de la bibliothèque de bsc, BSC_HOME), SYS (system.v de la démo,
#   défaut $W/in/system.v fabriqué par fix-system-ram.py depuis $CLONE/deps/bedrock2), CLONE, TMO.
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
W=${1:-$HOME/t4-lecteur-sys}
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}; BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"; tmo=${TMO:-3600}
rm -rf "$W"; mkdir -p "$W"; cd "$W"
if [ -z "${SYS:-}" ]; then
  mkdir -p in
  UART=1 UART_DIV=13 python3 -I "$root/scripts/fix-system-ram.py" "$CLONE/deps/bedrock2/processor/integration/system.v" in/system.v > /dev/null || exit 1
  SYS=$W/in/system.v
fi
python3 -I "$root/scripts/t4-lecteur-prep.py" --ram src "$SYS" "$root/hw/rtl/ecp5_top.v" "$GEN/mkTop.v" "$GEN/mkBramInst.v" "$lib/FIFO2.v" || exit 1
{ echo "t4-lecteur-sys le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V), $(iverilog -V 2>/dev/null | head -1)"
  sha256sum "$SYS" "$root/hw/rtl/ecp5_top.v" "$GEN/mkTop.v" "$GEN/mkBramInst.v" "$lib/FIFO2.v" src/*.v; } > PROVENANCE.txt
rc=0
echo "==> Icarus Verilog : synthèse vers BLIF"
iverilog -g2012 -S -tblif -DSYNTHESIS -DBSV_NO_INITIAL_BLOCKS -s top -o icarus.blif src/*.v > icarus.log 2>&1
nerr=$(grep -c "ERROR" icarus.blif); nbuft=$(grep -c "^# ERROR: Logic type 24 not handled" icarus.blif)
grep -v "^error: Code generation had" icarus.log | head -5
if [ "$nerr" != "$nbuft" ] || grep -q "sorry\|Unable" icarus.log; then echo "ÉCHEC : Icarus signale autre chose que des tampons BUFT"; exit 1; fi
sed -i -e 's/^# ERROR: Logic type 24 not handled$/1 1/' -e '/^\./s/ # .*$//' -e '/^#/d' icarus.blif
sed -i -e '/^\.names [^ ]*$/{n;/^0$/d}' icarus.blif
echo "    tampons BUFT rétablis : $nbuft ; bascules : $(grep -c '^.latch' icarus.blif) ; tables : $(grep -c '^.names' icarus.blif)"
echo "==> traduction en portes des deux lectures"
yosys -q -l icarus-g.log -p "read_blif -sop -wideports icarus.blif; techmap; dffunmap; simplemap; opt_clean; write_json icarus.json" > /dev/null 2>&1 || { echo "ÉCHEC : lecture du BLIF"; tail -3 icarus-g.log; exit 1; }
yosys -q -l yosys-g.log -p "read_verilog -sv -DSYNTHESIS -DBSV_NO_INITIAL_BLOCKS src/ecp5_top.v src/system.v src/mkTop.v src/mkBramInst.v src/FIFO2.v src/az_stubs.v src/az_ram.v
hierarchy -check -top top
proc
flatten
dffunmap; techmap; dffunmap; simplemap; opt_clean
write_json yosys.json" > /dev/null 2>&1 || { echo "ÉCHEC : lecture par Yosys"; tail -3 yosys-g.log; exit 1; }
echo "==> comparaison (départ : lecture de Yosys ; arrivée : lecture d'Icarus)"
python3 -u -I "$root/scripts/t4-step.py" yosys.json icarus.json cmp --timeout "$tmo" > cmp.log 2>&1 || rc=1
grep -E "^(gold|gate|bascules|entrées|note|ABC|ÉCART|ERREUR|   |sorties)" cmp.log | sort -u | cut -c1-260
if [ $rc -ne 0 ]; then tail -5 cmp.log; fi
if [ $rc -eq 0 ]; then
  mkdir -p mut; cp cmp/xsel.txt mut/ 2>/dev/null
  python3 -I "$root/scripts/t4-miter.py" yosys.json icarus.json mut --mutant ou > mut.log 2>&1
  yosys-abc -c "cec mut/miter.aig mut/zero.aig" > mut/abc.txt 2>&1
  if grep -q "NOT EQUIVALENT" mut/abc.txt; then echo "    contre-épreuve : refusée"; else echo "    contre-épreuve : ACCEPTÉE"; rc=1; fi
fi
echo "code : $rc (dossier $W)"
exit $rc
