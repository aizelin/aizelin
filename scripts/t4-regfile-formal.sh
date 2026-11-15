#!/bin/bash
# T4, RegFile.v (bibliothèque de bsc) : preuve par induction (SymbiYosys + z3), pour toute mémoire de départ et toute
# suite d'entrées, que le banc de registres lit ce qu'il a écrit et ne change que par une écriture (verif/t4/regfile_props.v).
# Largeurs d'adresse 10 (copie figée) et 12 (Verilog de production, mkBramInst.v), mot de 32 bits, chacun des cinq ports
# pris comme sonde. Contre-épreuves : adresse d'écriture faussée, écriture sans WE, lecture du port 2 à l'adresse du port 1 ;
# chacune doit être réfutée.
# Ce que cela ne lève pas : le comportement de RegFile.v tel que Yosys le lit est recoupé à celui d'Icarus par simulation
# (scripts/t4-lecteur-sim.sh), pas ici ; la correspondance avec le banc de registres de Kami n'est pas l'objet de ce script.
#
# Usage : scripts/t4-regfile-formal.sh [dossier de travail]
# Variables : BSC_HOME (défaut ~/bsc-src/inst), AWS (défaut « 10 12 »), BL (Go via ~/bl.sh, défaut 2 ; vide : sans bl.sh)
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
W=${1:-$HOME/t4-regfile-formal}; BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"; AWS=${AWS:-"10 12"}; BL=${BL-2}
rm -rf "$W"; mkdir -p "$W"; cd "$W"
source "$root/scripts/eqy-env.sh"
for t in sby yosys z3; do command -v $t >/dev/null || { echo "outil absent : $t"; exit 2; }; done
rc=0
bl() { if [ -n "$BL" ] && [ -x "$HOME/bl.sh" ]; then "$HOME/bl.sh" "$BL" "$@"; else "$@"; fi; }
cp "$root/verif/t4/regfile_props.v" .
{ echo "t4-regfile-formal le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V)"; sha256sum "$lib/RegFile.v" regfile_props.v; } > PROVENANCE.txt
mk() {  # nom, fichier RegFile, largeur d'adresse, sonde
  local n=$1 f=$2 aw=$3 p=$4
  cat > "$n.sby" <<EOF
[options]
mode prove
depth 2

[engines]
smtbmc z3

[script]
read -formal -sv -DBSV_NO_INITIAL_BLOCKS RegFile.v regfile_props.v
chparam -set AW $aw -set P $p rfp
prep -top rfp

[files]
RegFile.v $f
regfile_props.v
EOF
}
echo "==> preuves (RegFile.v de la bibliothèque de bsc)"
for aw in $AWS; do for p in 1 2 3 4 5; do
  n=rf_${aw}_$p; mk $n "$lib/RegFile.v" $aw $p
  bl sby -f $n.sby > $n.out 2>&1
  if grep -q "successful proof by k-induction" $n/logfile.txt 2>/dev/null; then echo "    adresse $aw bits, sonde port $p : PROUVÉ"
  else echo "    adresse $aw bits, sonde port $p : ÉCHEC ($(tail -2 $n.out | tr '\n' ' ' | cut -c1-120))"; rc=1; fi
done; done
echo "==> contre-épreuves (RegFile.v faussé, adresse de 10 bits)"
mut() {  # nom, motif sed
  local name=$1 expr=$2 failed="" p
  cp "$lib/RegFile.v" "m-$name.v"; sed -i -E "$expr" "m-$name.v"
  if cmp -s "$lib/RegFile.v" "m-$name.v"; then echo "    $name : motif absent"; rc=1; return; fi
  for p in 1 2 3 4 5; do
    n=m_${name}_$p; mk $n "$PWD/m-$name.v" 10 $p
    bl sby -f $n.sby > $n.out 2>&1
    grep -q "DONE (FAIL" $n.out && failed="$failed $p"
  done
  if [ -n "$failed" ]; then echo "    $name : refusée (sonde$failed)"; else echo "    $name : ACCEPTÉE"; rc=1; fi
}
mut adresse-ecriture 's/arr\[ADDR_IN\] <= /arr[ADDR_IN ^ 1] <= /'
mut sans-we 's/if \(WE\)/if (1)/'
mut port2-sur-port1 's/assign D_OUT_2 = arr\[ADDR_2\];/assign D_OUT_2 = arr[ADDR_1];/'
echo "code : $rc (dossier $W)"
exit $rc
