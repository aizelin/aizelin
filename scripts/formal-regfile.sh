#!/bin/bash
# Le banc RegFile de la bibliothèque de bsc (mémoire d'instructions de mkBramInst.v, T3) est une mémoire de mots
# (verif/formal/regfile_props.v, inséré dans le module) : lecture à l'adresse J = dernier mot écrit en J, cinq ports,
# preuve non bornée par induction temporelle du SAT de Yosys. Largeur : l'adresse déployée (10 bits, 1 024 mots) avec
# des mots d'un bit, puis des mots de 8 bits sur 16 mots ; les mots de 32 bits ne concluent pas (SAT, au-delà de 100 s,
# sans cause claire : 24 bits concluent, 16 non) ; le RegFile copie chaque mot entier (`arr[ADDR_IN] <= D_IN`,
# `D_OUT = arr[ADDR]`) : ses bits de donnée sont indépendants, la preuve à un bit vaut pour 32 (lecture du source, non
# démontrée par l'outil). Contre-épreuve : un banc dont l'écriture ignore le bit 0 de l'adresse est réfuté.
# Usage : scripts/formal-regfile.sh   (BSC_LIB=<Verilog de la bibliothèque bsc>, défaut la copie figée verif/formal/gen/)
set -e
root=$(cd "$(dirname "$0")/.." && pwd)
FORMAL_TOOLS=${FORMAL_TOOLS:-$HOME/formal-tools/inst}
export PATH=$FORMAL_TOOLS/bin:$PATH
for t in yosys python3; do command -v $t >/dev/null || { echo "outil absent : $t" >&2; exit 2; }; done
lib=${BSC_LIB:-$root/verif/formal/gen}
w=${OUT:-$root/tmp/formal-regfile}
rm -rf "$w"; mkdir -p "$w"; cd "$w"
python3 - "$lib/RegFile.v" "$root/verif/formal/regfile_props.v" RegFile.v <<'EOP'
import sys
src, props, out = sys.argv[1:]
t = open(src).read()
i = t.rindex('endmodule')
open(out, 'w').write(t[:i] + open(props).read() + t[i:])
EOP
sed 's/arr\[ADDR_IN\] <=/arr[{ADDR_IN[addr_width-1:1],1'"'"'b0}] <=/' RegFile.v > RegFile_mut.v
cmp -s RegFile.v RegFile_mut.v && { echo "mutant identique à l'original" >&2; exit 2; }
run() {  # fichier largeur_adresse largeur_mot
  timeout 900 yosys -p "read_verilog -formal -sv -DSYNTHESIS -DBSV_NO_INITIAL_BLOCKS $1; chparam -set addr_width $2 -set data_width $3 -set lo 0 -set hi $((2**$2-1)) RegFile; prep -top RegFile; memory_map; async2sync; sat -tempinduct -prove-asserts -verify -seq 1 -maxsteps 6" > "${1%.v}_$2_$3.log" 2>&1
}
r=0
for cfg in "10 1" "4 8"; do set -- $cfg
  if run RegFile.v $1 $2; then echo "regfile_prove adresse $1 bits, mot $2 bits : PASS"; else echo "regfile_prove $1/$2 : ÉCHEC"; r=1; fi
  if run RegFile_mut.v $1 $2; then echo "regfile_mut $1/$2 : le mutant PASSE (anormal)"; r=1; else echo "regfile_mut $1/$2 : réfuté comme attendu"; fi
done
exit $r
