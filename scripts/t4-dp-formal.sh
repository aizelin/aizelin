#!/bin/bash
# T4, DP16KD : PREUVE (SymbiYosys, induction, yices) que le modèle de simulation du dépôt (cells_sim.v de Yosys complété par
# scripts/mk-dp16kd-sim.py) égale le modèle de référence de verif/t4/ref_blocs.v pour toute suite d'entrées, tout port, toute
# adresse, dans chacun des modes que la netlist emploie (largeurs, mode d'écriture, ports actifs, contenu initial).
# Le contenu initial (INITVAL) est un tirage fixe : le même chemin d'initialisation est recoupé par simulation pour
# d'autres tirages (scripts/t4-blocs.sh) ; la preuve porte sur les transitions et les sorties.
#
# Étapes :
#  1. copies instrumentées des deux modèles + miters (scripts/t4-dp-formal-gen.py ; raisonnement dans son en-tête) ;
#  2. recoupement par simulation : chaque copie, avec l'original de l'autre côté, passe les bancs de scripts/t4-blocs.sh
#     pour les modes de la netlist (les copies se comportent comme les originaux) ;
#  3. une preuve par mode (sby, induction) ;
#  4. contre-épreuves : le modèle du dépôt est faussé (organisation des bits, indice d'INITVAL, mode d'écriture) ;
#     chaque faute doit être réfutée (sby, parcours borné) dans au moins un mode.
# Ce que cela ne lève pas : les deux modèles viennent de la même documentation publique du fabricant ; la collision de
# deux ports sur un même mot dans un même cycle est exclue par hypothèse (non modélisée) ; RST vaut 0 dans la netlist
# (modes avec RST non constant : hors preuve).
#
# Usage : scripts/t4-dp-formal.sh [dossier de travail]
# Variables : BLOCS (dossier de sortie de scripts/t4-blocs.sh : modes.json et tb/, défaut $HOME/t4-blocs), FORMAL_TOOLS,
#   BL (Go réservés par bancs sby via ~/bl.sh, défaut 5 ; vide pour ne pas passer par bl.sh), K (profondeur, défaut 3).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
W=${1:-$HOME/t4-dp-formal}; BLOCS=${BLOCS:-$HOME/t4-blocs}; BL=${BL-5}; K=${K:-3}
ysh=/usr/share/yosys; [ -d "$ysh/ecp5" ] || ysh=$(dirname "$(readlink -f "$(command -v yosys)")")/../share/yosys
[ -f "$BLOCS/modes.json" ] || { echo "ÉCHEC : $BLOCS/modes.json absent (lancer scripts/t4-blocs.sh d'abord)"; exit 2; }
rm -rf "$W"; mkdir -p "$W"; cd "$W"
source "$root/scripts/eqy-env.sh"
for t in sby yosys yices-smt2 iverilog python3; do command -v $t >/dev/null || { echo "outil absent : $t"; exit 2; }; done
rc=0
bl() { if [ -n "$BL" ] && [ -x "$HOME/bl.sh" ]; then "$HOME/bl.sh" "$BL" "$@"; else "$@"; fi; }
python3 -I "$root/scripts/mk-dp16kd-sim.py" "$ysh/ecp5/cells_sim.v" cells_beh.v > /dev/null || exit 1
cp "$root/verif/t4/ref_blocs.v" .
gen() {  # dossier, modèle du dépôt
  python3 -I "$root/scripts/t4-dp-formal-gen.py" "$BLOCS/modes.json" "$2" ref_blocs.v "$1" > /dev/null
}
gen g cells_beh.v || { echo "ÉCHEC : génération"; exit 1; }
{ echo "t4-dp-formal le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V), $(yices-smt2 --version | head -1)"
  sha256sum "$root/verif/t4/ref_blocs.v" "$ysh/ecp5/cells_sim.v" g/fm.v g/fr.v g/dpf_*.v; } > PROVENANCE.txt
n=$(wc -l < g/liste.txt)
echo "==> 2. copies instrumentées contre les originaux (simulation, modes de la netlist)"
for i in $(seq 0 $((n - 1))); do
  tb=$BLOCS/tb/tb_dp_netlist$i.v; [ -f "$tb" ] || { echo "    banc absent : $tb"; rc=1; continue; }
  # copie du modèle + référence d'origine ; modèle d'origine + copie de la référence
  python3 -I - "$BLOCS/cells_beh.v" > dp_orig.v <<'PY'
import re, sys
t = open(sys.argv[1]).read()
print(re.search(r"^module DP16KD\(.*?^endmodule", t, re.S | re.M).group(0))
PY
  iverilog -g2012 -s tb_dp_netlist$i -o s1_$i.vvp "$tb" g/fm.v ref_blocs.v > s1_$i.log 2>&1 && vvp -n s1_$i.vvp > s1_$i.out 2>&1
  grep -q "^PASS" s1_$i.out && echo "    mode $i, copie du modèle contre la référence d'origine : PASS" || { echo "    mode $i, copie du modèle : ÉCHEC"; rc=1; }
  iverilog -g2012 -s tb_dp_netlist$i -o s2_$i.vvp "$tb" dp_orig.v g/fr.v > s2_$i.log 2>&1 && vvp -n s2_$i.vvp > s2_$i.out 2>&1
  grep -q "^PASS" s2_$i.out && echo "    mode $i, modèle d'origine contre la copie de la référence : PASS" || { echo "    mode $i, copie de la référence : ÉCHEC"; rc=1; }
done
echo "==> 3. preuves (sby, induction)"
for i in $(seq 0 $((n - 1))); do
  ( cd g && bl sby -f dpf_$i.sby > sby_$i.out 2>&1 )
  if grep -q "successful proof by k-induction" g/dpf_$i/logfile.txt 2>/dev/null; then echo "    mode $i : PROUVÉ ($(grep -m1 'Elapsed clock' g/dpf_$i/logfile.txt | sed 's/.*(\(.*\))/\1/') s)"
  else echo "    mode $i : ÉCHEC ($(tail -2 g/sby_$i.out | tr '\n' ' ' | cut -c1-120))"; rc=1; fi
done
echo "==> 4. contre-épreuves (modèle du dépôt faussé, parcours borné de profondeur $K)"
mut() {  # nom, motif sed
  local name=$1 expr=$2 failed="" i
  cp cells_beh.v "m-$name.v"; sed -i -E "$expr" "m-$name.v"
  if cmp -s cells_beh.v "m-$name.v"; then echo "    $name : motif absent du modèle"; rc=1; return; fi
  gen "gm-$name" "m-$name.v" || { echo "    $name : génération impossible"; rc=1; return; }
  for i in $(seq 0 $((n - 1))); do
    ( cd "gm-$name" && sed -i "s/^mode prove/mode bmc/; s/^depth .*/depth $K/" dpf_$i.sby && bl sby -f dpf_$i.sby > sby_$i.out 2>&1 )
    grep -q "DONE (FAIL" "gm-$name/sby_$i.out" && failed="$failed $i"
  done
  if [ -n "$failed" ]; then echo "    $name : refusée (mode$failed)"; else echo "    $name : ACCEPTÉE"; rc=1; fi
}
mut flot 's/phys = \(s \/ 8\) \* 9 \+ \(s % 8\);/phys = s;/'
mut initval 's/\(k\/18\)\*20/(k\/18)*19/'
mutf() {  # nom, motif sed appliqué à la copie instrumentée du modèle (g/fm.v)
  local name=$1 expr=$2 failed="" i
  rm -rf "gm-$name"; mkdir "gm-$name"; cp g/*.v g/*.sby g/liste.txt "gm-$name/"; sed -i -E "$expr" "gm-$name/fm.v"
  if cmp -s g/fm.v "gm-$name/fm.v"; then echo "    $name : motif absent de la copie instrumentée"; rc=1; return; fi
  for i in $(seq 0 $((n - 1))); do
    ( cd "gm-$name" && sed -i "s/^mode prove/mode bmc/; s/^depth .*/depth $K/" dpf_$i.sby && bl sby -f dpf_$i.sby > sby_$i.out 2>&1 )
    grep -q "DONE (FAIL" "gm-$name/sby_$i.out" && failed="$failed $i"
  done
  if [ -n "$failed" ]; then echo "    $name : refusée (mode$failed)"; else echo "    $name : ACCEPTÉE"; rc=1; fi
}
mutf normal-through 's/if \(WRITEMODE_A == "WRITETHROUGH"\) begin doa_r/if (WRITEMODE_A == "WRITETHROUGH" || WRITEMODE_A == "NORMAL") begin doa_r/'
mutf readbefore 's/doa_r <= olda;/doa_r <= newa;/'
echo "code : $rc (dossier $W)"
exit $rc
