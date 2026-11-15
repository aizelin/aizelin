#!/bin/bash
# T4, blocs de l'ECP5 : les modèles de simulation de DP16KD et de MULT18X18D que le dépôt utilise (cells_sim.v de Yosys
# complété par scripts/mk-dp16kd-sim.py ; eqy/mult18x18d-model.v) sont comparés, sur les modes que la netlist emploie,
# à des modèles de référence écrits ici (verif/t4/ref_blocs.v, organisation différente).
#
#  1. synthèse du sommet de carte (comme scripts/fpga-demo.sh) ; scripts/t4-blocs-modes.py liste les modes des 24 DP16KD
#     et des 10 MULT18X18D (paramètres, nature constante ou signal de chaque broche de commande) ;
#  2. scripts/t4-blocs-gen.py fabrique un banc par mode, plus un balayage de tout le domaine que le modèle prétend couvrir ;
#  3. chaque banc pilote les deux modèles avec les mêmes entrées (contenu initial aléatoire compris), compare les sorties
#     à chaque cycle et relit toute la mémoire ;
#  4. contre-épreuves : le modèle du dépôt est faussé (organisation des bits, mode d'écriture, indice d'INITVAL, octet
#     autorisé, signe du multiplieur) ; chaque faute doit faire échouer au moins un banc.
# Ce que cela ne lève pas : les deux modèles sont écrits d'après la même documentation publique du fabricant, jamais
# confrontée au silicium ni à un modèle de Lattice (docs/tcb.md, T4).
#
# Usage : scripts/t4-blocs.sh [dossier de travail]
# Variables : NETLIST (system.json déjà synthétisé : saute l'étape 1), CLONE, GEN (Verilog de mkTop, défaut
#   $CLONE/hw/rtl/generated-iaddr12), SYS (system.v), CYCLES (défaut 50000 par banc).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
W=${1:-$HOME/t4-blocs}
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}; BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"; CYC=${CYCLES:-50000}
ysh=$(dirname "$(readlink -f "$(command -v yosys)")")/../share/yosys
rm -rf "$W"; mkdir -p "$W/in"; cd "$W"
rc=0
if [ -n "${NETLIST:-}" ]; then cp "$NETLIST" system.json
else
  if [ -z "${SYS:-}" ]; then
    UART=1 UART_DIV=13 python3 -I "$root/scripts/fix-system-ram.py" "$CLONE/deps/bedrock2/processor/integration/system.v" in/system.v > /dev/null || exit 1
    SYS=$W/in/system.v
  fi
  cp "$SYS" system.v
  python3 -I - <<'PY'
s = 0x2545F4914F6CDD1D
for k in range(4):
    with open("program%d.hex" % k, "w") as f:
        for _ in range(8192):
            s ^= (s << 13) & (2**64 - 1); s ^= s >> 7; s ^= (s << 17) & (2**64 - 1)
            f.write("%02x\n" % (s & 255))
PY
  echo "==> synthèse du sommet de carte"
  yosys -q -l synth.log -p "read_verilog -sv system.v $root/hw/rtl/ecp5_top.v $GEN/mkTop.v $GEN/mkBramInst.v $lib/FIFO2.v $lib/RegFile.v; synth_ecp5 -top top -json system.json" > /dev/null 2>&1 \
    || { echo "ÉCHEC de la synthèse"; tail -3 synth.log; exit 1; }
fi
{ echo "t4-blocs le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V), $(iverilog -V 2>/dev/null | head -1)"
  sha256sum system.json "$root/verif/t4/ref_blocs.v" "$root/eqy/mult18x18d-model.v" "$ysh/ecp5/cells_sim.v"; } > PROVENANCE.txt
echo "==> modes employés par la netlist"
YOSYS_DATDIR=$ysh python3 -I "$root/scripts/t4-blocs-modes.py" system.json modes.json | cut -c1-260 || { echo "ÉCHEC : mode hors du domaine couvert"; exit 1; }
python3 -I "$root/scripts/mk-dp16kd-sim.py" "$ysh/ecp5/cells_sim.v" cells_beh.v > /dev/null || exit 1
python3 -I "$root/scripts/t4-blocs-gen.py" modes.json tb "$CYC" || exit 1
cp "$root/verif/t4/ref_blocs.v" "$root/eqy/mult18x18d-model.v" .
run() {  # nom, modèle DP16KD, modèle MULT ; renvoie 0 si PASS
  local n=$1 dp=$2 mu=$3
  iverilog -g2012 -I "$ysh/ecp5" -s "tb_$n" -o "$n.vvp" "tb/tb_$n.v" "$dp" ref_blocs.v "$mu" > "$n-iv.log" 2>&1 || { echo "    compilation en échec : $n"; head -3 "$n-iv.log"; return 2; }
  vvp -n "$n.vvp" > "$n.log" 2>&1
  grep -q "^PASS" "$n.log"
}
echo "==> comparaison des modèles du dépôt aux modèles de référence"
for n in $(cat tb/liste.txt); do
  run "$n" cells_beh.v mult18x18d-model.v; r=$?
  line=$(grep -E " : [0-9]+ (cycles|produits)" "$n.log" | head -1 | cut -c1-110)
  case $n in
    info_*) if [ $r -eq 0 ]; then echo "    $n : identiques (information, hors usage)"; else echo "    $n : DIFFÈRENT (information, hors usage) : $(grep -m1 '^ECART' $n.log | cut -c1-110)"; fi ;;
    *) if [ $r -eq 0 ]; then echo "    $n : PASS ($line)"; else echo "    $n : ÉCHEC $(grep -m1 '^ECART' $n.log | cut -c1-110)"; rc=1; fi ;;
  esac
done
echo "==> contre-épreuves (modèle du dépôt faussé)"
mut() {  # nom, fichier, motif sed, préfixe des bancs concernés
  local name=$1 file=$2 expr=$3 pre=$4 failed="" n
  cp "$file" "m-$name.v"; sed -i -E "$expr" "m-$name.v"
  if cmp -s "$file" "m-$name.v"; then echo "    $name : motif absent du modèle"; rc=1; return; fi
  for n in $(grep -v '^info_' tb/liste.txt | grep "^$pre"); do
    if [ "$pre" = dp ]; then run "$n" "m-$name.v" mult18x18d-model.v; else run "$n" cells_beh.v "m-$name.v"; fi
    [ $? -eq 1 ] && failed="$failed $n"
  done
  if [ -n "$failed" ]; then echo "    $name : refusée ($(echo $failed | wc -w) banc(s), ex. $(echo $failed | cut -d' ' -f1))"
  else echo "    $name : ACCEPTÉE"; rc=1; fi
}
mut dp-flot cells_beh.v 's/phys = \(s \/ 8\) \* 9 \+ \(s % 8\);/phys = s;/' dp
mut dp-initval cells_beh.v 's/\(k\/18\)\*20/(k\/18)*19/' dp
mut dp-readbefore cells_beh.v 's/doa_r <= olda;\n/XX/; s/else if \(WRITEMODE_A == "READBEFOREWRITE"\) doa_r <= olda;/else if (WRITEMODE_A == "READBEFOREWRITE") doa_r <= newa;/' dp
mut dp-through cells_beh.v 's/if \(WRITEMODE_B == "WRITETHROUGH"\) dob_r <= newb;/if (WRITEMODE_B == "WRITETHROUGH") dob_r <= oldb;/' dp
mut dp-octet cells_beh.v 's/if \(ADA0\) begin newa\[ba\]/if (ADA1) begin newa[ba]/' dp
mut mul-signe mult18x18d-model.v 's/wire \[35:0\] ea = SIGNEDA \?/wire [35:0] ea = SIGNEDB ?/' mul
mut mul-nonsigne mult18x18d-model.v "s/\{18'b0, a\}/{18'b1, a}/" mul
echo "code : $rc (dossier $W)"
exit $rc
