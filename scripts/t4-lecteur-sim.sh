#!/bin/bash
# T4, lecture du Verilog, partie mémoires et état : ce que le BLIF d'Icarus ne porte pas (tableaux d'octets de la RAM de
# system.v, banc RegFile.v, valeurs initiales) est recoupé par simulation, mêmes stimuli des deux côtés.
#
# Chaque module est lu deux fois : par Icarus (le Verilog d'origine) et par Yosys (read_verilog, proc, tableaux conservés,
# réécrit par write_verilog, modules suffixés _y). Un banc (verif/t4/) pilote les deux copies avec les mêmes entrées,
# compare à chaque cycle sorties et état interne (hiérarchie conservée) par « !== » (les x aussi), puis compare tout le
# contenu des mémoires.
#   - system.v entier (RAM de 8 192 mots initialisée par $readmemh, CLINT, émetteur série, SPI, décodage), mkTop remplacé
#     par un générateur de requêtes (verif/t4/mkTop_stim.v) : 300 000 cycles ;
#   - RegFile.v (adresse de 10 bits, mot de 32 bits, cinq ports de lecture) : 400 000 cycles.
# Contre-épreuves : la netlist de Yosys est faussée (octet écrit de la RAM, comparateur du CLINT, adresse d'écriture de
# RegFile) ; chaque banc doit alors échouer.
#
# Usage : scripts/t4-lecteur-sim.sh [dossier de travail]
# Variables : SYS (system.v ; défaut fabriqué par fix-system-ram.py depuis $CLONE/deps/bedrock2), CLONE, BSC_HOME
#   (RegFile.v de la bibliothèque de bsc), RFAW (largeurs d'adresse de RegFile, défaut « 10 12 »).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
W=${1:-$HOME/t4-lecteur-sim}
CLONE=${CLONE:-$HOME/risc-v}; BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"; T=$root/verif/t4
export RFAW=${RFAW:-"10 12"}   # largeurs d'adresse de RegFile : 10 (copie figée) et 12 (Verilog de production, mkBramInst.v)
rm -rf "$W"; mkdir -p "$W/in"; cd "$W"
if [ -z "${SYS:-}" ]; then
  UART=1 UART_DIV=13 python3 -I "$root/scripts/fix-system-ram.py" "$CLONE/deps/bedrock2/processor/integration/system.v" in/system.v > /dev/null || exit 1
  SYS=$W/in/system.v
fi
cp "$SYS" system.v
# contenu initial de la RAM : quatre fichiers de 8 192 octets pseudo-aléatoires (xorshift), lus par $readmemh
python3 -I - <<'PY'
s = 0x2545F4914F6CDD1D
for k in range(4):
    with open("program%d.hex" % k, "w") as f:
        for _ in range(8192):
            s ^= (s << 13) & (2**64 - 1); s ^= s >> 7; s ^= (s << 17) & (2**64 - 1)
            f.write("%02x\n" % (s & 255))
PY
{ echo "t4-lecteur-sim le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V), $(iverilog -V 2>/dev/null | head -1)"
  sha256sum system.v "$lib/RegFile.v" "$T"/*.v; } > PROVENANCE.txt
rc=0
yosys -q -l ys-sys.log -p "read_verilog -sv -DSYNTHESIS system.v
read_verilog -sv -DSYNTHESIS -DBLACKBOX $T/mkTop_stim.v
hierarchy -check -top system
proc
opt_clean
write_verilog -noattr sys_raw.v" > /dev/null 2>&1 || { echo "ÉCHEC : lecture de system.v par Yosys"; tail -5 ys-sys.log; exit 1; }
for aw in $RFAW; do
yosys -q -l ys-rf$aw.log -p "read_verilog -sv -DSYNTHESIS -DBSV_NO_INITIAL_BLOCKS $lib/RegFile.v
chparam -set addr_width $aw -set data_width 32 -set lo 0 -set hi $(( (1 << aw) - 1 )) RegFile
hierarchy -check -top RegFile
proc
opt_clean
write_verilog -noattr rf_raw$aw.v" > /dev/null 2>&1 || { echo "ÉCHEC : lecture de RegFile.v par Yosys (adresse $aw)"; tail -5 ys-rf$aw.log; exit 1; }
done
# noms de modules suffixés _y (les paramètres sont déjà figés dans les modules dérivés de Yosys)
python3 -I - <<'PY' || exit 1
import re
t = open("sys_raw.v").read()
t = re.sub(r"\\\$paramod\\ram\\\S+", "ram_y", t)
t = re.sub(r"\\\$paramod\\uart_tx\\\S+", "uart_tx_y", t)
t = re.sub(r"\bmodule clint\(", "module clint_y(", t)
t = re.sub(r"^  clint clint \(", "  clint_y clint (", t, flags=re.M)
t = t.replace("module system(", "module system_y(")
open("sys_y.v", "w").write(t)
import os
for aw in os.environ["RFAW"].split():
    t = open("rf_raw%s.v" % aw).read()
    t, k = re.subn(r"\bmodule \\?\$?\S*RegFile\S*\s*\(", "module RegFile_y #(parameter addr_width = %s, data_width = 32, lo = 0, hi = %d) (" % (aw, 2 ** int(aw) - 1), t)
    assert k == 1
    open("rf_y%s.v" % aw, "w").write(t)
PY
grep -q "^module ram_y" sys_y.v && grep -q "^module system_y" sys_y.v || { echo "ÉCHEC : renommage des modules"; exit 1; }
sim() {  # nom, options iverilog, fichiers... ; ligne de résultat sur stdout, code 0 si PASS
  local n=$1 opt=$2; shift 2
  iverilog -g2012 $opt -s tb -o "$n.vvp" "$@" > "$n-iv.log" 2>&1 || { echo "    compilation Icarus en échec ($n)"; head -5 "$n-iv.log"; return 2; }
  vvp -n "$n.vvp" > "$n.log" 2>&1
  grep -q "^PASS" "$n.log"
}
echo "==> system.v : Icarus (origine) contre Yosys (netlist de proc), mêmes requêtes"
sim sys "-DSYNTHESIS" $T/tb_sys.v system.v $T/mkTop_stim.v sys_y.v; r=$?
grep -E "^(couverture|tb_|PASS|FAIL|ECART)" sys.log | head -8
[ $r -eq 0 ] || rc=1
echo "==> CLINT : égalité mtime = mtimecmp comprise (verif/t4/tb_clint.v)"
sim clint "-DSYNTHESIS" $T/tb_clint.v system.v sys_y.v; r=$?
grep -E "^(tb_|PASS|FAIL|ECART)" clint.log | head -8
[ $r -eq 0 ] || rc=1
for aw in $RFAW; do
echo "==> RegFile.v (adresse de $aw bits) : Icarus (origine) contre Yosys (netlist de proc), mêmes entrées"
sim rf$aw "-DBSV_NO_INITIAL_BLOCKS -Ptb.AW=$aw" $T/tb_regfile.v $lib/RegFile.v rf_y$aw.v; r=$?
grep -E "^(tb_|PASS|FAIL|ECART)" rf$aw.log | head -8
[ $r -eq 0 ] || rc=1
done
echo "==> contre-épreuves (netlist de Yosys faussée)"
python3 -I - <<'PY' || exit 1
import re, sys
def mut(src, dst, pat, rep):
    t = open(src).read()
    u, k = re.subn(pat, rep, t, count=1)
    if k != 1:
        sys.exit("motif absent : " + pat)
    open(dst, "w").write(u)
mut("sys_y.v", "mut-ram.v", r"(byte1\[\w+\]\[0:0\] <= )(\w+)\[0\]", r"\1\2[1]")      # un bit d'octet écrit vient du voisin
mut("sys_y.v", "mut-clint.v", r"assign mtip = mtime >= mtimecmp;", "assign mtip = mtime > mtimecmp;")
import os
for aw in os.environ["RFAW"].split():
    mut("rf_y%s.v" % aw, "mut-rf%s.v" % aw, r"(assign _00_ = WE \? )ADDR_IN", r"\1{ADDR_IN[%d:1], 1'b0}" % (int(aw) - 1))
PY
cnt() { sim "$@"; r=$?; local n=$1; if [ $r -eq 1 ]; then echo "    contre-épreuve $n : refusée ($(grep -m1 '^ECART' $n.log | cut -c1-90))"
  else echo "    contre-épreuve $n : ACCEPTÉE ou en échec (code $r)"; rc=1; fi; }
cnt mut-ram "-DSYNTHESIS" $T/tb_sys.v system.v $T/mkTop_stim.v mut-ram.v
cnt mut-clint "-DSYNTHESIS" $T/tb_clint.v system.v mut-clint.v
for aw in $RFAW; do cnt mut-rf$aw "-DBSV_NO_INITIAL_BLOCKS -Ptb.AW=$aw" $T/tb_regfile.v $lib/RegFile.v mut-rf$aw.v; done
echo "code : $rc (dossier $W)"
exit $rc
