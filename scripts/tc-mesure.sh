#!/bin/bash
# Cadrage projet 11 : durée en cycles de chaque classe d'instruction du système complet (system.v + mkTop.v figé) sous
# Verilator, en variant les opérandes.  Usage : scripts/tc-mesure.sh   (B = arbre bedrock2 construit, défaut ~/risc-v/deps/bedrock2)
# Sortie : tmp/tc-mesure/res_{alu,mem,br,addr,wp}.txt (colonnes : classe, A, B, cycles entre les deux marqueurs pour 48 répétitions).
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"; V=$root/verif/temps-constant
B=${B:-$HOME/risc-v/deps/bedrock2}; lib=${BSC_HOME:-$HOME/bsc-src/inst}/lib/Verilog; G=$root/verif/formal/gen
W=$root/tmp/tc-mesure; rm -rf "$W"; mkdir -p "$W/obj"; cd "$W"
python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v > /dev/null
cp "$V/tb.v" .
verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE \
  --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-2}" --top-module tb -Mdir obj -o sim tb.v system.v \
  "$G/mkTop.v" "$G/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 || { tail -20 build.log; exit 1; }
run() { d=c; rm -rf $d; mkdir $d; python3 "$V/gen.py" "$1" "$2" "$3" $d; (cd $d && ../obj/sim | awk -v k="$1" -v a="$2" -v b="$3" -f "$V/m.awk"); }
PAIRS=(0,0 1,1 0x7fffffff,0xffffffff 0xdeadbeef,3 0x80000000,0xffffffff 12345,0 0xffffffff,1 0x12345678,0x9abcdef0 1,0x80000000 5,7 0xfffffff0,16)
for k in nop R:0,0 R:0,1 R:0,32 R:1,0 R:4,1 R:5,1 D:0 D:1 D:2 D:3 D:4 D:5 D:6 D:7; do for p in "${PAIRS[@]}"; do run $k ${p%,*} ${p#*,}; done; done > res_alu.txt
for k in lw lwdep lwlw sw swlw; do for p in "${PAIRS[@]}"; do run $k ${p%,*} ${p#*,}; done; done > res_mem.txt
for k in beq bne blt bltu; do for p in 1,1 1,2 2,1 0xffffffff,1 1,0xffffffff 0x80000000,0x7fffffff; do run $k ${p%,*} ${p#*,}; done; done > res_br.txt
for a in 0x7100 0x7104 0x0 0x7ff0 0x1001200c 0x10012008 0x0200bff8 0x02004000; do run ld:$a 1 2; done > res_addr.txt
run wp 1 1 > res_wp.txt; (cd c && ../obj/sim | grep -c "^MK 12 " || true) >> res_wp.txt   # 2e ligne : rangements de mauvais chemin vus au port
echo "==> tmp/tc-mesure/res_*.txt"
