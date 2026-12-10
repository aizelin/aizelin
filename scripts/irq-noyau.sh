#!/bin/bash
# Interruption du minuteur sur l'image réelle (docs/irq-noninterference-cadrage.md §1) : image de KImageWords.v avec un
# boot.s qui ouvre MTIE et MPIE (scripts/irq-noyau.py), noyau et processus inchangés ; simulation Verilator sur le
# banc du Lab (+mtimecmp = cycle où le fil se lève), puis relevé de ce que fait le noyau de chaque interruption.
# Variables : CLONE (arbre bedrock2, défaut ~/risc-v-fresh14), GEN (Verilog, défaut verif/formal/gen), MTC (cycle, hex,
# défaut 3000), CYCLES (défaut 20000), OUT (défaut ~/irq-noyau).
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CLONE=${CLONE:-$HOME/risc-v-fresh14}; B=$CLONE/deps/bedrock2; GEN=${GEN:-$root/verif/formal/gen}
MTC=${MTC:-3000}; CYCLES=${CYCLES:-20000}; OUT=${OUT:-$HOME/irq-noyau}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
mkdir -p "$OUT"; cd "$OUT"
python3 "$root/scripts/irq-noyau.py" image .
cp "$root/verif/lab/tb_lab.v" tb_lab.v
python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v > /dev/null
if [ ! -x obj/sim ] || ! cmp -s tb_lab.v obj/tb_lab.v; then
  verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN \
    -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-2}" --top-module tb -Mdir obj -o sim \
    tb_lab.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 \
    || { tail -20 build.log; exit 1; }
  cp tb_lab.v obj/tb_lab.v
fi
./obj/sim +cycles=$CYCLES +trace=raw.txt +mtimecmp=$MTC > sim.out
python3 "$root/scripts/irq-noyau.py" analyse raw.txt > analyse.txt   # son échec arrête le script (set -e)
head -"${LIGNES:-12}" analyse.txt
