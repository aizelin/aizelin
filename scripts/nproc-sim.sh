#!/bin/bash
# Simule sur le RTL (Verilator) une image à trois processus (mk-image.py --n3) : la sortie doit rester
# « Hello from CompCert » répété, comme à deux processus.  Usage : nproc-sim.sh DOSSIER_IMAGE [CYCLES]
# Variables : CLONE (arbre avec deps/bedrock2 construit), GEN (Verilog de mkTop), BSC_HOME, OUT.
set -e
set -o pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
IMG=$(readlink -f "$1"); CYCLES=${2:-3000000}
CLONE=${CLONE:-$HOME/risc-v-final}; B=$CLONE/deps/bedrock2
GEN=${GEN:-$HOME/risc-v-fresh17/hw/rtl/generated-iaddr12}
lib="${BSC_HOME:-$HOME/bsc-src/inst}/lib/Verilog"
OUT=${OUT:-$HOME/nproc-sim}; mkdir -p "$OUT/obj-build"; cd "$OUT"
cp "$root/verif/demo/tb.v" tb.v
python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v > /dev/null
[ -x obj-build/sim ] || verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT \
    -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-4}" \
    --top-module tb -Mdir obj-build -o sim tb.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" \
    "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 || { tail -20 build.log; exit 1; }
run=$(mktemp -d -p "$OUT"); cp "$IMG"/program?.hex "$run"/; cd "$run"
"$OUT/obj-build/sim" +cycles=$CYCLES | tee sim.out | tail -c 300
