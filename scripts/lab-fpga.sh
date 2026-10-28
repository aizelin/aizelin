#!/bin/bash
# Aizelin Lab : placement réel du système sur le FPGA, pour le niveau « FPGA » de la vue 3D (lab/fpga-data.js).
# Même conception que scripts/fpga-demo.sh (hw/rtl/ecp5_top.v, system.v avec l'émetteur série, Verilog régénéré),
# avec l'image vérifiée reconstruite à partir des lignes « I » de lab/traces/demo.trace ; synthèse Yosys,
# placement-routage nextpnr-ecp5 (LFE5UM5G-85F, boîtier CABGA381 : même grille de tuiles que la LFE5U-85F de la
# carte ULX3S), puis scripts/lab-fpga.py sur la configuration texte (--textcfg).
# Variables : CLONE (system.v et contraintes, défaut ~/risc-v), GEN (défaut $CLONE/hw/rtl/generated-iaddr12),
# OUT (défaut ~/lab-fpga), BSC_HOME.
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}; OUT=${OUT:-$HOME/lab-fpga}
B=$CLONE/deps/bedrock2; BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
mkdir -p "$OUT"; cd "$OUT"
python3 - "$root/lab/traces/demo.trace" <<'PY'
import sys
ram = bytearray(1 << 15)
for ln in open(sys.argv[1], encoding="utf-8"):
    if ln.startswith("I "):
        a, w = (int(x, 16) for x in ln.split()[1:3])
        ram[a:a + 4] = w.to_bytes(4, "little")
for k in range(4):
    open("program%d.hex" % k, "w").write("".join("%02x\n" % ram[4 * i + k] for i in range(len(ram) // 4)))
PY
UART=1 python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v > /dev/null
cp "$B/processor/integration/ecp5evn.lpf" .
echo "==> synthèse (Yosys)"
yosys -q -l synth.log -p "read_verilog -sv system.v $root/hw/rtl/ecp5_top.v $GEN/mkTop.v $GEN/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v; synth_ecp5 -top top -json system.json" > /dev/null 2>&1
echo "==> placement-routage (nextpnr-ecp5)"
nextpnr-ecp5 --json system.json --textcfg system.config --um5g-85k --package CABGA381 --lpf ecp5evn.lpf --lpf-allow-unconstrained \
  --freq 3 --seed 1 > pnr.log 2>&1 || true
grep -E "Max frequency|LUT4|TRELLIS_FF|DP16KD|MULT18X18D|ERROR" pnr.log | tail -8
test -s system.config
# NOTE : provenance affichée par la page ; par défaut, la date du Verilog et la fréquence atteinte
fmax=$(grep 'Max frequency for clock' pnr.log | grep 'div' | tail -1 | grep -o '[0-9.]* MHz' | head -1)
python3 "$root/scripts/lab-fpga.py" system.config "$root/lab/fpga-data.js" \
  "${NOTE:-Verilog régénéré le $(sed -n 1p "$GEN/PROVENANCE.txt" 2>/dev/null | sed 's/Verilog régénéré le //'), nextpnr-ecp5 graine 1, horloge du processeur ${fmax:-?} au plus}"
