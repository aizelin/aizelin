#!/bin/bash
# Démo sur carte ECP5 (J7) : image système (noyau + deux programmes CompCert) + émetteur série,
# simulation Verilator du décodage série, puis synthèse Yosys, placement-routage nextpnr et flux binaire ecppack.
# Prérequis : ceux de scripts/demo.sh (build-user.sh, kernel-build.sh, Verilog régénéré) ; ecppack pour le flux.
# Variables : CLK_HZ (horloge du système, défaut 1500000 = 12 MHz / 8, voir hw/rtl/ecp5_top.v), BAUD (défaut 115200), CYCLES (simulation),
#             GEN (Verilog), CLONE, OUT.  Sortie : $OUT/fpga/ (system.json, system.bit si ecppack est disponible).
# Les broches viennent de ecp5evn.lpf (horloge, LED) ; UART_PIN place `uart_tx` : P3 (voie B de la puce FTDI, après
# modification de la carte) ou C6 (broche 1 du PMOD, adaptateur USB-série 3,3 V) ; voir hw/fpga/README.fr.md.
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CLONE=${CLONE:-$HOME/risc-v}; B=$CLONE/deps/bedrock2
GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}
OUT=${OUT:-$HOME/demo-build}
CLK_HZ=${CLK_HZ:-1500000}; BAUD=${BAUD:-115200}
DIV=$(( (CLK_HZ + BAUD / 2) / BAUD ))
source "$CLONE/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
[ -f "$OUT/program0.hex" ] || { echo "image absente : lancer scripts/demo.sh d'abord (produit $OUT/program?.hex)" >&2; exit 1; }
mkdir -p "$OUT/fpga"; cd "$OUT/fpga"; rm -f *.hex; cp "$OUT"/program?.hex .
UART=1 UART_DIV=$DIV python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v > /dev/null
echo "==> simulation du décodage série (DIV = $DIV cycles par bit)"
cp "$root/verif/demo/tb_uart.v" .
verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN \
    -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS -GDIV=$DIV -j "${JOBS:-6}" --top-module tb -Mdir obj -o sim \
    tb_uart.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 \
  || { tail -20 build.log; exit 1; }
./obj/sim +cycles=${CYCLES:-4000000} | tee uart.out | head -c 400; echo
echo "==> synthèse et placement-routage"
yosys -q -l synth.log -p "read_verilog -sv system.v $root/hw/rtl/ecp5_top.v $GEN/mkTop.v $GEN/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v; synth_ecp5 -top top -json system.json" > /dev/null 2>&1
cp "$B/processor/integration/ecp5evn.lpf" .
LPFOPT=--lpf-allow-unconstrained
if [ -n "${UART_PIN:-}" ]; then
  printf 'LOCATE COMP "uart_tx" SITE "%s";\nIOBUF PORT "uart_tx" IO_TYPE=LVCMOS33;\n' "$UART_PIN" >> ecp5evn.lpf; LPFOPT=
else
  echo "AVERTISSEMENT : UART_PIN non fourni, la broche uart_tx n'est pas placée (voir hw/fpga/README.fr.md)"
fi

nextpnr-ecp5 --json system.json --textcfg system.config --um5g-85k --package CABGA381 --lpf ecp5evn.lpf $LPFOPT \
  --freq 3 --seed 1 > pnr.log 2>&1 || true
grep -E "Max frequency|LUT4|DP16KD|ERROR" pnr.log | tail -6
if command -v ecppack > /dev/null && [ -f system.config ]; then ecppack --compress system.config system.bit && echo "flux binaire : $OUT/fpga/system.bit"; fi
