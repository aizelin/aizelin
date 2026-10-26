#!/usr/bin/env bash
# J2 : simulation de la netlist du SYSTÈME COMPLET tel que placé-routé (synthèse « à plat »,
# mémoire programme en blocs RAM DP16KD), comparée au RTL du même système.
# Les deux sont pilotés par le même banc (horloge, MISO relié à MOSI) et on compare toutes les
# transitions des sorties externes : LED, horloge SPI, MOSI, chip-select, ampoule.
# Complète scripts/gate-sim.sh, qui simule la synthèse hiérarchique (mémoire en LUT).
# Usage : scripts/system-gate-sim.sh     Sortie : tmp/system-gate-sim/
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
lib="$BSC_HOME/lib/Verilog"
gen="$root/hw/rtl/generated"
integ="$root/deps/bedrock2/processor/integration"
ysh="$(dirname "$(command -v yosys)")/../share/yosys"
w="$root/tmp/system-gate-sim"; rm -rf "$w"; mkdir -p "$w"; cd "$w"

( cd "$integ" && make program0.hex program1.hex program2.hex program3.hex > /dev/null )
python3 "$root/scripts/fix-system-ram.py" "$integ"/system.v system.v > /dev/null   # écart T13
cp "$integ"/program?.hex .

cat > tb.v <<'V'
module tb;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb));
  initial begin #90000 $finish; end
  always @(led or spi_clk or spi_mosi or spi_csn or lightbulb)
    $display("OUT t=%0t led=%h clk=%b mosi=%b csn=%b lb=%b", $time, led, spi_clk, spi_mosi, spi_csn, lightbulb);
endmodule
V

# -j : la compilation g++ d'une netlist (~75 Mo de Verilog) avec 6 tâches a épuisé la mémoire de WSL (13 Go).
vflags="--binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -j ${JOBS:-2}"
mkdir -p rtl
verilator $vflags -DSYNTHESIS --top-module tb -Mdir rtl -o sim tb.v system.v "$gen/mkTop.v" "$gen/mkBramInst.v"   "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > rtl.build.log 2>&1
./rtl/sim 2>&1 | grep '^OUT' > rtl.log
echo "RTL : $(wc -l < rtl.log) transitions de sortie"

# Le cells_sim.v de Yosys 0.33 ne contient AUCUN comportement pour DP16KD (sorties jamais pilotées,
# donc des « x » partout) : on en fabrique une copie avec un modèle comportemental
# (scripts/mk-dp16kd-sim.py ; hypothèses listées dans son en-tête et dans docs/tcb.md).
# Les multiplieurs MULT18X18D de l'extension M (vides dans Yosys 0.33) : modèle eqy/mult18x18d-model.v.
# Leurs chaînes de retenue (CCU2C) forment des boucles combinatoires apparentes (UNOPTFLAT) que Verilator
# résout par itérations : la limite par défaut (100) ne suffit plus (« Active region did not converge »).
gflags="--converge-limit 1000000"
python3 "$root/scripts/mk-dp16kd-sim.py" "$ysh/ecp5/cells_sim.v" cells_beh.v > /dev/null

# Deux mappages de la mémoire : celui de Yosys par défaut (blocs RAM DP16KD ; c'est celui du
# placement-routage de scripts/pnr-ecp5.sh) et sans blocs RAM (-nobram, RAM répartie).
status=0
for variant in defaut:"" nobram:"-nobram"; do
  name="${variant%%:*}"; opts="${variant#*:}"
  mkdir -p "g-$name"
  yosys -q -p "read_verilog -sv -DSYNTHESIS system.v $gen/mkTop.v $gen/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v;     synth_ecp5 -top system $opts; write_verilog -noattr g-$name/gate.v" > /dev/null 2>&1
  verilator $vflags $gflags --top-module tb -I"$ysh/ecp5" -Mdir "g-$name/obj" -o sim tb.v "g-$name/gate.v" cells_beh.v "$root/eqy/mult18x18d-model.v"     > "g-$name/build.log" 2>&1
  "./g-$name/obj/sim" 2>&1 | grep '^OUT' > "g-$name/out.log"
  echo "--- netlist « $name » (DP16KD=$(grep -c DP16KD "g-$name/gate.v"), DPR16X4=$(grep -c TRELLIS_DPR16X4 "g-$name/gate.v")) : $(wc -l < "g-$name/out.log") transitions"
  python3 "$root/scripts/cmp-outputs.py" rtl.log "g-$name/out.log" || status=1
done
exit $status
