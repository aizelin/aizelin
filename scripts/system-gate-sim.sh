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
cp "$integ"/system.v "$integ"/program?.hex .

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

# netlist du système, comme dans le flux de placement-routage
yosys -q -p "read_verilog -sv -DSYNTHESIS system.v $gen/mkTop.v $gen/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v; \
synth_ecp5 -top system; write_verilog -noattr system-gate.v" > /dev/null 2>&1

vflags="--binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -j ${JOBS:-6}"
mkdir -p rtl gate
verilator $vflags -DSYNTHESIS --top-module tb -Mdir rtl -o sim tb.v system.v "$gen/mkTop.v" "$gen/mkBramInst.v" \
  "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > rtl.build.log 2>&1
verilator $vflags --top-module tb -I"$ysh/ecp5" -Mdir gate -o sim tb.v system-gate.v "$ysh/ecp5/cells_sim.v" > gate.build.log 2>&1
./rtl/sim  2>&1 | grep '^OUT' > rtl.log
./gate/sim 2>&1 | grep '^OUT' > gate.log

echo "transitions de sortie : RTL=$(wc -l < rtl.log), portes=$(wc -l < gate.log)"
if cmp -s rtl.log gate.log && [ -s rtl.log ]; then
  echo "IDENTIQUES : toutes les transitions des sorties (LED, SPI, ampoule), instant compris"
else
  echo "DIFFÉRENTES :"; diff rtl.log gate.log | head -6; exit 1
fi
