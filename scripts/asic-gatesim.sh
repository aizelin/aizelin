#!/usr/bin/env bash
# J9 : simulation au niveau des portes du cœur ASIC placé-routé. La netlist finale de LibreLane
# (final/nl/mkTop.nl.v : cellules sky130_fd_sc_hd, tampons de l'arbre d'horloge et du redimensionnement,
# macros SRAM en boîtes noires) est mise à plat par Yosys avec le comportement de chaque cellule lu
# dans la bibliothèque de temps du PDK (read_liberty : attributs function, ff et latch), puis simulée
# par Verilator dans le système de la démo avec le modèle comportemental des macros. Le journal du bus
# et du port de sortie (banc hw/asic/sim/tb_bus.v) est comparé à celui du RTL engendré par bsc.
# Simulation sans délais : elle ne dit rien des temps (voir la STA du flux).
# Usage : RUN=<exécution LibreLane> GEN=<Verilog engendré> IMG=<image> SYSV=<system.v> \
#         [CYCLES=3000000] [WORK=~/j9-work/gatesim] bash scripts/asic-gatesim.sh
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=asic-env.sh
source "$root/scripts/asic-env.sh"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
run="${RUN:-}"; gen="${GEN:?GEN : Verilog engendré}"; img="${IMG:?IMG : image}"
sysv="${SYSV:-$root/deps/bedrock2/processor/integration/system.v}"
cycles="${CYCLES:-3000000}"; work="${WORK:-$HOME/j9-work/gatesim}"
nl="${NL:-$run/final/nl/mkTop.nl.v}"   # NL : une autre netlist de l'exécution (après synthèse, par exemple)
liberty="$SKY130A/libs.ref/sky130_fd_sc_hd/lib/sky130_fd_sc_hd__tt_025C_1v80.lib"
model="$SKY130A/libs.ref/sky130_sram_macros/verilog/sky130_sram_2kbyte_1rw1r_32x512_8.v"
for f in "$nl" "$liberty" "$model"; do [ -f "$f" ] || { echo "Absent : $f" >&2; exit 1; }; done
rm -rf "$work"; mkdir -p "$work"; cd "$work"
cp "$img"/program[0-3].hex .
python3 -I "$root/scripts/fix-system-ram.py" "$sysv" system.v > /dev/null
cp "$root/hw/asic/sim/tb_bus.v" .
sed 's/parameter VERBOSE = 1 ;/parameter VERBOSE = 0 ;/' "$model" > sram_model.v
grep -q 'parameter VERBOSE = 0 ;' sram_model.v

# Yosys du système (0.33), indépendant de celui du flux : cellules lues dans la bibliothèque, macros SRAM
# en boîte noire (leur modèle est ajouté à la simulation), puis mise à plat et écriture en Verilog simple.
yosys -q -l yosys.log -p "read_liberty -ignore_miss_func $liberty; read_verilog -lib sram_model.v;
  read_verilog $nl; hierarchy -top mkTop; flatten; opt_clean -purge; stat; write_verilog -noattr mkTop_gates.v" > /dev/null
grep -E "Number of cells|\\\$_DFF|sky130_sram" yosys.log | sed 's/^ */  /' | head -12
echo "netlist : $(sha256sum < "$nl" | cut -c1-16) ($(grep -c 'sky130_fd_sc_hd__' "$nl") instances de cellules)"

vflags="--binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN
  -Wno-CASEINCOMPLETE --x-initial 0 -DSYNTHESIS -j ${JOBS:-2} --top-module tb"
# shellcheck disable=SC2086
verilator $vflags --x-assign 0 -Mdir ref -o sim tb_bus.v system.v "$gen/mkTop.v" "$gen/mkBramInst.v" \
  "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > ref.build.log 2>&1 || { tail -20 ref.build.log; exit 1; }
./ref/sim +cycles="$cycles" | grep -E '^(RQ|CAR|FIN) ' > ref.log
echo "ref    : $(grep -c '^RQ ' ref.log) requêtes, $(grep -c '^CAR ' ref.log) caractères"
status=0
for xa in 0 1; do
  # shellcheck disable=SC2086
  verilator $vflags --x-assign $xa -Mdir "gate$xa" -o sim tb_bus.v system.v mkTop_gates.v sram_model.v \
    > "gate$xa.build.log" 2>&1 || { tail -20 "gate$xa.build.log"; exit 1; }
  "./gate$xa/sim" +cycles="$cycles" > "gate$xa.out"
  grep -E '^(RQ|CAR|FIN) ' "gate$xa.out" > "gate$xa.log"
  warn=$(grep -c WARNING "gate$xa.out" || true)
  printf "portes (x=%s) : %s requêtes, %s caractères, %s avertissement(s) du modèle SRAM ; " "$xa" \
    "$(grep -c '^RQ ' "gate$xa.log")" "$(grep -c '^CAR ' "gate$xa.log")" "$warn"
  if cmp -s ref.log "gate$xa.log" && [ "$warn" = 0 ]; then echo "IDENTIQUE ($(sha256sum < "gate$xa.log" | cut -c1-16))"
  else echo "ÉCART"; diff ref.log "gate$xa.log" | awk 'NR <= 10' || true; status=1; fi
done
exit $status
