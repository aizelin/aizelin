#!/usr/bin/env bash
# J9 : contrôle par simulation de la partition du cœur ASIC. Le système de la démo (system.v corrigé par
# fix-system-ram.py, RAM chargée avec l'image program0..3.hex) est simulé deux fois avec Verilator :
#   ref  : mkTop.v + mkBramInst.v engendrés par bsc (RegFile de la bibliothèque bsc) ;
#   asic : mkTop.v + mkBramInst_sky130.v (scripts/asic-bram.py) + modèle comportemental des macros
#          SRAM livré dans le PDK (sky130_sram_macros, OpenRAM).
# Le banc hw/asic/sim/tb_bus.v imprime chaque requête du processeur sur le bus et chaque caractère du port
# de sortie : les deux journaux doivent être identiques. Avec NETLIST=<netlist .v de LibreLane>, la
# variante asic simule la netlist du cœur (cellules sky130_fd_sc_hd, voir scripts/asic-gatesim.sh).
# Usage : GEN=<Verilog engendré> IMG=<dossier des program*.hex> SYSV=<system.v de bedrock2> \
#         [CYCLES=3000000] [WORK=~/j9-work/sim] bash scripts/asic-sim.sh
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=asic-env.sh
source "$root/scripts/asic-env.sh"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
gen="${GEN:?GEN : Verilog engendré}"; img="${IMG:?IMG : dossier de l image}"
sysv="${SYSV:-$root/deps/bedrock2/processor/integration/system.v}"
cycles="${CYCLES:-3000000}"; work="${WORK:-$HOME/j9-work/sim}"
model="$SKY130A/libs.ref/sky130_sram_macros/verilog/sky130_sram_2kbyte_1rw1r_32x512_8.v"
[ -f "$model" ] || { echo "Modèle SRAM absent : $model (scripts/asic-setup.sh)" >&2; exit 1; }
rm -rf "$work"; mkdir -p "$work"; cd "$work"
cp "$img"/program[0-3].hex .
python3 -I "$root/scripts/fix-system-ram.py" "$sysv" system.v > /dev/null   # écarts T13 et CLINT
DEST="$work/src" GEN="$gen" bash "$root/scripts/asic-prep.sh" > /dev/null
cp "$root/hw/asic/sim/tb_bus.v" .
# copie du modèle sans l'impression de chaque accès (VERBOSE) ; ses avertissements de lecture et d'écriture
# simultanées à la même adresse restent, et le contrôle échoue s'il en paraît un
sed 's/parameter VERBOSE = 1 ;/parameter VERBOSE = 0 ;/' "$model" > sram_model.v
grep -q 'parameter VERBOSE = 0 ;' sram_model.v
vflags="--binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN
  -Wno-CASEINCOMPLETE --x-initial 0 -DSYNTHESIS -j ${JOBS:-2} --top-module tb"
# shellcheck disable=SC2086
verilator $vflags --x-assign 0 -Mdir ref -o sim tb_bus.v system.v "$gen/mkTop.v" "$gen/mkBramInst.v" \
  "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > ref.build.log 2>&1 || { tail -20 ref.build.log; exit 1; }
./ref/sim +cycles="$cycles" > ref.out
grep -E '^(RQ|CAR|FIN) ' ref.out > ref.log
echo "ref  : $(grep -c '^RQ ' ref.log) requêtes, $(grep -c '^CAR ' ref.log) caractères ; $(tail -1 ref.log)"
printf "message : "; awk '/^CAR / && n++ < 40 {printf "%c", strtonum("0x"$3)}' ref.log | tr '\n' ' '; echo
# Deux variantes du cœur ASIC : les « x » du modèle (sortie de la macro hors de sa fenêtre de validité)
# valent 0 puis 1 ; une lecture de la sortie au mauvais cycle donnerait un écart dans l'une des deux.
status=0
for xa in 0 1; do
  # shellcheck disable=SC2086
  verilator $vflags --x-assign $xa -Mdir "asic$xa" -o sim tb_bus.v system.v src/mkTop.v src/mkBramInst_sky130.v \
    src/FIFO2.v "$lib/SizedFIFO.v" sram_model.v > "asic$xa.build.log" 2>&1 || { tail -20 "asic$xa.build.log"; exit 1; }
  "./asic$xa/sim" +cycles="$cycles" > "asic$xa.out"
  grep -E '^(RQ|CAR|FIN) ' "asic$xa.out" > "asic$xa.log"
  warn=$(grep -c WARNING "asic$xa.out" || true)
  printf "asic (x=%s) : %s requêtes, %s caractères, %s avertissement(s) du modèle SRAM ; " "$xa" \
    "$(grep -c '^RQ ' "asic$xa.log")" "$(grep -c '^CAR ' "asic$xa.log")" "$warn"
  if cmp -s ref.log "asic$xa.log" && [ "$warn" = 0 ]; then echo "IDENTIQUE ($(sha256sum < "asic$xa.log" | cut -c1-16))"
  else echo "ÉCART"; diff ref.log "asic$xa.log" | awk 'NR <= 10' || true; status=1; fi
done
exit $status
