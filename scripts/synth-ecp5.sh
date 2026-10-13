#!/usr/bin/env bash
# J2 : synthèse du processeur régénéré (scripts/regen-verilog.sh) vers ECP5 avec Yosys.
# Sortie : hw/synth/out/ (ignoré par git) : netlist.v, mkTop.json, stat.txt.
# Le module de tête est mkTop (processeur + FIFO d'interface mémoire) ; le banc system.v
# (RAM, SPI, GPIO) n'en fait pas partie.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=../env/versions.env
source "$root/env/versions.env"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
lib="$BSC_HOME/lib/Verilog"
gen="$root/hw/rtl/generated"
out="$root/hw/synth/out"

[ -f "$gen/mkTop.v" ] || { echo "Verilog absent : lancer scripts/regen-verilog.sh" >&2; exit 1; }
mkdir -p "$out"; cd "$out"

yosys -q -l synth.log -p "
read_verilog -sv $gen/mkTop.v $gen/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v;
hierarchy -check -top mkTop;
synth_ecp5 -top mkTop -json mkTop.json -noflatten;
tee -o stat.txt stat;
write_verilog -noattr netlist.v" > /dev/null

{
  echo "Synthèse ECP5 le $(date -u +%Y-%m-%dT%H:%MZ), $(yosys -V)"
  ( cd "$gen" && sha256sum mkTop.v mkBramInst.v )
  sha256sum netlist.v
} > PROVENANCE.txt
grep -E "^=== design hierarchy|LUT4|TRELLIS_FF|TRELLIS_DPR16X4|DP16KD|CCU2C|L6MUX21|PFUMX|Number of cells" stat.txt | tail -9
