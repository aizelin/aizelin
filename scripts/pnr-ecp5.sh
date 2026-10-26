#!/usr/bin/env bash
# J2 : synthèse du SYSTÈME (banc system.v : RAM, SPI, GPIO + processeur régénéré) puis
# placement-routage avec nextpnr-ecp5, avec le même dispositif et les mêmes contraintes que
# l'intégration de bedrock2 (LFE5UM5G-85F, boîtier CABGA381, carte d'évaluation ECP5).
# Usage : scripts/pnr-ecp5.sh [fréquence_MHz]   (défaut 35, comme bedrock2)
# Sortie : hw/fpga/out/ (ignoré par git). Ne produit pas de flux binaire (pas de matériel ici).
set -euo pipefail

freq="${1:-35}"
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
lib="$BSC_HOME/lib/Verilog"
gen="$root/hw/rtl/generated"
integ="$root/deps/bedrock2/processor/integration"
out="$root/hw/fpga/out"

[ -f "$gen/mkTop.v" ] || { echo "Verilog absent : lancer scripts/regen-verilog.sh" >&2; exit 1; }
( cd "$integ" && make program0.hex program1.hex program2.hex program3.hex > /dev/null )
rm -rf "$out"; mkdir -p "$out"; cd "$out"
# RAM de system.v conforme à Kami pour les écritures partielles non alignées (T13 : patch bedrock2 0008 ;
# fix-system-ram.py ajoute le CLINT et corrige encore un system.v d'origine)
python3 "$root/scripts/fix-system-ram.py" "$integ"/system.v system.v > /dev/null
cp "$integ"/ecp5evn.lpf "$integ"/program?.hex .

yosys -q -l synth.log -p "read_verilog -sv system.v $gen/mkTop.v $gen/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v; \
synth_ecp5 -top system -json system.json" > /dev/null 2>&1

nextpnr-ecp5 --json system.json --textcfg system.out.config --um5g-85k --package CABGA381 \
  --lpf ecp5evn.lpf --freq "$freq" --seed 1 > pnr.log 2>&1 || true
grep -E "Max frequency|Device utilisation|TRELLIS_FF|LUT4|DP16KD|ERROR|Critical path|slack" pnr.log | tail -14
grep -q "Max frequency" pnr.log || { echo "Placement-routage non terminé : voir $out/pnr.log" >&2; exit 1; }
