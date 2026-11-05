#!/usr/bin/env bash
# J9 : LVS de KLayout (jeu de règles sky130.lvs du PDK) du cœur routé, sans passer par Magic (dont l'extraction dépasse la
# mémoire de la machine sur ce dessin : docs/j9-asic.md §7). Le schéma est la netlist routée `final/pnl/mkTop.pnl.v` de
# LibreLane convertie en SPICE par hw/asic/lvs/verilog2spice.py ; le dessin est le GDS élagué des cellules orphelines
# (hw/asic/drc/prune_tops.py, comme pour asic-drc.sh) ; les macros SRAM sont des boîtes noires (hw/asic/lvs/sky130_macro.lvs).
# Usage : RUN=<exécution LibreLane qui a produit le GDS> [OUT=<dossier>] [MODE=deep|flat] bash scripts/asic-lvs.sh
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=asic-env.sh
source "$root/scripts/asic-env.sh"
run="${RUN:?RUN : exécution LibreLane}"
out="${OUT:-$run/../$(basename "$run")-lvs}"
case "$out" in /mnt/*) echo "OUT sous /mnt : refusé" >&2; exit 1;; esac
rm -rf "$out"; mkdir -p "$out"
gds=$(ls "$run"/*-magic-streamout/mkTop.gds | tail -1)
pnl="$run/final/pnl/mkTop.pnl.v"
macro="sky130_sram_2kbyte_1rw1r_32x512_8"
echo "GDS : $gds ($(sha256sum < "$gds" | cut -c1-16)) ; netlist : $pnl ($(sha256sum < "$pnl" | cut -c1-16))"
ll_run "klayout -b -r '$root/hw/asic/drc/prune_tops.py' -rd input='$gds' -rd output='$out/mkTop.gds' -rd topcell=mkTop" | grep "cellules de tête"
python3 -I "$root/hw/asic/lvs/verilog2spice.py" "$pnl" "$SKY130A/libs.ref/sky130_fd_sc_hd/spice/sky130_fd_sc_hd.spice" \
  "$SKY130A/libs.ref/sky130_sram_macros/spice/$macro.spice" "$out/mkTop.spice"
if [ -n "${NOFILL:-}" ]; then
  # variante allégée : sans les cellules de découplage et de remplissage, à constante et diodes d'antenne, ni `or4b_2` (dont les
  # transistors P ne s'extraient pas du dessin), dans le dessin et le schéma ; le caisson N des cellules retirées est conservé
  # (hw/asic/lvs/drop_fill.py)
  ll_run "klayout -b -r '$root/hw/asic/lvs/drop_fill.py' -rd input='$out/mkTop.gds' -rd output='$out/mkTop_nofill.gds' -rd topcell=mkTop \
    -rd extra=sky130_fd_sc_hd__or4b_2"
  mv "$out/mkTop_nofill.gds" "$out/mkTop.gds"
  grep -v -E ' sky130_fd_sc_hd__((decap_|fill_|conb_|diode_)[0-9a-z_]*|or4b_2)$' "$out/mkTop.spice" > "$out/mkTop_nofill.spice"
  mv "$out/mkTop_nofill.spice" "$out/mkTop.spice"
fi
ll_run "klayout -b -r '$root/hw/asic/lvs/sky130_macro.lvs' -rd deck='$SKY130A/libs.tech/klayout/lvs/sky130.lvs' -rd blank='$macro' \
  -rd input='$out/mkTop.gds' -rd top_cell=mkTop -rd schematic='$out/mkTop.spice' -rd report='$out/mkTop.lvsdb' \
  -rd target_netlist='$out/mkTop_extracted.cir' -rd thr=${ASIC_JOBS:-3} -rd run_mode=${MODE:-deep} -rd spice_net_names=true \
  -rd spice_comments=false -rd scale=true -rd convert_subckts=true -rd verbose=false -rd schematic_simplify=true -rd net_only=false \
  -rd top_lvl_pins=false -rd combine=false -rd purge=false -rd purge_nets=false" > "$out/lvs.log" 2>&1 && rc=0 || rc=$?
tail -5 "$out/lvs.log"
echo "LVS KLayout : code de sortie $rc (0 = les netlists correspondent)"
exit $rc
