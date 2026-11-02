#!/usr/bin/env bash
# J9 : DRC KLayout du GDS du cœur avec le jeu de règles du PDK (sky130A_mr.drc), paramètres de l'étape
# KLayout.DRC de LibreLane. Dans le flux, cette étape échoue : le GDS a plusieurs cellules de tête
# (sous-cellules orphelines du GDS des macros SRAM), retirées ici d'une copie par hw/asic/drc/prune_tops.py.
# La DRC de Magic n'est pas faite : sur ce dessin (850 000 instances, dont 685 000 cellules de découplage),
# Magic dépasse 19 Go avant même de commencer la vérification (docs/j9-asic.md §7).
# Usage : RUN=<exécution LibreLane qui a produit le GDS> [OUT=<dossier>] bash scripts/asic-drc.sh
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=asic-env.sh
source "$root/scripts/asic-env.sh"
run="${RUN:?RUN : exécution LibreLane}"
gds=$(ls "$run"/*-magic-streamout/mkTop.gds | tail -1)
out="${OUT:-$run/../$(basename "$run")-drc}"
case "$out" in /mnt/*) echo "OUT sous /mnt : refusé" >&2; exit 1;; esac
rm -rf "$out"; mkdir -p "$out"
deck="$SKY130A/libs.tech/klayout/drc/sky130A_mr.drc"
echo "GDS : $gds ($(sha256sum < "$gds" | cut -c1-16))"
ll_run "klayout -b -r '$root/hw/asic/drc/prune_tops.py' -rd input='$gds' -rd output='$out/mkTop.gds' -rd topcell=mkTop" \
  | grep "cellules de tête"
ll_run "klayout -b -zz -r '$deck' -rd input='$out/mkTop.gds' -rd topcell=mkTop -rd report='$out/drc.klayout.lyrdb' \
  -rd feol=1 -rd beol=1 -rd floating_metal=0 -rd offgrid=1 -rd seal=1 -rd threads=${ASIC_JOBS:-3}" > "$out/drc.log" 2>&1
python3 -I - "$out/drc.klayout.lyrdb" <<'PY'
import sys
import xml.etree.ElementTree as ET
from collections import Counter
items = ET.parse(sys.argv[1]).getroot().find("items")
cats = Counter(i.findtext("category").strip("'") for i in (items if items is not None else []))
print(f"violations DRC KLayout = {sum(cats.values())}")
for c, n in cats.most_common(15):
    print(f"  {c} : {n}")
PY
