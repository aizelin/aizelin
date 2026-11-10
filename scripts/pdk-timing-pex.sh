#!/usr/bin/env bash
# PDK : extrait, avec Magic (outil de LibreLane, ~/asic-tools), le SPICE AVEC capacités parasites du dessin de chaque
# cellule standard demandée (vue .mag du PDK) ; sert d'entrée à pdk-timing-check.py (`--spice <dossier>`).
# Usage : scripts/pdk-timing-pex.sh <dossier de sortie> <cellule sans préfixe> ...   (ex. nand2_2 xnor2_2)
# Capacités (cthresh 0 : toutes) ET résistances (extresist, rthresh 0) de Magic. Sans les résistances, le .lib paraît
# plus lent que le SPICE de 8 % (médiane) à 50 % (xnor2_2, front descendant) : mesuré le 2026-11-10, voir
# docs/pdk-temps.md ; le .lib a donc été caractérisé sur un dessin extrait avec résistances.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
. "$here/asic-env.sh"
out=$(realpath -m "$1"); shift
mkdir -p "$out"
P=$(echo "$PDK_ROOT"/ciel/sky130/versions/*/sky130B)
for c in "$@"; do
  n=sky130_fd_sc_hd__$c
  cat > "$out/$n.tcl" <<TCL
load $P/libs.ref/sky130_fd_sc_hd/mag/$n.mag
select top cell
extract do local
extract do resistance
extract all
ext2sim labels on
ext2sim
extresist tolerance 1
extresist all
ext2spice lvs
ext2spice cthresh 0
ext2spice rthresh 0
ext2spice extresist on
ext2spice -o $out/$n.spice
quit -noprompt
TCL
  ll_run "export PDK_ROOT=$(dirname "$P") PDK=sky130B; cd $out && magic -dnull -noconsole -rcfile $P/libs.tech/magic/sky130B.magicrc $n.tcl" > "$out/$n.log" 2>&1
  grep -q "^.subckt $n " "$out/$n.spice"
  echo "$n : $(grep -c '^C' "$out/$n.spice") capacités, $(grep -c '^R' "$out/$n.spice") résistances extraites"
done
