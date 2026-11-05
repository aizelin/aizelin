#!/usr/bin/env bash
# J9 : DRC de Magic par tuiles. Usage : TILES=<dossier des t_i_j.gds> OUT=<dossier> [CORE=100] [JOBS=2] bash run_tiles.sh [t_i_j ...]
# À lancer sous WSL après `source scripts/asic-env.sh`. Sans argument : toutes les tuiles du dossier.
set -u
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd)"
source "$root/scripts/asic-env.sh"
export SKY130A CORE="${CORE:-100}"
tiles="${TILES:?}"; out="${OUT:?}"; mkdir -p "$out"
list=("$@"); [ ${#list[@]} -eq 0 ] && list=($(cd "$tiles" && ls t_*.gds | sed 's/\.gds$//'))
one() {
  t="$1"; i=${t#t_}; i=${i%%_*}; j=${t##*_}
  [ -s "$OUT/$t.res" ] && return 0
  ll_run "export PDK_ROOT=\$(dirname $SKY130A) PDK=sky130A TILE_GDS=$TILES/$t.gds TILE_I=$i TILE_J=$j CORE=$CORE; ulimit -v 4000000; \
    magic -dnull -noconsole -rcfile $SKY130A/libs.tech/magic/sky130A.magicrc '$root/hw/asic/drc/magic_tile.tcl'" 2>&1 | grep -E '^(V |TILE )' > "$OUT/$t.tmp"
  mv "$OUT/$t.tmp" "$OUT/$t.res"
}
export -f one ll_run; export OUT="$out" TILES="$tiles" root NP LL_SRC
printf '%s\n' "${list[@]}" | xargs -P "${JOBS:-2}" -I{} bash -c 'one {}'
