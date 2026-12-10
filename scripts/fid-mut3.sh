#!/bin/bash
# T3, palier 17 : contre-épreuves sur les références imprimées depuis mk_mod (FID_SV=3, FidPrint3.v). Chaque mutant
# altère une affectation de sortie de la référence (garde niée, valeur écrite inversée) ; le miter doit la réfuter.
#   FID=<dossier de travail, défaut ~/fid-dev>   REF=<références, défaut $FID/ref3>
FID=${FID:-$HOME/fid-dev}; REF=${REF:-$FID/ref3}; ROOT=$(cd "$(dirname "$0")/.." && pwd)
bad=0
mut() {  # règle, expression sed, description
  local r=$1; local d=$FID/mut3_$r$4; rm -rf "$d"; mkdir -p "$d"
  sed "$2" "$REF/fid_$r.v" > "$d/fid_$r.v"
  if cmp -s "$REF/fid_$r.v" "$d/fid_$r.v"; then echo "== $r ($3) : MUTANT SANS EFFET"; bad=$((bad + 1)); return; fi
  local o; o=$(REF=$d OUTD=$d T=${T:-600} bash "$ROOT/scripts/fid-miter.sh" "$r" 2>&1 | grep -oE 'DONE \([A-Z]+|failed assertion [^ ]*' | tr '\n' ' ')
  echo "== $r ($3) : $o"
  case "$o" in *"DONE (FAIL"*|*"failed assertion"*) ;; *) bad=$((bad + 1));; esac   # un mutant doit être réfuté
}
for r in modifyPc execNm wbNm instFetchRs; do
  mut $r 's/^  assign guard = \(.*\);$/  assign guard = !(\1);/' "garde niée" _g
done
for r in execNm decodeNm repLd; do
  mut $r '0,/^  assign wv_\([A-Za-z0-9_]*\) = \(.*\);$/s//  assign wv_\1 = ~(\2);/' "première valeur écrite inversée" _w
done
echo "contre-épreuves : $bad mutant(s) non réfuté(s)"
[ "$bad" -eq 0 ]
