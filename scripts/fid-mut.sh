#!/bin/bash
# T3 fidélité : contre-épreuves. Chaque mutant altère une référence calculée par Coq (fil de la référence changé par
# sed) ; le miter doit la réfuter. Sans mutant, les mêmes miters passent (scripts/fid-all.sh).
#   FID=<dossier de travail, défaut ~/fid-dev>
FID=${FID:-$HOME/fid-dev}; ROOT=$(cd "$(dirname "$0")/.." && pwd)
bad=0
mut() {  # règle, expression sed, description
  local r=$1; local d=$FID/mut_$r; rm -rf "$d"; mkdir -p "$d"
  sed "$2" "$FID/ref/fid_$r.v" > "$d/fid_$r.v"
  if cmp -s "$FID/ref/fid_$r.v" "$d/fid_$r.v"; then echo "== $r ($3) : MUTANT SANS EFFET"; bad=$((bad + 1)); return; fi
  local o; o=$(REF=$d OUTD=$d T=${T:-600} bash "$ROOT/scripts/fid-miter.sh" "$r" 2>&1 | grep -oE 'DONE \([A-Z]+|failed assertion [^ ]*' | tr '\n' ' ')
  echo "== $r ($3) : $o"
  case "$o" in *"DONE (FAIL"*|*"failed assertion"*) ;; *) bad=$((bad + 1));; esac   # un mutant doit être réfuté
}
mut wrongEpoch "s/wire t31 = 1.b0;/wire t31 = 1'b1;/" "sbFlags mal mis à jour"
mut irqSample "s/assign wv_mtip = nd0;/assign wv_mtip = !nd0;/" "valeur de mtip inversée"
mut instFetchRs "s/wire \[96:0\] t125 = {rvd_readVal_pgm,/wire [96:0] t125 = {32'h0,/" "mot lu de la mémoire programme perdu"
mut instFetchRq "s/assign we_readVal_pgm = .*/assign we_readVal_pgm = 1'b0;/" "readVal non marqué valide"
mut pgmInitRs "s/wire \[9:0\] t40 = 10'h1;/wire [9:0] t40 = 10'h2;/" "pas de pinitRsOfs faux"
mut pgmInitRsEnd "s/= c0_deq_rsToProc\[31:0\];/= ~c0_deq_rsToProc[31:0];/" "mot écrit dans la mémoire programme inversé"
mut pgmInitRq "s/wire \[9:0\] t20 = 10'h1;/wire [9:0] t20 = 10'h3;/" "pas de pinitRqOfs faux"
echo "contre-épreuves : $bad mutant(s) non réfuté(s)"
[ "$bad" -eq 0 ]
