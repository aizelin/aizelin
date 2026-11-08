#!/bin/bash
# T3, palier 19 : recoupe la spécification SystemVerilog de proofs/fid/FidSVText.v sur Yosys, sur les 24 références
# imprimées par FidPrint3 (FID_SV=3).  Pour chaque règle, VEC vecteurs d'entrées pseudo-aléatoires (zéro, tout à un, un
# seul bit, bits aléatoires) : sorties de la spécification extraite = sorties de « yosys eval » après
# « read_verilog -formal -sv » (la lecture des miters), bit à bit.
#   FID=<dossier où scripts/fid-gen.sh a compilé la chaîne, défaut ~/fid-dev>  VEC=<vecteurs par règle, défaut 16>
#   SEED=<graine, défaut 1>  OPAM=<clone dont env/versions.env donne le switch opam, défaut ~/risc-v-mf>
# Préalable : scripts/fid-gen.sh (FidSVText.vo et fid_gen.exe dans $FID).  Usage : scripts/fid-svsem-yosys.sh [règle…]
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FID=${FID:-$HOME/fid-dev}; OPAM=${OPAM:-$HOME/risc-v-mf}; VEC=${VEC:-16}; SEED=${SEED:-1}
export PATH=$HOME/formal-tools/inst/bin:$PATH
cd "$OPAM"; source env/versions.env; eval "$(opam env --switch="${OPAM_SWITCH}")"
W=$FID/svsem; mkdir -p "$W"; cd "$W"
tr -d '\r' < "$ROOT/verif/svsem/SVSemExtract.v" > SVSemExtract.v
tr -d '\r' < "$ROOT/verif/svsem/svsem_run.ml" > svsem_run.ml
rocq c -Q "$FID" fid SVSemExtract.v > extract.log 2>&1 || { cat extract.log; exit 1; }
ocamlfind ocamlopt -w -a -package str -linkpkg svsem.mli svsem.ml svsem_run.ml -o svsem_run.exe
[ -d "$FID/ref3" ] && [ "$(ls "$FID"/ref3/*.v 2>/dev/null | wc -l)" -ge 24 ] || {
  mkdir -p "$FID/ref3"; (cd "$FID"; ulimit -s unlimited; FID_SV=3 ./fid_gen.exe ref3 > /dev/null); }
yosys -V
ulimit -s unlimited
rules=("$@"); [ ${#rules[@]} -eq 0 ] && rules=($(ls "$FID"/ref3/fid_*.v | sed 's|.*/fid_||; s|\.v$||'))
bad=0
for r in "${rules[@]}"; do
  python3 "$ROOT/scripts/fid-svsem-yosys.py" ./svsem_run.exe "$FID/ref3/fid_$r.v" "$VEC" "$SEED" || bad=$((bad + 1))
done
echo "fid-svsem-yosys : ${#rules[@]} règles, $bad en échec"
[ "$bad" -eq 0 ]
