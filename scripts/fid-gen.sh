#!/bin/bash
# T3 fidélité (docs/t3-fidelite-cadrage.md) : compile proofs/fid/*.v et écrit une référence SystemVerilog par règle du
# processeur de Kami aplati, $FID/ref/fid_<règle>.v.
#   FID=<dossier de travail, défaut ~/fid-dev>   R=<clone construit de bedrock2, défaut ~/risc-v-fresh17>
#   OPAM=<clone dont env/versions.env donne le switch opam, défaut ~/risc-v-mf>
# Usage : scripts/fid-gen.sh [--coq-seul | --controle | --retraits]   (--retraits : + FidARwb et FidComposeWb)
set -e
set -o pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FID=${FID:-$HOME/fid-dev}; R=${R:-$HOME/risc-v-fresh17}; OPAM=${OPAM:-$HOME/risc-v-mf}
B=$R/deps/bedrock2
mkdir -p "$FID"; for f in "$ROOT"/proofs/fid/*.v "$ROOT"/proofs/fid/*.ml; do tr -d '\r' < "$f" > "$FID/$(basename "$f")"; done
cd "$OPAM"; source env/versions.env; eval "$(opam env --switch="${OPAM_SWITCH}")"; cd "$FID"
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q . fid"
for f in FidSym FidSound FidPrint FidRun FidAR FidKind FidConv FidRho FidGlue FidGlueWb FidIrq FidARN FidConvN FidExN FidGlueN FidSV FidSVK FidSVV FidSVU FidSVUp FidSVA FidSVTree FidFlat FidMerge FidMergeN FidNames FidPrint2 FidNamesCheck FidMod FidModAll FidFresh FidFreshAll FidPrint3 FidCompose FidComposeN FidArgs FidComposeA FidComposeI FidArgsN FidComposeAN FidRead FidReadTable FidReadPrint FidReadDecl FidReadLine FidReadProg FidSVText FidSVCheck FidSVRun FidSVFinal FidExtract; do
  /usr/bin/time -f "$f %e s %M ko" rocq c $flags $f.v > "$f.log" 2>&1 || { grep -n -B2 -A12 "^Error" "$f.log" | head -60; exit 1; }
  tail -1 "$f.log"
done
# Palier 18 : les théorèmes de l'afficheur ne dépendent d'aucun axiome (Print Assumptions en fin de fichier), sauf mod_line
# (FidReadProg) qui hérite de eq_rect_eq par mk_mod, déjà présent dans la chaîne. Palier 19 : expect_sound et validate_sound
# (FidSVCheck) non plus.
for f in FidReadTable FidReadDecl FidReadLine FidReadProg FidSVCheck; do
  ok="^$"; [ "$f" = FidReadProg ] && ok="^Eqdep.Eq_rect_eq.eq_rect_eq :"
  if [ -n "$(grep -E "^[A-Za-z_.0-9']+ :" "$f.log" | grep -Ev "$ok" || true)" ]; then
    echo "axiome inattendu dans $f :"; grep -A6 "^Axioms:" "$f.log"; exit 1; fi
  grep -q "Closed under the global context" "$f.log" || { echo "$f : pas de « Closed under the global context »"; exit 1; }
done
[ "$1" = "--coq-seul" ] && exit 0
# Paliers 15-16 : AR des deux retraits (FidARwb, ~80 min, 8 Go) et leur composition (FidComposeWb), hors du défaut.
if [ "$1" = "--retraits" ]; then
  for f in FidARwb FidComposeWb; do
    /usr/bin/time -f "$f %e s %M ko" rocq c $flags $f.v > "$f.log" 2>&1 || { grep -n -B2 -A12 "^Error" "$f.log" | head -60; exit 1; }
    tail -1 "$f.log"
  done
  exit 0
fi
ocamlfind ocamlopt -w -a -package str,unix -linkpkg fid_gen.mli fid_gen.ml fid_main.ml -o fid_gen.exe
# Palier 9 : contrôle de Hkind et fresh (rule_ok, FidFresh.v) sur le code extrait ; échoue si une règle est refusée.
# Palier 18 : et contrôle que les lignes de fils de chaque règle sont lisibles (check_prog, FidReadProg.v).
if [ "$1" = "--controle" ]; then ulimit -s unlimited; FID_CHECK=1 ./fid_gen.exe; exit $?; fi
REF=${REF:-ref}; ulimit -s unlimited; mkdir -p $REF; rm -f $REF/*.v
/usr/bin/time -f "gen %e s %M ko" ./fid_gen.exe $REF | tr '\n' ' '; echo
wc -l $REF/*.v | tail -1; grep -l "NON PRIS" $REF/*.v || true
