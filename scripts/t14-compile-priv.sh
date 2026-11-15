#!/bin/bash
# Compile hors build complet des fichiers de proofs/priv (T14) dans un dossier de travail, contre un arbre bedrock2
# dont le dossier processor est construit.  Usage : scripts/t14-compile-priv.sh FICHIER... (sans .v)
# Variables : BED (défaut ~/final-main3/deps/bedrock2), W (défaut ~/t14p).  Les .vo produits sont vus comme `processor.X`.
set -e
BED=${BED:-$HOME/final-main3/deps/bedrock2}
W=${W:-$HOME/t14p}
SRC=$(cd "$(dirname "$0")/.." && pwd)/proofs/priv
eval "$(opam env --switch=riscv-verified)"
mkdir -p "$W"
flags="-Q $BED/deps/coqutil/src/coqutil coqutil -Q $BED/deps/riscv-coq/src/riscv riscv -Q $BED/bedrock2/src/bedrock2 bedrock2 -Q $BED/compiler/src/compiler compiler -Q $BED/processor/src/processor processor -Q $BED/deps/kami/Kami Kami -Q $W processor"
cd "$W"
for f in "$@"; do
  cp "$SRC/$f.v" "$W/$f.v"
  echo "== $f"; eval /usr/bin/time -f "%es_%MKB" rocq c $flags $f.v 2>&1 | grep -v "^Warning\|deprecated\|^\[\|^$\|tolerat\|higher level\|level at\|custom:" || true
  test -f $f.vo
done
