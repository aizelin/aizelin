#!/bin/bash
# Compile hors build complet les fichiers du lot 3a (borne de coût source) dans un dossier de travail.
# Usage : scripts/t14-compile-cost.sh FICHIER... (sans .v) ; variables : BED (arbre bedrock2 construit,
# défaut ~/final-main3/deps/bedrock2), KB (dossier avec les .vo AbsKernel, KArr ... , défaut ~/final-main3-kb), W (dossier de travail, défaut ~/t14a).
set -e
BED=${BED:-$HOME/final-main3/deps/bedrock2}
KB=${KB:-$HOME/final-main3-kb}
W=${W:-$HOME/t14a}
SRC=$(cd "$(dirname "$0")/.." && pwd)/proofs/kernel
source "$HOME/final-main3/env/versions.env" 2>/dev/null || true
eval "$(opam env --switch=riscv-verified)"
mkdir -p "$W"
for dep in AbsKernel KArr; do cp -n "$KB/$dep.vo" "$KB/$dep.glob" "$W"/ 2>/dev/null || true; cp "$KB/$dep.v" "$W"/; done
flags="-Q $BED/deps/coqutil/src/coqutil coqutil -Q $BED/deps/riscv-coq/src/riscv riscv -Q $BED/bedrock2/src/bedrock2 bedrock2 -Q $BED/bedrock2/src/bedrock2Examples bedrock2Examples -Q $BED/compiler/src/compiler compiler -Q $BED/LiveVerif/src/LiveVerif LiveVerif -Q $BED/processor/src/processor processor -Q $BED/deps/kami/Kami Kami -Q $W '' -Q ${WP:-$HOME/t14p} processor"
cd "$W"
for f in "$@"; do
  cp "$SRC/$f.v" "$W/$f.v"
  echo "== $f"; eval /usr/bin/time -f "%es_%MKB" rocq c $flags $f.v 2>&1 | grep -v "^Warning\|deprecated\|^\[\|^$\|tolerat\|higher level\|level at\|custom:" || true
  test -f $f.vo
done
