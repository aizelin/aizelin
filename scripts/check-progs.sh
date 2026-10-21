#!/bin/bash
# Compare les mots machine de proofs/priv/KernelProgs.v (prod_words, cons_words) au binaire produit par
# scripts/build-user.sh (par défaut ~/user-build).  Le lemme prod_encodes / cons_encodes relie ces mots aux
# instructions Coq ; ce script les relie au binaire réel.
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
UB=${UB:-$HOME/user-build}
for p in prod:producer cons:consumer; do
  v=${p%%:*}; f=${p##*:}
  awk -v n="${v}_words" '$0 ~ "Definition " n {f=1;next} f{print} f&&/\]\./{exit}' "$root/proofs/priv/KernelProgs.v" \
    | tr -d ' \n' | tr ';' '\n' | sed 's/\[//; s/\]\.//' > /tmp/coq_$v.txt; echo >> /tmp/coq_$v.txt
  nw=$(grep -c . /tmp/coq_$v.txt)
  od -An -v -t x4 -w4 "$UB/$f.bin" | awk '{printf "0x%s\n", $1}' | head -$nw > /tmp/bin_$v.txt
  if diff -q <(grep . /tmp/coq_$v.txt) /tmp/bin_$v.txt >/dev/null; then echo "OK : $v ($nw mots)"; else echo "DIFFÉRENCE ($v)"; diff <(grep . /tmp/coq_$v.txt) /tmp/bin_$v.txt; exit 1; fi
done
