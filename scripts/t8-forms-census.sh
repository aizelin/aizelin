#!/bin/bash
ulimit -c 0
# T8 : recensement des mnémoniques émis par CompCert (-O1 -fno-fpu) sur tests/t8/*.c, à comparer à la liste des formes couvertes
# par la simulation (docs/t8-compcert-riscv-coq-cadrage.md, « Formes d'instruction couvertes »).
# Usage : CCDIR=... scripts/t8-forms-census.sh [OUT]      (CCDIR = CompCert construit par setup-compcert.sh)
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CCDIR=${CCDIR:-$HOME/compcert}; OUT=${1:-${OUT:-$HOME/t8-forms}}
mkdir -p "$OUT"
for c in "$root"/tests/t8/*.c; do
  p=$(basename "$c" .c)
  "$CCDIR/ccomp" -O1 -S -fno-fpu -o "$OUT/$p.s" "$c"
done
COUVERT="mv addi add sub and or xor andi ori xori slt sltu slti sltiu slli srli srai sll srl sra lui lla beq bne blt bge bltu bgeu j call lbu sw"
grep -hE "^\s+[a-z]+" "$OUT"/*.s | awk '{print $1}' | grep -v '^\.' | sort | uniq -c | sort -rn | while read -r n m; do
  if echo " $COUVERT " | grep -q " $m "; then echo "$n $m (couvert)"; else echo "$n $m (NON couvert)"; fi
done
