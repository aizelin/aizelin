#!/bin/bash
ulimit -c 0
# T8 : couverture du dumper de l'Asm (patches/compcert/0001-riscv-asmtojson.patch).
# Compile avec `ccomp -sdump` les programmes C de tests/dump/ et les deux programmes de sw/user/, à -O0, -O1 et -O2, avec et
# sans -fno-pie, et exige, pour chacun, que le JSON de l'AST (Asm après Asmexpand) et le texte .s de TargetPrinter.ml disent
# la même chose (scripts/t8-dump-check.py : mêmes instructions, registres, immédiats, symboles, décalages, tables de saut,
# étiquettes à renumérotation près) et qu'aucune instruction ne soit écrite « Unsupported ».
# Puis exige que l'union des constructeurs rencontrés contienne tests/dump/constructeurs-attendus.txt : tous les
# constructeurs entiers RV32IM de Asm.instruction que CompCert peut encore émettre après Asmexpand (les autres sont listés dans
# tests/dump/constructeurs-elimines.txt avec la raison).  Un constructeur attendu et absent est un trou de test.
# Prérequis : CompCert patché (scripts/setup-compcert.sh).  Usage : scripts/t8-dump-coverage.sh   (CCDIR, OUT)
set -e
set -o pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CCDIR=${CCDIR:-$HOME/compcert}; OUT=${OUT:-$HOME/t8-dump-coverage}
rm -rf "$OUT"; mkdir -p "$OUT"; cp "$root"/tests/dump/*.c "$root"/sw/user/*.c "$root"/sw/user/*.h "$OUT"/; cd "$OUT"
: > seen.txt
n=0
for src in $(cd "$root" && ls tests/dump/*.c sw/user/*.c | xargs -n1 basename); do
  p=${src%.c}
  for O in -O0 -O1 -O2; do
    for P in -fno-pie -fpie; do
      tag="$p$O$P"
      "$CCDIR/ccomp" $O -S -fno-fpu $P -sdump -o "$tag.s" "$src"
      mv "$p.json" "$tag.json"
      python3 "$root/scripts/t8-dump-check.py" "$tag.json" "$tag.s" --constructors seen.txt
      n=$((n+1))
    done
  done
done
sort -u seen.txt > seen.sorted
sort -u "$root/tests/dump/constructeurs-attendus.txt" > attendus.sorted
manque=$(comm -13 seen.sorted attendus.sorted)
if [ -n "$manque" ]; then echo "constructeurs attendus jamais rencontrés :" >&2; echo "$manque" >&2; exit 5; fi
inattendus=$(comm -23 seen.sorted attendus.sorted)
if [ -n "$inattendus" ]; then echo "constructeurs rencontrés mais non attendus (à classer dans tests/dump/) :" >&2; echo "$inattendus" >&2; exit 6; fi
echo "T8 dumper : $n compilations, AST et texte identiques ; $(wc -l < seen.sorted) constructeurs rencontrés, tous les $(wc -l < attendus.sorted) attendus couverts"
