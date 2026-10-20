#!/bin/bash
# Compile les programmes utilisateur de sw/user/ avec CompCert, assemble et lie avec les binutils
# RISC-V (rv32im / ilp32), vérifie qu'aucune instruction flottante n'apparaît.
# Usage : scripts/build-user.sh   (CCDIR = CompCert construit par setup-compcert.sh ; OUT = sortie)
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CCDIR=${CCDIR:-$HOME/compcert}; OUT=${OUT:-$HOME/user-build}
P=riscv64-unknown-elf
mkdir -p "$OUT"; cp "$root"/sw/user/* "$OUT"/; cd "$OUT"
AS="$P-as -march=rv32im -mabi=ilp32"
$AS -o sys.o sys.s; $AS -o crt0.o crt0.s
for p in producer consumer; do
  "$CCDIR/ccomp" -O1 -S -o $p.s $p.c
  $AS -o $p.o $p.s
  $P-ld -m elf32lriscv -T $p.ld -o $p.elf crt0.o $p.o sys.o
  $P-objcopy -O binary $p.elf $p.bin
  $P-objdump -d $p.elf > $p.dis
  if awk '$3 ~ /^f[a-z]+\./ {bad=1} END {exit !bad}' $p.dis; then echo "instruction flottante dans $p" >&2; exit 1; fi
  echo "$p : $(stat -c %s $p.bin) octets"
done
