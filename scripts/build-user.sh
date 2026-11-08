#!/bin/bash
# Compile les programmes utilisateur de sw/user/ avec CompCert, assemble et lie avec les binutils
# RISC-V (rv32im / ilp32), puis contrôle l'interface avec le reste du système (T9, docs/j6-programmes-utilisateur.md) :
#  - aucune instruction flottante, par mnémonique ET par encodage (le processeur n'a pas F/D) ;
#  - gp (x3) et tp (x4) jamais lus ni écrits ;
#  - fanions ELF à 0 (aucune ABI flottante).
# CompCert est lancé avec -fno-fpu : par défaut (-ffpu) il copie les agrégats alignés sur 8 par fld/fsd, même en C entier ;
# l'assembleur en rv32im refuse alors le fichier, ce qui ne protège que par accident. Les binaires sont identiques avec et sans.
# Usage : scripts/build-user.sh   (CCDIR = CompCert construit par setup-compcert.sh ; OUT = sortie)
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CCDIR=${CCDIR:-$HOME/compcert}; OUT=${OUT:-$HOME/user-build}
P=riscv64-unknown-elf
mkdir -p "$OUT"; cp "$root"/sw/user/* "$OUT"/; cd "$OUT"
AS="$P-as -march=rv32im -mabi=ilp32"
$AS -o sys.o sys.s; $AS -o crt0.o crt0.s
for p in producer consumer; do
  "$CCDIR/ccomp" -O1 -S -fno-fpu -o $p.s $p.c
  $AS -o $p.o $p.s
  $P-ld -m elf32lriscv -T $p.ld -o $p.elf crt0.o $p.o sys.o
  $P-objcopy -O binary $p.elf $p.bin
  $P-objdump -d $p.elf > $p.dis
  # Lignes d'instruction : premier champ = adresse hexadécimale suivie de « : » (l'en-tête « file format » n'en est pas une).
  if awk '$1 ~ /^[0-9a-f]+:$/ && $3 ~ /^f/ && $3 !~ /^fence(\.i|\.tso)?$/ {bad=1} END {exit !bad}' $p.dis \
     || awk -f "$root/scripts/guard-fp-enc.awk" $p.dis | grep -q .; then
    echo "instruction flottante dans $p" >&2; exit 1
  fi
  if awk '$1 ~ /^[0-9a-f]+:$/ && $4 ~ /(^|[,(])(gp|tp)([,)]|$)/ {bad=1} END {exit !bad}' $p.dis; then
    echo "gp ou tp utilisé dans $p" >&2; exit 1
  fi
  if ! $P-readelf -h $p.elf | grep -Eq 'Flags: +0x0$'; then echo "fanions ELF non nuls dans $p" >&2; exit 1; fi
  echo "$p : $(stat -c %s $p.bin) octets"
done
