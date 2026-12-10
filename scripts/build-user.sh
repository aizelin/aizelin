#!/bin/bash
# Compile les programmes utilisateur de sw/user/ avec CompCert, assemble et lie avec les binutils
# RISC-V (rv32im / ilp32), puis contrôle l'interface avec le reste du système (T9, docs/j6-programmes-utilisateur.md) :
#  - aucune instruction flottante, par mnémonique ET par encodage (le processeur n'a pas F/D) ;
#  - gp (x3) et tp (x4) jamais lus ni écrits ;
#  - fanions ELF à 0 (aucune ABI flottante).
# CompCert est lancé avec -fno-fpu : par défaut (-ffpu) il copie les agrégats alignés sur 8 par fld/fsd, même en C entier ;
# l'assembleur en rv32im refuse alors le fichier, ce qui ne protège que par accident. Les binaires sont identiques avec et sans.
# Usage : scripts/build-user.sh   (CCDIR = CompCert construit par setup-compcert.sh ; OUT = sortie ;
#   PROGS = programmes C, défaut « producer consumer » ; X-relais.c se lie avec X.ld)
set -e
set -o pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CCDIR=${CCDIR:-$HOME/compcert}; OUT=${OUT:-$HOME/user-build}
P=riscv64-unknown-elf
mkdir -p "$OUT"; cp "$root"/sw/user/* "$OUT"/; cd "$OUT"
AS="$P-as -march=rv32im -mabi=ilp32"
$AS -o sys.o sys.s; $AS -o crt0.o crt0.s
for p in ${PROGS:-producer consumer}; do
  # -sdump : AST de l'Asm en JSON ($p.json, patch patches/compcert/0001-riscv-asmtojson.patch ; sans le patch, aucun fichier n'est écrit)
  "$CCDIR/ccomp" -O1 -S -fno-fpu -sdump -o $p.s $p.c
  $AS -o $p.o $p.s
  $P-ld -m elf32lriscv -T ${p%-relais}.ld -o $p.elf crt0.o $p.o sys.o
  $P-objcopy -O binary $p.elf $p.bin
  $P-objdump -d $p.elf > $p.dis
  # Gardes : les mêmes fichiers awk sont rejoués par scripts/test-guards-fp.sh (auto-test sans CompCert).
  g1=$(awk -f "$root/scripts/guard-fp-mn.awk" $p.dis); g2=$(awk -f "$root/scripts/guard-fp-enc.awk" $p.dis); if [ -n "$g1$g2" ]; then
    echo "instruction flottante dans $p" >&2; exit 1
  fi
  g3=$(awk -f "$root/scripts/guard-gptp.awk" $p.dis); if [ -n "$g3" ]; then
    echo "gp ou tp utilisé dans $p" >&2; exit 1
  fi
  fl=$($P-readelf -h $p.elf); if ! grep -Eq 'Flags: +0x0$' <<<"$fl"; then echo "fanions ELF non nuls dans $p" >&2; exit 1; fi
  echo "$p : $(stat -c %s $p.bin) octets"
done
