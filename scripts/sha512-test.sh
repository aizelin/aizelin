#!/bin/bash
# Etape 1 du demarrage securise (docs/secure-boot-cadrage.md §6) : verifieur SHA-512 compile par CompCert,
# teste sur l'interpreteur de scripts/image-emu.py (vecteurs FIPS 180-4, empreinte alteree, aleatoires).
# Usage : scripts/sha512-test.sh   (CCDIR = CompCert, OUT = sortie)
set -e
set -o pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CCDIR=${CCDIR:-$HOME/compcert}; OUT=${OUT:-$HOME/sha512-build}
P=riscv64-unknown-elf
mkdir -p "$OUT"; cp "$root"/sw/sha512/* "$OUT"/; cd "$OUT"
AS="$P-as -march=rv32im -mabi=ilp32"
$AS -o crt0.o crt0.s
"$CCDIR/ccomp" -O1 -S -fno-fpu -o sha512.s sha512.c
$AS -o sha512.o sha512.s
$P-ld -m elf32lriscv -T sha512.ld -o sha512.elf crt0.o sha512.o
$P-objcopy -O binary sha512.elf sha512.bin
$P-objdump -d sha512.elf > sha512.dis
g1=$(awk -f "$root/scripts/guard-fp-mn.awk" sha512.dis); g2=$(awk -f "$root/scripts/guard-fp-enc.awk" sha512.dis); if [ -n "$g1$g2" ]; then
  echo "instruction flottante" >&2; exit 1; fi
g3=$(awk -f "$root/scripts/guard-gptp.awk" sha512.dis); if [ -n "$g3" ]; then echo "gp ou tp utilise" >&2; exit 1; fi
echo "sha512.bin : $(stat -c %s sha512.bin) octets (code + constantes)"
$P-size -A sha512.elf | grep -E '^\.(text|rodata)'
python3 "$root/scripts/sha512-emu.py" "$OUT/sha512.elf" "$OUT/sha512.bin"
