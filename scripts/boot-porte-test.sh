#!/bin/bash
# Image de boot de test avec porte (docs/secure-boot-cadrage.md §8) : verifieur SHA-512 (CompCert, -DGATE) + charge de test,
# valide puis falsifiee, sur l'interpreteur de image-emu.py. Usage : scripts/boot-porte-test.sh  (CCDIR, OUT)
set -e
set -o pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CCDIR=${CCDIR:-$HOME/compcert}; OUT=${OUT:-$HOME/boot-porte-build}
P=riscv64-unknown-elf
mkdir -p "$OUT"; cp "$root"/sw/sha512/* "$root"/sw/boot-porte/* "$OUT"/; cd "$OUT"
AS="$P-as -march=rv32im -mabi=ilp32"
$AS -o crt0.o crt0.s
"$CCDIR/ccomp" -O1 -S -fno-fpu -DGATE -o sha512.s sha512.c
$AS -o sha512.o sha512.s
$P-ld -m elf32lriscv -T sha512.ld -o sha512.elf crt0.o sha512.o
$P-objcopy -O binary sha512.elf sha512.bin
$P-objdump -d sha512.elf > sha512.dis
g1=$(awk -f "$root/scripts/guard-fp-mn.awk" sha512.dis); g2=$(awk -f "$root/scripts/guard-fp-enc.awk" sha512.dis); if [ -n "$g1$g2" ]; then echo "instruction flottante" >&2; exit 1; fi
g3=$(awk -f "$root/scripts/guard-gptp.awk" sha512.dis); if [ -n "$g3" ]; then echo "gp ou tp utilise" >&2; exit 1; fi
$AS -o payload.o payload.s
$P-ld -m elf32lriscv -T payload.ld -o payload.elf payload.o
$P-objcopy -O binary payload.elf payload.bin
echo "verifieur : $(stat -c %s sha512.bin) octets ; charge : $(stat -c %s payload.bin) octets"
python3 "$root/scripts/boot-porte-emu.py" sha512.elf sha512.bin payload.bin
# Images pour le RTL (Verilator) : $OUT/hex/valide et $OUT/hex/falsifiee, simulees par scripts/nproc-sim.sh
python3 "$root/scripts/boot-porte-emu.py" sha512.elf sha512.bin payload.bin "$OUT/hex"
