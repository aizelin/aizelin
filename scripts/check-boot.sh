#!/bin/bash
# Réassemble sw/boot/boot.s et compare les mots machine à ceux de proofs/priv/KernelBoot.v (boot_words : tête de
# 22 mots à l'adresse 0 ; boot_stub_words : bloc final de 4 mots à 0xd8).
# Le lemme boot_encodes (Coq) montre que map encode boot_prog = boot_words (de même boot_stub_encodes) ; ce script ferme
# l'autre côté : boot_words = sortie réelle de l'assembleur.  Sortie : OK ou la différence.
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
P=riscv64-unknown-elf
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
$P-as -march=rv32im_zicsr -mabi=ilp32 -o "$tmp/boot.o" "$root/sw/boot/boot.s"
$P-ld -m elf32lriscv -T "$root/sw/boot/boot.ld" -o "$tmp/boot.elf" "$tmp/boot.o"
$P-objcopy -O binary -j .text "$tmp/boot.elf" "$tmp/boot.bin"
$P-objcopy -O binary -j .text2 "$tmp/boot.elf" "$tmp/boot2.bin"
od -An -v -t x4 -w4 "$tmp/boot.bin" | awk '{printf "0x%s\n", $1}' > "$tmp/asm.txt"
od -An -v -t x4 -w4 "$tmp/boot2.bin" | awk '{printf "0x%s\n", $1}' > "$tmp/asm2.txt"
if [ "$1" = "--dump" ]; then cat "$tmp/asm.txt" "$tmp/asm2.txt"; $P-objdump -d "$tmp/boot.elf" | tail -30; exit 0; fi
# mots de Coq : entre « Definition NOM » et le « ]. » suivant
mots() { awk -v n="Definition $1 " 'index($0,n){f=1;next} f{print} f&&/\]\./{exit}' "$root/proofs/priv/KernelBoot.v" \
  | tr -d ' \n' | tr ';' '\n' | sed 's/\[//; s/\]\.//'; echo; }
mots boot_words > "$tmp/coq.txt"; mots boot_stub_words > "$tmp/coq2.txt"
ok=1
diff -u "$tmp/coq.txt" "$tmp/asm.txt" || ok=0
diff -u "$tmp/coq2.txt" "$tmp/asm2.txt" || ok=0
if [ $ok = 1 ]; then echo "OK : boot_words = sortie de l'assembleur ($(wc -l < "$tmp/asm.txt") mots) et boot_stub_words ($(wc -l < "$tmp/asm2.txt") mots)"; else echo "DIFFÉRENCE"; exit 1; fi
