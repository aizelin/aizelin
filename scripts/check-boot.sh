#!/bin/bash
# Réassemble sw/boot/boot.s et compare les mots machine à ceux de proofs/priv/KernelBoot.v (boot_words).
# Le lemme boot_encodes (Coq) montre que map encode boot_prog = boot_words ; ce script ferme l'autre
# côté : boot_words = sortie réelle de l'assembleur.  Sortie : OK ou la différence.
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
P=riscv64-unknown-elf
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
$P-as -march=rv32im_zicsr -mabi=ilp32 -o "$tmp/boot.o" "$root/sw/boot/boot.s"
$P-ld -m elf32lriscv -T "$root/sw/boot/boot.ld" -o "$tmp/boot.elf" "$tmp/boot.o"
$P-objcopy -O binary "$tmp/boot.elf" "$tmp/boot.bin"
od -An -v -t x4 -w4 "$tmp/boot.bin" | awk '{printf "0x%s\n", $1}' > "$tmp/asm.txt"
if [ "$1" = "--dump" ]; then cat "$tmp/asm.txt"; $P-objdump -d "$tmp/boot.elf" | tail -30; exit 0; fi
# mots de Coq : entre « Definition boot_words » et le « ]. » suivant
awk '/Definition boot_words/{f=1;next} f{print} f&&/\]\./{exit}' "$root/proofs/priv/KernelBoot.v" \
  | tr -d ' \n' | tr ';' '\n' | sed 's/\[//; s/\]\.//' > "$tmp/coq.txt"; echo >> "$tmp/coq.txt"
if diff -u "$tmp/coq.txt" "$tmp/asm.txt"; then echo "OK : boot_words = sortie de l'assembleur ($(wc -l < "$tmp/asm.txt") mots)"; else echo "DIFFÉRENCE"; exit 1; fi
