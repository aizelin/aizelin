#!/bin/bash
# T9 : pour les deux programmes utilisateur, le code engendré par CompCert est le même sous l'ABI entière (ilp32, ce que
# build-user.sh utilise) et sous l'ABI flottante dure (ilp32d, ce que CompCert suppose par défaut) : on réassemble les mêmes
# fichiers .s en rv32imafd / ilp32d, on relie avec les mêmes scripts d'édition de liens et on compare les binaires octet à octet.
# Cela ne dit rien des programmes qui utiliseraient des flottants ou des structures (hors périmètre : interdits par
# build-user.sh).  Prérequis : scripts/build-user.sh déjà lancé.  Usage : scripts/check-abi-ident.sh   (UB = dossier de build)
set -e
UB=${UB:-$HOME/user-build}
P=riscv64-unknown-elf
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cp "$UB"/*.s "$UB"/*.ld "$T"/; cd "$T"
AS="$P-as -march=rv32imafd -mabi=ilp32d"
$AS -o sys.o sys.s; $AS -o crt0.o crt0.s
rc=0
for p in producer consumer; do
  $AS -o $p.o $p.s
  $P-ld -m elf32lriscv -T $p.ld -o $p.elf crt0.o $p.o sys.o
  $P-objcopy -O binary $p.elf $p.bin
  if cmp -s $p.bin "$UB/$p.bin"; then echo "$p : identique en ilp32 et en ilp32d ($(stat -c %s $p.bin) octets)"
  else echo "$p : DIFFÈRE entre ilp32 et ilp32d" >&2; rc=1; fi
done
exit $rc
