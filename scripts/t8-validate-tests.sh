#!/bin/bash
ulimit -c 0
# T8 : validation de traduction sur les programmes de test de tests/dump/ (toutes les formes entières RV32IM que CompCert émet,
# sauf Pbtbl) : pour chaque fonction, les mots du binaire lié, décodés par riscv-coq, sont l'expansion (T8Validate.expand) de
# l'Asm de CompCert dumpé (AST de `ccomp -sdump`, recoupé avec le texte .s), et chaque retournement d'un bit du code est refusé.
# Les données des programmes ne sont pas contrôlées (--no-data).  Les symboles externes sont fournis par tests/dump/stubs.s.
# Usage : scripts/t8-validate-tests.sh [racine-bedrock2] [niveau d'optimisation, défaut -O1]   (CCDIR, OUT)
set -e
set -o pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
B=${1:-$HOME/risc-v/deps/bedrock2}; O=${2:--O1}; CC=${CCDIR:-$HOME/compcert}; OUT=${OUT:-$HOME/t8-validate-tests}
rm -rf "$OUT"; mkdir -p "$OUT"; cd "$OUT"
cp "$root"/tests/dump/*.c "$root"/tests/dump/stubs.s "$root"/tests/dump/link.ld "$root"/proofs/compcert-bridge/T8*.v .
P=riscv64-unknown-elf; AS="$P-as -march=rv32im -mabi=ilp32"
flags=(-Q "$B/deps/coqutil/src/coqutil" coqutil -Q "$B/deps/riscv-coq/src/riscv" riscv
       -Q "$CC/lib" compcert.lib -Q "$CC/common" compcert.common -Q "$CC/riscV" compcert.riscV
       -Q "$CC/backend" compcert.backend -Q "$CC/flocq" Flocq -Q . t8)
rocq c "${flags[@]}" T8Validate.v > T8Validate.log 2>&1 || { grep -v "^Warning" T8Validate.log | head -30; exit 1; }
rocq c "${flags[@]}" T8Sim.v > T8Sim.log 2>&1 || { grep -v "^Warning" T8Sim.log | head -30; exit 1; }
rocq c "${flags[@]}" T8Link.v > T8Link.log 2>&1 || { grep -v "^Warning" T8Link.log | head -30; exit 1; }
$AS -o stubs.o stubs.s
for p in arith mem ctrl ll; do
  "$CC/ccomp" $O -S -fno-fpu -fno-pie -sdump -o $p.s $p.c
  $AS -o $p.o $p.s
  $P-ld -m elf32lriscv -T link.ld -o $p.elf $p.o stubs.o
  $P-objcopy -O binary $p.elf $p.bin
  python3 "$root/scripts/t8-asm-to-coq.py" T8$p $p.json $p.elf $p.bin T8Test_$p.v --s $p.s --no-data
  n=$(grep -c '^Theorem' T8Test_$p.v)
  (rocq c "${flags[@]}" T8Test_$p.v > T8Test_$p.log 2>&1) || { grep -v "^Warning" T8Test_$p.log | head -30; echo "ÉCHEC : $p" >&2; exit 1; }
  echo "$p $O : $n théorèmes compilés"
done
echo "T8 tests : validation de traduction OK sur arith, mem, ctrl, ll ($O)"
