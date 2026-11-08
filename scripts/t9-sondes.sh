#!/bin/bash
# T9 : sondes de la convention d'appel de CompCert (RISC-V 32 bits, entiers) comparée à celle de gcc en ilp32.
# Question du paragraphe T9 de docs/j6-programmes-utilisateur.md : « sur un programme avec plus de 8 arguments ou des
# structures, que fait CompCert ? ».  Chaque sonde compile un petit appel avec `ccomp -S -fno-fpu` et avec
# `riscv64-unknown-elf-gcc -march=rv32im -mabi=ilp32 -S`, normalise les noms de registres (x10 -> a0 …) et compare ce qui est
# chargé dans les registres d'arguments a0..a7 ; pour dix arguments entiers, vérifie aussi que les 9e et 10e sont rangés en
# 0(sp) et 4(sp).  Ce sont des OBSERVATIONS sur cette version de CompCert, rejouables ; elles ne démontrent rien.
# Usage : scripts/t9-sondes.sh   (CCDIR = CompCert, défaut ~/compcert)
set -e
CCDIR=${CCDIR:-$HOME/compcert}; P=riscv64-unknown-elf
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
echo "CompCert : $("$CCDIR/ccomp" -version 2>&1 | head -1)"; echo "gcc      : $($P-gcc --version | head -1)"

norm() {  # affiche « registre=valeur » pour chaque chargement d'une constante dans a0..a7
python3 - "$1" <<'PY'
import re, sys
abi = ["zero","ra","sp","gp","tp","t0","t1","t2","s0","s1"] + ["a%d" % i for i in range(8)] + ["s%d" % i for i in range(2, 12)] + ["t3","t4","t5","t6"]
loads = {}
for l in open(sys.argv[1]).read().splitlines():
    l = re.sub(r"\bx(\d+)\b", lambda m: abi[int(m.group(1))], l.strip())
    m = re.match(r"(?:li|addi)\s+(a[0-7]),\s*(?:zero,\s*)?(-?\d+)$", l)
    if m: loads[m.group(1)] = int(m.group(2))
print(" ".join("%s=%d" % (k, v) for k, v in sorted(loads.items())))
PY
}
stack_args() {  # $1 = .s : vrai si les rangements 0(sp) et 4(sp) (9e et 10e arguments) y figurent
  sed -E 's/\bx2\b/sp/g' "$1" | grep -Eq '^[[:space:]]*sw[[:space:]]+[^,]+,[[:space:]]*0\(sp\)' &&
  sed -E 's/\bx2\b/sp/g' "$1" | grep -Eq '^[[:space:]]*sw[[:space:]]+[^,]+,[[:space:]]*4\(sp\)'
}
rc=0
compare() {  # $1 nom, $2 source C, $3 attendu (a0..a7)
  printf '%s\n' "$2" > $1.c
  "$CCDIR/ccomp" -O1 -S -fno-fpu -o $1.cc.s $1.c
  $P-gcc -O1 -march=rv32im -mabi=ilp32 -S -o $1.gcc.s $1.c
  a=$(norm $1.cc.s); b=$(norm $1.gcc.s)
  echo "sonde $1 :"; echo "  CompCert : $a"; echo "  gcc ilp32: $b"
  if [ "$a" = "$b" ]; then echo "  -> identiques"; else echo "  -> DIFFÈRENT" >&2; rc=1; fi
  case "$a" in *"$3"*) ;; *) echo "  -> attendu '$3' absent" >&2; rc=1;; esac
}
compare dix_entiers 'extern int f(int,int,int,int,int,int,int,int,int,int);
int main(void){ return f(1,2,3,4,5,6,7,8,9,10); }' 'a0=1 a1=2 a2=3 a3=4 a4=5 a5=6 a6=7 a7=8'
for c in cc gcc; do
  if stack_args dix_entiers.$c.s; then echo "  pile ($c) : 9e et 10e arguments rangés en 0(sp) et 4(sp)"
  else echo "  pile ($c) : rangements 0(sp)/4(sp) ABSENTS" >&2; rc=1; fi
done
compare long_long 'extern int f(int, long long, int);
int main(void){ return f(1, 2LL, 3); }' 'a0=1 a1=2 a2=0 a3=3'

# Structures passées par valeur : CompCert les refuse par défaut ; avec -fstruct-passing il les passe par pointeur
# (la source de CompCert le marque « Wrong » pour RV32), donc autrement que gcc : hors périmètre des programmes utilisateur.
printf 'struct S { int a; int b; };\nextern void g(struct S);\nvoid f(struct S s) { g(s); }\n' > st.c
if "$CCDIR/ccomp" -O1 -S -fno-fpu -o st.s st.c > st.log 2>&1; then echo "sonde structure : ACCEPTÉE par défaut (inattendu)" >&2; rc=1
else echo "sonde structure : refusée par défaut (comme attendu) : $(head -1 st.log)"; fi
exit $rc
