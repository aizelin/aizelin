#!/bin/bash
# Auto-test des gardes de scripts/build-user.sh (T9) sur des lignes au format `objdump -d`, sans CompCert ni binutils RISC-V :
# garde par mnémonique, garde par encodage (scripts/guard-fp-enc.awk), garde gp/tp.  Chaque garde doit signaler toutes les
# lignes « mauvaises » et aucune ligne « bonne ».  Sortie 0 si tout est conforme.
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
tab=$'\t'
line() { printf '    %s:%s%s%s%s%s%s\n' "$1" "$tab" "$2" "$tab" "$3" "$tab" "$4"; }

# Lignes qui doivent être signalées (flottant), avec les mots de 32 bits réels.
{
  line 2000 00053507 fld    fa0,0\(a0\)
  line 2004 00a53027 fsd    fa0,0\(a0\)
  line 2008 00052507 flw    fa0,0\(a0\)
  line 200c 00a52027 fsw    fa0,0\(a0\)
  line 2010 02a57553 fadd.d fa0,fa0,fa0
  line 2014 00302573 frcsr  a0
  line 2018 002515f3 fsrm   a1,a0
} > "$T/fp_mnemo.txt"
# Mots flottants imprimés SANS mnémonique flottant (objet rv32im) : seule la garde par encodage les voit.
{
  line 2000 00053507 .word  0x00053507
  line 2004 00a53027 .word  0x00a53027
  line 2008 02a57553 .word  0x02a57553
  line 200c 00302573 csrrs  a0,fcsr,zero
  line 2010 002515f3 csrrw  a1,frm,a0
  line 2014 00152673 csrrs  a2,fflags,a0
} > "$T/fp_raw.txt"
# Lignes qui ne doivent PAS être signalées (entier, fence, en-têtes).
{
  printf 'producer.elf:     file format elf32-littleriscv\n\n\nDisassembly of section .text:\n\n00002000 <_start>:\n'
  line 2000 00001137 lui    sp,0x1
  line 2004 0ff0000f fence
  line 2008 0000100f fence.i
  line 200c 00000013 nop
  line 2010 00008067 ret
  line 2014 00a50533 add    a0,a0,a0
  line 2018 00000073 ecall
  line 201c 30529073 csrw   mtvec,t0
  line 2020 02b50533 mul    a0,a0,a1
  line 2024 00100893 li     a7,1
} > "$T/ok.txt"
# gp / tp
{ line 2000 00018513 mv a0,gp; line 2004 00020193 mv gp,tp; line 2008 00352023 sw gp,0\(a0\); } > "$T/gptp.txt"

mn() { awk '$1 ~ /^[0-9a-f]+:$/ && $3 ~ /^f/ && $3 !~ /^fence(\.i|\.tso)?$/ {print}' "$1"; }
en() { awk -f "$root/scripts/guard-fp-enc.awk" "$1"; }
gt() { awk '$1 ~ /^[0-9a-f]+:$/ && $4 ~ /(^|[,(])(gp|tp)([,)]|$)/ {print}' "$1"; }
n() { grep -c . || true; }
fail=0
chk() { # nom attendu obtenu
  if [ "$2" = "$3" ]; then echo "ok  : $1 ($3)"; else echo "FAUX: $1 : attendu $2, obtenu $3"; fail=1; fi
}
chk "mnémonique, flottants à mnémonique" 7 "$(mn "$T/fp_mnemo.txt" | n)"
chk "encodage, flottants à mnémonique"   7 "$(en "$T/fp_mnemo.txt" | n)"
chk "encodage, mots flottants bruts"     6 "$(en "$T/fp_raw.txt" | n)"
chk "mnémonique, mots bruts (limite connue : aucun, ni .word ni csrrs fcsr n'ont de mnémonique en f)" 0 "$(mn "$T/fp_raw.txt" | n)"
chk "mnémonique, code entier"            0 "$(mn "$T/ok.txt" | n)"
chk "encodage, code entier"              0 "$(en "$T/ok.txt" | n)"
chk "gp/tp, code qui les utilise"        3 "$(gt "$T/gptp.txt" | n)"
chk "gp/tp, code entier"                 0 "$(gt "$T/ok.txt" | n)"
[ $fail = 0 ] && echo "gardes de build-user.sh : conformes" || { echo "gardes de build-user.sh : NON conformes" >&2; exit 1; }
