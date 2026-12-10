#!/bin/bash
# Validateur de traduction pour sw/user : contrôle, avec le décodeur de riscv-coq, que les binaires
# produits (producer.bin, consumer.bin) contiennent exactement les instructions des .s (CompCert pour
# les .c, écrits à la main pour sys.s et crt0.s).  Prérequis : scripts/build-user.sh déjà lancé.
# Usage : scripts/validate-user.sh [racine-bedrock2]   (défaut ~/risc-v/deps/bedrock2, sous WSL)
set -e
set -o pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$root/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
B=${1:-$HOME/risc-v/deps/bedrock2}
OUT=${OUT:-$HOME/user-build}
V=$OUT/validate; mkdir -p "$V"; cp "$root"/proofs/user/Validate.v "$V"/
cd "$V"
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q . ''"
filt() { grep -v -e '^Warning' -e deprecated -e '^\[' -e Abbrev || true; }
eval rocq c $flags Validate.v 2>&1 | filt
for p in producer:0x2000 consumer:0x3000; do
  n=${p%%:*}; base=${p##*:}
  riscv64-unknown-elf-nm "$OUT/$n.elf" > "$n.nm"
  python3 "$root/scripts/mk-validate-data.py" "$n" "$base" "$OUT/$n.bin" "$n.nm" \
     "crt0:_start:$OUT/crt0.s" "prog:main:$OUT/$n.s" "sys:sys_send:$OUT/sys.s" > "${n}Data.v"
  eval rocq c $flags "${n}Data.v" 2>&1 | filt
  test -f "${n}Data.vo" || { echo "ÉCHEC : ${n}Data.vo absent" >&2; exit 1; }
  echo "$n : validé (crt0, programme, appels système)"
done

# Contrôle de non-trivialité : un binaire falsifié (un octet d'une instruction de main) doit être refusé.
cp "$OUT/producer.bin" bad.bin
printf '\x01' | dd of=bad.bin bs=1 seek=$((0x18+0x14+2)) conv=notrunc 2>/dev/null
python3 "$root/scripts/mk-validate-data.py" bad 0x2000 bad.bin producer.nm "prog:main:$OUT/producer.s" > badData.v
if eval rocq c $flags badData.v >/dev/null 2>&1; then echo "ERREUR : le binaire falsifié a été accepté" >&2; exit 1; fi
echo "binaire falsifié : refusé (comme attendu)"
