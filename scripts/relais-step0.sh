#!/bin/bash
# Variante relais (N = 3), étape 0 : sans preuve.  Compile le consommateur actuel et consumer-relais.c (CompCert),
# assemble sw/user/relay.s, construit l'image (mk-image.py --relais à partir de proofs/kernel/KImageWords.v),
# puis contrôles A-D et R sur l'interpréteur (nproc-check.py --relais) et sortie sur le RTL (nproc-sim.sh).
# Variables : CCDIR, OUT (défaut ~/relais-step0), CLONE et GEN de nproc-sim.sh, CYCLES, SIM=0 pour sauter Verilator.
set -e
set -o pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OUT=${OUT:-$HOME/relais-step0}; mkdir -p "$OUT/img"
P=riscv64-unknown-elf; AS="$P-as -march=rv32im -mabi=ilp32"
OUT=$OUT/user PROGS="consumer consumer-relais" bash "$root/scripts/build-user.sh" > "$OUT/user.log"
cd "$OUT/user"
$AS -o relay.o relay.s && $P-ld -m elf32lriscv -T idle.ld -o relay.elf relay.o && $P-objcopy -O binary relay.elf relay.bin
$P-objdump -d relay.elf > relay.dis
cmp -s <($P-objdump -d consumer.elf | sed 1,3d) <($P-objdump -d consumer-relais.elf | sed 1,3d) \
  && { echo "consumer-relais identique au consommateur ?" >&2; exit 1; } || true
diff <($P-objdump -d consumer.elf | sed 1,3d) <($P-objdump -d consumer-relais.elf | sed 1,3d) > consumer.diff || true
python3 "$root/scripts/mk-image.py" --relais "$root/proofs/kernel/KImageWords.v" consumer.bin relay.bin consumer-relais.bin "$OUT/img"
python3 "$root/scripts/nproc-check.py" --relais --instrs "${INSTRS:-600000}" "$OUT/img" | tee "$OUT/check.log"
if [ "${SIM:-1}" = 1 ]; then OUT=$OUT/sim bash "$root/scripts/nproc-sim.sh" "$OUT/img" "${CYCLES:-3000000}" > "$OUT/sim.log" 2>&1; tail -c 300 "$OUT/sim.log"; fi
