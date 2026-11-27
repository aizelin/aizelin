#!/bin/bash
# Latence d'interruption (docs/latence-irq-cadrage.md §6) : sur le banc du Lab (verif/lab/tb_lab.v, +mtimecmp) et le
# programme PROG (défaut async-u : mode U sous PMP), le fil du timer se lève au cycle N, pour chaque N d'un ou plusieurs
# tours de boucle ; relève le délai entre N et le retrait du premier mot du gestionnaire qui est l'interruption (celui
# dont la lecture de mcause rend le bit 31), puis l'histogramme par classe de l'instruction en cours (scripts/irq-latence.py).
# Sans contrôle contre la spécification (c'est le travail de scripts/irq-async.sh).
# Variables : CLONE (arbre où se trouve bedrock2 construit, défaut ~/risc-v-fresh14), GEN (Verilog engendré, défaut
# verif/formal/gen du dépôt), PROG, OUT (défaut ~/irq-latence), FROM/TO/STEP (défaut : tours 2 à 4 de la boucle, pas 1),
# HIST (fichier produit, défaut verif/latence/histogramme.txt), JOBS (compilation, défaut 2).
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PROG=${PROG:-async-u}; src=$root/verif/irq-async/$PROG.s; P=$root/verif/lab/prog
CLONE=${CLONE:-$HOME/risc-v-fresh14}; export CLONE GEN=${GEN:-$root/verif/formal/gen}
OUT=${OUT:-$HOME/irq-latence}; STEP=${STEP:-1}; HIST=${HIST:-$root/verif/latence/histogramme.txt}
CYCLES=${CYCLES:-$(sed -n 's/^#@ cycles //p' "$src")}; CYCLES=${CYCLES:-7000}
export JOBS=${JOBS:-2}; unset NOTE
rm -rf "$OUT"; mkdir -p "$OUT/img" "$OUT/runs"
riscv64-unknown-elf-gcc -march=rv32im_zicsr -mabi=ilp32 -nostdlib -nostartfiles -T "$P/link.ld" "$src" -o "$OUT/img/prog.elf"
riscv64-unknown-elf-objcopy -O binary "$OUT/img/prog.elf" "$OUT/img/prog.bin"
riscv64-unknown-elf-nm -n "$OUT/img/prog.elf" > "$OUT/img/prog.nm"
python3 "$root/scripts/lab-prog.py" "$src" "$OUT/img/prog.bin" "$OUT/img/prog.nm" "$OUT/img"
sim() { local t=$1; shift
  LAB_HEAD="$OUT/img/head.txt" IMG="$OUT/img" OUT="$OUT/sim" REUSE=1 CYCLES=$CYCLES PIPEFROM=0 PIPELEN=0 \
    SIMARGS="$*" TRACE="$t" bash "$root/scripts/lab-trace.sh" > "$t.log" 2>&1; }
echo "==> exécution sans interruption"
sim "$OUT/sans.trace" || { tail -5 "$OUT/sans.trace.log"; exit 1; }
read -r F0 T0 < <(python3 - "$OUT/sans.trace" <<'PY'
import sys
lab, cyc = {}, []
for ln in open(sys.argv[1], encoding="utf-8"):
    if ln.startswith("# label "):
        f = ln.split(); lab[f[3]] = int(f[2], 16)
    elif ln.startswith("R ") and int(ln.split()[3], 16) == lab["boucle"]:
        cyc.append(int(ln.split()[1]))
print(cyc[1], cyc[3])
PY
)
FROM=${FROM:-$F0}; TO=${TO:-$T0}
echo "    N de $FROM à $TO (pas $STEP)"
: > "$OUT/resultats.txt"
for ((N = FROM; N < TO; N += STEP)); do
  d=$OUT/runs/$N; mkdir -p "$d"
  if ! sim "$d/trace" "+mtimecmp=$(printf %x "$N")"; then echo "$N -" >> "$OUT/resultats.txt"; continue; fi
  e=$(python3 - "$d/trace" <<'PY'
import sys
lab, R = {}, []
for ln in open(sys.argv[1], encoding="utf-8"):
    if ln.startswith("# label "):
        f = ln.split(); lab[f[3]] = int(f[2], 16)
    elif ln.startswith("R "):
        R.append(ln.split())
for k, f in enumerate(R):
    if k == 0 or int(f[3], 16) != lab["gestion"]:
        continue
    for q in range(k, min(len(R), k + 64)):
        w = int(R[q][4], 16)
        if w & 0xFFFFF07F == 0x34202073 and R[q][5] != "-":
            if int(R[q][6], 16) >> 31:
                print(f[1]); sys.exit(0)
            break
print("-")
PY
)
  echo "$N $e" >> "$OUT/resultats.txt"; rm -f "$d/trace"
done
mkdir -p "$(dirname "$HIST")"
python3 "$root/scripts/irq-latence.py" "$OUT/sans.trace" "$OUT/resultats.txt" "$HIST"
