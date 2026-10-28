#!/bin/bash
# Modèle officiel Sail (sail-riscv) contre les programmes aléatoires de verif/rv32i-random/gen.py : chaque programme
# est exécuté par Sail, avec la configuration du cœur (scripts/sail-config.py : RV32IM, Zicsr, modes M et U, PMP à
# quatre entrées TOR, RAM de 32 Kio à 0), jusqu'à sa boucle de fin (jal x0, 0) ; la mémoire finale de Sail (zone de
# données, journal des traps, registres et CSR rangés en fin de programme) est comparée à expected.txt, la mémoire
# finale de l'interpréteur de gen.py, que le matériel reproduit (scripts/rv32i-random.sh).
#
# Usage : SAIL=…/sail_riscv_sim scripts/sail-random.sh [graines=20] [instructions=600] [graine_initiale=1]
# Variantes du générateur comme pour scripts/rv32i-random.sh : GEN_CSR=1, GEN_TRAP=1, GEN_IRQ=1, GEN_PMP=1
# (GEN_TIMER n'est pas pris en charge : le fil du timer est un oracle que le matériel décide).
# Variables : SAIL (obligatoire), SAIL_CONFIG (configuration déjà produite ; sinon fabriquée dans tmp/sail-random).
# Sortie dans tmp/sail-random ; code 0 si toutes les graines concordent.
set -u
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
count=${1:-20}; ninst=${2:-600}; first=${3:-1}
[ -n "${SAIL:-}" ] || { echo "SAIL : chemin de sail_riscv_sim" >&2; exit 2; }
if [ "${GEN_TIMER:-0}" = 1 ]; then echo "GEN_TIMER n'est pas pris en charge (voir l'en-tête)" >&2; exit 2; fi
w="$root/tmp/sail-random"; rm -rf "$w"; mkdir -p "$w"; cd "$w"
cfg="${SAIL_CONFIG:-}"
if [ -z "$cfg" ]; then
  cfg="$w/sail-aizelin.json"
  "$SAIL" --rv32 --print-default-config > sail-default.json 2>&1 && python3 "$root/scripts/sail-config.py" sail-default.json "$cfg" > /dev/null \
    || { echo "configuration Sail impossible" >&2; exit 1; }
fi
"$SAIL" --config "$cfg" --validate-config > /dev/null 2>&1 || { echo "configuration Sail invalide : $cfg" >&2; exit 1; }
echo "Sail $("$SAIL" --version 2>&1 | tail -1), $("$SAIL" --config "$cfg" --print-isa-string 2>&1 | tail -1) ;" \
  "variantes : GEN_CSR=${GEN_CSR:-0} GEN_TRAP=${GEN_TRAP:-0} GEN_IRQ=${GEN_IRQ:-0} GEN_PMP=${GEN_PMP:-0}, $ninst instructions"
bad=0
for ((s = first; s < first + count; s++)); do
  d="seed-$s"; mkdir -p "$d"
  python3 "$root/verif/rv32i-random/gen.py" "$s" "$d" "$ninst" || { echo "graine $s : gen.py a échoué"; bad=$((bad + 1)); continue; }
  # programme (program0..3.hex, un octet par fichier) -> binaire -> ELF lié à 0 (verif/arch-test/link_hw.ld)
  halt=$(python3 - "$d" <<'PY'
import sys
d = sys.argv[1]
b = [open("%s/program%d.hex" % (d, k)).read().split() for k in range(4)]
ws = [int(b[0][i], 16) | int(b[1][i], 16) << 8 | int(b[2][i], 16) << 16 | int(b[3][i], 16) << 24 for i in range(len(b[0]))]
open(d + "/prog.bin", "wb").write(b"".join(x.to_bytes(4, "little") for x in ws))
print("%x" % (4 * max(i for i, x in enumerate(ws) if x == 0x6F)))   # boucle de fin : dernier jal x0, 0
PY
)
  printf '.section .text.init,"ax"\n.globl rvtest_entry_point\nrvtest_entry_point:\n.incbin "prog.bin"\n' > "$d/p.S"
  ( cd "$d" && riscv64-unknown-elf-gcc -march=rv32im -mabi=ilp32 -nostdlib -nostartfiles -T "$root/verif/arch-test/link_hw.ld" p.S -o prog.elf ) \
    || { echo "graine $s : édition de liens impossible"; bad=$((bad + 1)); continue; }
  ( cd "$d" && timeout 60 "$SAIL" --config "$cfg" --stop-at-pc "0x$halt" --inst-limit 2000000 --dump-memory dump prog.elf > sail.log 2>&1 )
  r=$(python3 - "$d" "$halt" <<'PY'
import sys
d, halt = sys.argv[1], sys.argv[2]
log = open(d + "/sail.log").read()
try:
    mem = open(d + "/dump.0x0.bin", "rb").read()
except OSError:
    print("PAS DE VIDAGE"); sys.exit()
diffs = []
for line in open(d + "/expected.txt"):
    _, a, v = line.split()
    a, v = int(a), int(v, 16)
    got = int.from_bytes(mem[4 * a:4 * a + 4], "little")
    if got != v:
        diffs.append("mot 0x%04x : Sail %08x, attendu %08x" % (4 * a, got, v))
open(d + "/diff.txt", "w").write("\n".join(diffs) + "\n")
stop = "arrêt à 0x" + halt if ("Stopping at PC" in log or "stop" in log.lower()) else "fin : " + log.strip().splitlines()[-1][:80]
print(("OK" if not diffs else "DIFFÉRENCE (%d mots, voir %s/diff.txt ; premier : %s)" % (len(diffs), d, diffs[0])) + " ; " + stop)
PY
)
  echo "graine $s : $r"
  case "$r" in OK*) ;; *) bad=$((bad + 1));; esac
done
echo "bilan : $((count - bad)) / $count graines concordantes avec Sail"
[ "$bad" -eq 0 ]
