#!/usr/bin/env bash
# J2 : test différentiel aléatoire du RTL régénéré contre un interpréteur RV32I indépendant.
# Pour chaque graine : programme aléatoire (verif/rv32i-random/gen.py), simulation Verilator du
# système complet (system.v + mkTop), comparaison de la mémoire finale avec celle de l'interpréteur.
# Usage : scripts/rv32i-random.sh [nombre_de_graines=50] [instructions_par_programme=600] [graine_initiale=1]
# Sortie : tmp/rv32i-random/ ; code 0 si toutes les graines concordent.
# COV=1 : simulateur compilé avec la couverture Verilator (lignes et bascules) ; couverture cumulée des graines dans
# tmp/rv32i-random/cov/ (coverage.dat, annotate/, resume.txt : voir docs/couverture.md).
set -euo pipefail

count="${1:-50}"; ninst="${2:-600}"; first="${3:-1}"
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
lib="$BSC_HOME/lib/Verilog"
gen="$root/hw/rtl/generated"
integ="$root/deps/bedrock2/processor/integration"
w="$root/tmp/rv32i-random"; rm -rf "$w"; mkdir -p "$w/obj"; cd "$w"

# RAM de system.v corrigée pour les écritures partielles non alignées (voir fix-system-ram.py)
# STOCK=1 pour reprendre la RAM d'origine de bedrock2 (avant le patch 0008) et constater l'écart.
if [ "${STOCK:-0}" = 1 ]; then git -C "$root/deps/bedrock2" show HEAD:processor/integration/system.v > system.v; else python3 "$root/scripts/fix-system-ram.py" "$integ"/system.v system.v > /dev/null; fi
cp "$root"/verif/rv32i-random/tb.v .
mode=(--binary); [ "${COV:-0}" != 1 ] || mode=(--cc --exe --build "$root/verif/cov/main.cpp" --coverage-line --coverage-toggle --coverage-max-width 1024)
verilator "${mode[@]}" --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN \
  -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-6}" --top-module tb -Mdir obj -o sim \
  tb.v system.v "$gen/mkTop.v" "$gen/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" \
  > build.log 2>&1 || { tail -20 build.log; exit 1; }

bad=0
for ((s = first; s < first + count; s++)); do
  d="seed-$s"; mkdir -p "$d"
  python3 "$root/verif/rv32i-random/gen.py" "$s" "$d" "$ninst"
  ( cd "$d" && ../obj/sim 2>&1 | grep -E '^(M |TIMEOUT|CYCLES)' > actual.txt )
  if [ "${GEN_TIMER:-0}" = 1 ] && ! grep -q TIMEOUT "$d/actual.txt"; then
    # A3.2 : le fil MTIP est un oracle ; la référence rejoue les interruptions MTI que le matériel a prises
    # (journal du gestionnaire) et vérifie que chacune est légale.
    REPLAY="$d/actual.txt" python3 "$root/verif/rv32i-random/gen.py" "$s" "$d" "$ninst" \
      || { echo "graine $s : INTERRUPTION MTI ILLÉGALE ou non rejouée"; bad=$((bad + 1)); continue; }
  fi
  if grep -q TIMEOUT "$d/actual.txt"; then
    echo "graine $s : TIMEOUT"; bad=$((bad + 1))
  elif diff <(grep '^M ' "$d/actual.txt") "$d/expected.txt" > "$d/diff.txt"; then
    echo "graine $s : OK ($(grep CYCLES "$d/actual.txt" | cut -d' ' -f2) cycles)"
    rm -f "$d"/program?.hex
  else
    echo "graine $s : DIFFÉRENCE ($(wc -l < "$d/diff.txt") lignes, voir $w/$d/diff.txt)"; bad=$((bad + 1))
  fi
done
echo "bilan : $((count - bad)) / $count graines concordantes"
[ "${COV:-0}" != 1 ] || python3 "$root/scripts/cov-report.py" "$w/cov" seed-*/coverage.dat
[ "$bad" -eq 0 ]
