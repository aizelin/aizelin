#!/usr/bin/env bash
# Moniteur RVFI en simulation (docs/c3-eqy/rvfi-evaluation.md, mise à jour du 2026-10-29) : le banc d'Aizelin Lab
# (verif/lab/tb_lab.v, option +rvfi) enregistre à chaque retrait les champs qu'un port RVFI exposerait (instruction,
# pc, registres lus, registre écrit, adresse, octets, pc suivant), lus dans les registres internes de mkTop ;
# scripts/rvfi-check.py les contrôle comme le feraient les contrôles de riscv-formal, sur des exécutions simulées
# (registres lus = registres architecturaux, adresse = rs1 + immédiat, requête du bus de chaque accès, pc suivant =
# pc du retrait suivant).  Ni greffe sur le Verilog ni outil formel : c'est l'étape qui précède riscv-formal.
# Images : IMGS (dossiers de program0..3.hex, par exemple l'image vérifiée et les programmes nus de lab-prog.sh) et
# programmes aléatoires de verif/rv32i-random/gen.py (VARIANTS, défaut « base CSR TRAP IRQ TIMER PMP », SEEDS par
# variante, défaut 5, NINST 600).  Variables : CLONE (system.v, défaut ~/risc-v), GEN (défaut
# $CLONE/hw/rtl/generated-iaddr12, comme le Lab), OUT (défaut ~/rvfi-sim), CYCLES (images, défaut 200000),
# RCYCLES (programmes aléatoires, défaut 20000), JOBS (défaut 2), BSC_HOME.  Une image de lab-prog.sh dont l'en-tête
# (head.txt) porte une ligne « # banc +mtimecmp=<hex> » (programme minuteur) est simulée avec cette option du banc.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}; OUT=${OUT:-$HOME/rvfi-sim}
VARIANTS=${VARIANTS-base CSR TRAP IRQ TIMER PMP}; SEEDS=${SEEDS:-5}; NINST=${NINST:-600}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
mkdir -p "$OUT"; cd "$OUT"
python3 "$root/scripts/fix-system-ram.py" "$CLONE/deps/bedrock2/processor/integration/system.v" system.v > /dev/null
cp "$root/verif/lab/tb_lab.v" tb_lab.v
echo "==> simulateur (Verilator, banc du Lab)"
mode=(--binary); [ "${COV:-0}" != 1 ] || { mode=(--cc --exe --build "$root/verif/cov/main.cpp" --coverage-line --coverage-toggle --coverage-max-width 1024); rm -f run-*/coverage.dat; }
verilator "${mode[@]}" --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN \
  -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-2}" --top-module tb -Mdir obj -o sim \
  tb_lab.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" \
  > build.log 2>&1 || { tail -20 build.log; exit 1; }

total=0; bad=0
run() {   # run <nom> <dossier de l'image> <cycles>
  local d=run-$1 banc=""; rm -rf "$d"; mkdir -p "$d"; cp "$2"/program[0-3].hex "$d/"; total=$((total + 1))
  [ ! -f "$2/head.txt" ] || banc=$(sed -n 's/^# banc //p' "$2/head.txt")
  [ -z "$banc" ] || [[ "$banc" =~ ^\+mtimecmp=[0-9a-fA-F]{1,16}$ ]] || { echo "$1 : « # banc $banc » refusé"; exit 1; }
  ( cd "$d" && ../obj/sim +cycles="$3" +trace=raw.txt +rvfi=rvfi.txt $banc > sim.out )
  if python3 "$root/scripts/rvfi-check.py" "$d/rvfi.txt" "$d/raw.txt" "$d" > "$d/check.txt"; then
    echo "$1 : $(head -1 "$d/check.txt" | sed 's/^moniteur RVFI : //')"
  else
    echo "$1 : ÉCART"; sed -n '2,12p' "$d/check.txt"; bad=$((bad + 1))
  fi
}
for img in ${IMGS:-}; do run "$(basename "$img")" "$img" "${CYCLES:-200000}"; done
for v in $VARIANTS; do
  for ((s = 1; s <= SEEDS; s++)); do
    g=gen-$v-$s; rm -rf "$g"; mkdir -p "$g"
    if [ "$v" = base ]; then envv=(); else envv=("GEN_$v=1"); fi
    env "${envv[@]}" python3 "$root/verif/rv32i-random/gen.py" "$s" "$g" "$NINST" > /dev/null
    run "$v-$s" "$g" "${RCYCLES:-20000}"
  done
done
echo "bilan : $((total - bad)) / $total exécutions sans écart au moniteur RVFI"
[ "${COV:-0}" != 1 ] || python3 "$root/scripts/cov-report.py" "$OUT/cov" run-*/coverage.dat
[ "$bad" -eq 0 ]
