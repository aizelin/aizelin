#!/usr/bin/env bash
# Écart T4 (RTL → portes) : les programmes aléatoires du test différentiel (verif/rv32i-random/gen.py) exécutés par le
# PROCESSEUR AUX PORTES (synthèse Yosys du seul mkTop, comme scripts/prog-gate-sim.sh) entouré de system.v en RTL
# (RAM, CLINT), et par le RTL du même système, avec le banc de scripts/rv32i-random.sh.  Pour chaque graine et chaque
# variante (base, CSR, TRAP, IRQ, TIMER, PMP), la sortie complète du banc (zones de mémoire finales, nombre de cycles)
# doit être la même aux portes et en RTL, et la mémoire finale celle de la référence de gen.py (pour TIMER, rejeu des
# interruptions que le matériel a prises, comme rv32i-random.sh).  Ces programmes exercent les CSR, les traps, les
# interruptions logicielles (jusqu'à isa-conf, où mip.MSIP est en lecture seule) et de timer (fil MTIP du CLINT en
# RTL), le mode U et la PMP, que ni l'image du système ni
# les programmes du Lab ne couvrent tous.
# Variables : CLONE (system.v, défaut ~/risc-v), GEN (défaut $CLONE/hw/rtl/generated : mémoire programme de 2^10 mots,
# comme rv32i-random.sh), OUT (défaut ~/random-gate-sim), VARIANTS (défaut « base CSR TRAP IRQ TIMER PMP »),
# SEEDS (graines par variante, défaut 10), FIRST (première graine, défaut 1), NINST (instructions, défaut 600),
# GATE_FROM (dossier d'un run de prog-gate-sim.sh dont reprendre gate.v et cells_beh.v, au lieu de refaire la synthèse),
# JOBS (compilation, défaut 1), BSC_HOME.  Mémoire : la compilation de la netlist monte à ~9 Go même avec -j 1 (voir
# scripts/prog-gate-sim.sh), GATE_FROM ne reprenant que la synthèse.
# Mesure du 2026-10-29 (Verilog de main à 00464d6, clone neuf de lab-3d à ff9f7f9, SEEDS=30) : 180 programmes sur 180
# identiques aux portes et en RTL, égaux à la référence, 9 à 86 s de netlist chacun (docs/j2-synthese-ecp5.md §3 sexies).
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated}; OUT=${OUT:-$HOME/random-gate-sim}
VARIANTS=${VARIANTS:-base CSR TRAP IRQ TIMER PMP}; SEEDS=${SEEDS:-10}; FIRST=${FIRST:-1}; NINST=${NINST:-600}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
ysh="$(dirname "$(command -v yosys)")/../share/yosys"
mkdir -p "$OUT"; cd "$OUT"
python3 "$root/scripts/fix-system-ram.py" "$CLONE/deps/bedrock2/processor/integration/system.v" system.v > /dev/null
cp "$root/verif/rv32i-random/tb.v" tb.v

vflags="--binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -j ${JOBS:-1}"
if [ ! -x rtl/sim ]; then
  echo "==> RTL (Verilator)"
  verilator $vflags -DSYNTHESIS --top-module tb -Mdir rtl -o sim tb.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" \
    "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > rtl.build.log 2>&1 || { tail -20 rtl.build.log; exit 1; }
fi
if [ ! -x gate/sim ]; then
  if [ -n "${GATE_FROM:-}" ]; then
    echo "==> netlist reprise de $GATE_FROM"
    cp "$GATE_FROM/gate.v" "$GATE_FROM/cells_beh.v" .; cp "$GATE_FROM/stat.txt" . 2>/dev/null || true
  else
    echo "==> synthèse du processeur (Yosys, synth_ecp5 -top mkTop -noflatten, comme scripts/prog-gate-sim.sh)"
    yosys -q -l synth.log -p "read_verilog -sv $GEN/mkTop.v $GEN/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v; hierarchy -check -top mkTop; synth_ecp5 -top mkTop -noflatten; tee -o stat.txt stat; write_verilog -noattr gate.v" > /dev/null 2>&1 \
      || { tail -5 synth.log; exit 1; }
    python3 "$root/scripts/mk-dp16kd-sim.py" "$ysh/ecp5/cells_sim.v" cells_beh.v > /dev/null
  fi
  [ -f stat.txt ] && awk '/design hierarchy/ { d = 1 } d' stat.txt | grep -E "LUT4|TRELLIS_FF|TRELLIS_DPR16X4|DP16KD|MULT18X18D" | sed 's/^ */  /'
  echo "==> processeur aux portes et system.v en RTL (Verilator)"
  verilator $vflags --converge-limit 1000000 -DSYNTHESIS --top-module tb -I"$ysh/ecp5" -Mdir gate -o sim tb.v system.v gate.v \
    cells_beh.v "$root/eqy/mult18x18d-model.v" > gate.build.log 2>&1 || { tail -20 gate.build.log; exit 1; }
fi

total=0; bad=0
for v in $VARIANTS; do
  for ((s = FIRST; s < FIRST + SEEDS; s++)); do
    d=$v-$s; rm -rf "$d"; mkdir -p "$d"; total=$((total + 1))
    if [ "$v" = base ]; then envv=(); else envv=("GEN_$v=1"); fi
    env "${envv[@]}" python3 "$root/verif/rv32i-random/gen.py" "$s" "$d" "$NINST"
    ( cd "$d" && ../rtl/sim 2>&1 | grep -E '^(M |TIMEOUT|CYCLES)' > rtl.txt
      start=$(date +%s); ../gate/sim 2>&1 | grep -E '^(M |TIMEOUT|CYCLES)' > gate.txt; echo $(( $(date +%s) - start )) > gate.secs )
    cyc=$(sed -n 's/^CYCLES //p' "$d/rtl.txt"); secs=$(cat "$d/gate.secs")
    if ! cmp -s "$d/rtl.txt" "$d/gate.txt"; then
      echo "$d : DIFFÉRENCE portes / RTL ($(diff "$d/rtl.txt" "$d/gate.txt" | grep -c '^[<>]') lignes)"; bad=$((bad + 1)); continue
    fi
    if grep -q TIMEOUT "$d/rtl.txt"; then echo "$d : TIMEOUT"; bad=$((bad + 1)); continue; fi
    if [ "$v" = TIMER ]; then
      env "${envv[@]}" REPLAY="$d/rtl.txt" python3 "$root/verif/rv32i-random/gen.py" "$s" "$d" "$NINST" > /dev/null \
        || { echo "$d : identiques, mais interruption MTI illégale ou non rejouée"; bad=$((bad + 1)); continue; }
    fi
    if diff <(grep '^M ' "$d/rtl.txt") "$d/expected.txt" > /dev/null; then
      echo "$d : IDENTIQUES ($cyc cycles, netlist $secs s), = référence"
      rm -f "$d"/program?.hex
    else
      echo "$d : identiques, mais ≠ référence"; bad=$((bad + 1))
    fi
  done
done
echo "bilan : $((total - bad)) / $total programmes identiques aux portes et en RTL, égaux à la référence"
[ "$bad" -eq 0 ]
