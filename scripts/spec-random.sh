#!/bin/bash
# Spécification exécutable, programmes aléatoires : chaque programme de verif/rv32i-random/gen.py est simulé sur le
# Verilog régénéré avec le banc de trace d'Aizelin Lab (verif/lab/tb_lab.v), la trace est contrôlée par
# scripts/lab-trace.py, puis rejouée contre la spécification extraite de Coq (verif/spec/spec_check.ml : pc,
# instruction, registre écrit, fautes, interruptions, écritures sur le bus, sortie).
#
# Usage : scripts/spec-random.sh [CLONE] [graines=20] [instructions=600] [graine_initiale=1]
#   CLONE : clone construit, avec processor/SpecExec.vo (voir scripts/spec-check.sh) et le Verilog
#           hw/rtl/generated-iaddr12 (GEN_OUT=hw/rtl/generated-iaddr12 IADDR=12 scripts/regen-verilog.sh) ;
#           défaut ~/risc-v
# Variantes du générateur, comme pour scripts/rv32i-random.sh : GEN_CSR=1, GEN_TRAP=1, GEN_IRQ=1 (interruptions
# logicielles MSIP, mode U), GEN_PMP=1.  GEN_TIMER n'est pas pris en charge : le comparateur du CLINT (0x02004000)
# est hors de la plateforme FE310 de la spécification, qui refuse donc ses accès.  GEN_SPEC=1 est toujours mis :
# fence (pred/succ), que la spécification fait échouer (hors théorème, docs/gap-analysis.md), devient un nop.
# Variables : CYCLES (défaut 20000), GEN (Verilog), SC (pilote déjà construit ; sinon scripts/spec-check.sh le
# construit dans CLONE/tmp/spec).  Sortie dans CLONE/tmp/spec-random ; code 0 si toutes les graines concordent.
set -e
ROOT=${1:-$HOME/risc-v}; count=${2:-20}; ninst=${3:-600}; first=${4:-1}
B=$ROOT/deps/bedrock2
GEN=${GEN:-$ROOT/hw/rtl/generated-iaddr12}; CYCLES=${CYCLES:-20000}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
if [ "${GEN_TIMER:-0}" = 1 ]; then echo "GEN_TIMER n'est pas pris en charge (voir l'en-tête)" >&2; exit 2; fi
W=$ROOT/tmp/spec-random
rm -rf "$W"; mkdir -p "$W"; cd "$W"
export GEN_SPEC=1   # gen.py : fence (hors de la spécification, voir out_of_spec) remplacé par un nop

if [ -z "${SC:-}" ]; then
  BUILD_ONLY=1 bash "$ROOT/scripts/spec-check.sh" "$ROOT" > build-spec.log 2>&1 || { tail -20 build-spec.log; exit 1; }
  SC=$ROOT/tmp/spec/spec-check
fi

cp "$ROOT/verif/lab/tb_lab.v" tb_lab.v
python3 "$ROOT/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v > /dev/null
verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT \
    -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-6}" \
    --top-module tb -Mdir obj -o sim tb_lab.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" \
    "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 || { tail -20 build.log; exit 1; }

echo "variantes : GEN_CSR=${GEN_CSR:-0} GEN_TRAP=${GEN_TRAP:-0} GEN_IRQ=${GEN_IRQ:-0} GEN_PMP=${GEN_PMP:-0}, $ninst instructions, $CYCLES cycles"
bad=0
for ((s = first; s < first + count; s++)); do
  d="seed-$s"; mkdir -p "$d"
  python3 "$ROOT/verif/rv32i-random/gen.py" "$s" "$d" "$ninst" > "$d/gen.log" 2>&1 ||
    { echo "graine $s : générateur en échec"; tail -2 "$d/gen.log"; bad=$((bad + 1)); continue; }
  # image complétée à 8 192 octets par voie (RAM de 32 Kio), comme les .hex de la démo : le reste de la RAM vaut 0
  for k in 0 1 2 3; do
    n=$(wc -l < "$d/program$k.hex"); yes 00 | head -n $((8192 - n)) >> "$d/program$k.hex"
  done
  ( cd "$d" && ../obj/sim +cycles=$CYCLES +trace=raw.txt > sim.out 2>&1 )
  python3 "$ROOT/scripts/lab-trace.py" "$d/raw.txt" "$d" "$d/trace.txt" > "$d/lab-trace.log" 2>&1 ||
    { echo "graine $s : trace incohérente avec l'image"; tail -3 "$d/lab-trace.log"; bad=$((bad + 1)); continue; }
  if "$SC" "$d/trace.txt" > "$d/spec.log" 2>/dev/null; then
    echo "graine $s : OK, $(head -1 "$d/spec.log")"
  else
    echo "graine $s : ÉCART"; grep "ÉCART" "$d/spec.log" | head -2; bad=$((bad + 1))
  fi
done
echo "$((count - bad)) / $count graines concordent"
[ "$bad" = 0 ]
