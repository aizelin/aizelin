#!/bin/bash
# Vérification formelle de l'ordonnanceur de bsc sur le Verilog engendré (écart T3) : un cycle de mkTop.v, où bsc fait tirer
# plusieurs règles, équivaut à l'exécution de ces règles une à une dans l'ordre logique de son ordonnancement, chacune sur
# l'état laissé par les précédentes et sous sa garde — ce que Kami suppose (une règle par pas). Détail : scripts/formal-sched.py
# (fonction d'état suivant mkTop_ns.v, miter sched_miter.v) et docs/t3-ordonnanceur.md.
#
# Usage : scripts/formal-sched.sh
#   GEN=<dossier de mkTop.v>  (défaut : hw/rtl/generated s'il existe, sinon la copie figée verif/formal/gen)
#   ORDER=<mkTop.sched de bsc -show-schedule, ou mkTop.order>  (défaut : $GEN/mkTop.sched, sinon verif/formal/gen/mkTop.order)
#   OUT=<dossier de travail>  TASKS="sched_prove ..."  FORMAL_TOOLS=<SymbiYosys>
set -e
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
w=${OUT:-$root/tmp/formal-sched}
FORMAL_TOOLS=${FORMAL_TOOLS:-$HOME/formal-tools/inst}
export PATH=$FORMAL_TOOLS/bin:$PATH
FROZEN=$root/verif/formal/gen
if [ -z "${GEN-}" ]; then GEN=$root/hw/rtl/generated; [ -f "$GEN/mkTop.v" ] || GEN=$FROZEN; fi
if [ -z "${ORDER-}" ]; then ORDER=$GEN/mkTop.sched; [ -f "$ORDER" ] || ORDER=$FROZEN/mkTop.order; fi
for t in sby yosys yices-smt2 python3; do command -v $t >/dev/null || { echo "outil absent : $t" >&2; exit 2; }; done
[ -f "$GEN/mkTop.v" ] || { echo "mkTop.v introuvable sous $GEN" >&2; exit 2; }
[ -f "$ORDER" ] || { echo "ordre logique introuvable : $ORDER (bsc -show-schedule, ou verif/formal/gen/mkTop.order)" >&2; exit 2; }
mkdir -p "$w"; cd "$w"; rm -rf sched_*
echo "== Verilog engendré : $GEN ($(sha256sum "$GEN/mkTop.v" | cut -c1-16)…) ; ordre : $ORDER"
python3 "$root/scripts/formal-sched.py" "$GEN/mkTop.v" "$ORDER" .
python3 "$root/scripts/formal-sched.py" --mute-sched "$GEN/mkTop.v" "$ORDER" mut
mv mut/mkTop_ns.v mkTop_ns_mut.v; sed 's/^module mkTop_ns(/module mkTop_ns_mut(/' -i mkTop_ns_mut.v
sed 's/^module sched_miter(/module sched_miter_mut(/; s/^  mkTop_ns /  mkTop_ns_mut /' mut/sched_miter.v > sched_miter_mut.v
sed -i 's/^module sched_miter_mut(/module sched_miter(/' sched_miter_mut.v
rmdir mut 2>/dev/null || true
cp "$root/verif/formal/fifo2_ns.v" "$root/verif/formal/bram_ns.v" "$root/verif/formal/sched.sby" .
tasks=${TASKS:-"sched_prove sched_mut"}
echo "== sby $(date +%T) (yosys $(yosys -V | cut -d' ' -f2), $(yices-smt2 --version | head -1)) : $tasks"
rc=0
# shellcheck disable=SC2086
sby -f sched.sby $tasks > sby.out 2>&1 || rc=$?   # le code de sby est le verdict (jamais celui de grep/sed)
{ grep -E "^SBY.*(DONE|FAIL|PASS|ERROR|Assert|summary|BMC|Checking)|^(ERROR|Error)" sby.out || true; } | sed 's/^SBY *[0-9:]* //'
echo "== résumé"
for d in sched_*; do test -d "$d" && printf "%-14s %s\n" "$d" "$(grep -h "DONE\|^summary: \(Elapsed\|engine\)" "$d/logfile.txt" 2>/dev/null | tail -1 | sed 's/^SBY *[0-9:]* //')"; done
exit $rc
