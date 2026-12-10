#!/bin/bash
# T6 : le cœur engendré ignore la donnée de la réponse à un rangement (mkTop.v, repSt) : non-interférence par deux copies
# de la fonction d'état suivant de mkTop (scripts/formal-sched.py), voir scripts/formal-ni.py et docs/t6-lien-systemv.md §5.
# Usage : scripts/formal-ni.sh     GEN=<dossier de mkTop.v> (défaut hw/rtl/generated, sinon verif/formal/gen)  OUT=<dossier>
set -e
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
w=${OUT:-$root/tmp/formal-ni}
export PATH="${FORMAL_TOOLS:-$HOME/formal-tools/inst}/bin:$PATH"
FROZEN=$root/verif/formal/gen
GEN=${GEN:-$root/hw/rtl/generated}; [ -f "$GEN/mkTop.v" ] || GEN=$FROZEN
ORDER=$GEN/mkTop.sched; [ -f "$ORDER" ] || ORDER=$FROZEN/mkTop.order
mkdir -p "$w"; cd "$w"; rm -rf ni_*
python3 "$root/scripts/formal-sched.py" "$GEN/mkTop.v" "$ORDER" . > /dev/null
cp "$root/verif/formal/fifo2_ns.v" "$root/verif/formal/bram_ns.v" .
python3 "$root/scripts/formal-ni.py" mkTop_ns.v ni_ok.v
python3 "$root/scripts/formal-ni.py" --mute mkTop_ns.v ni_mut.v
mv ni_ok.v.ns.v ns_ok.v; mv ni_mut.v.ns.v ns_mut.v
cat > ni.sby <<EOS
[tasks]
ni_prove
ni_mut

[options]
mode bmc
depth 1
ni_mut: expect fail

[engines]
smtbmc yices

[script]
ni_prove: read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v ns_ok.v ni_ok.v
ni_mut: read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v ns_mut.v ni_mut.v
prep -top ni_miter

[files]
fifo2_ns.v
bram_ns.v
ns_ok.v
ni_ok.v
ns_mut.v
ni_mut.v
EOS
rc=0; sby -f ni.sby > sby.out 2>&1 || rc=$?   # le code de sby est le verdict (jamais celui de grep/sed)
{ grep -E "DONE|Assert failed|summary: (Elapsed clock)|ERROR" sby.out || true; } | sed 's/^SBY *[0-9:]* //'
exit $rc
