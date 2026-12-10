#!/bin/bash
# T3 fidélité : miter d'une règle, référence de Kami contre mkTop_ns forcé à cette règle (scripts/formal-fid.py),
# SymbiYosys en BMC de profondeur 1.   Usage : scripts/fid-miter.sh <règle>   (T=<délai en s, défaut 1200>)
#   FID=<dossier de travail, défaut ~/fid-dev> ; ENGINE=yices (défaut)
#   FID_COVER=1 : mode cover, non-vacuité (palier 20, scripts/fid-cover.sh) ; FID_MUT=<m> : contre-épreuve du branchement
#   (scripts/fid-mut-miter.sh) ; les deux sont lues par formal-fid.py
r=$1
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FID=${FID:-$HOME/fid-dev}; REF=${REF:-$FID/ref}; D=${OUTD:-$FID}/m_$r; rm -rf "$D"; mkdir -p "$D"; cd "$D"
export PATH=$HOME/formal-tools/inst/bin:$PATH PYTHONINTMAXSTRDIGITS=0
python3 "$ROOT/scripts/formal-fid.py" "$REF/fid_$r.v" "$FID/ns/mkTop_ns.v" "$r" . || exit 1
cat > m.sby <<Y
[options]
mode $([ "$FID_COVER" = 1 ] && echo cover || echo bmc)
depth 1
[engines]
smtbmc ${ENGINE:-yices}
[script]
read_verilog -formal -sv fid_$r.v
read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS mkTop_ns.v fifo2_ns.v bram_ns.v
read_verilog -formal -sv fid_miter_$r.v
prep -flatten -top fid_miter_$r
opt -full
[files]
$REF/fid_$r.v
$FID/ns/mkTop_ns.v
$FID/ns/fifo2_ns.v
$FID/ns/bram_ns.v
fid_miter_$r.v
Y
rc=0; timeout "${T:-1200}" sby -f m.sby > sby.log 2>&1 || rc=$?; echo "sby rc=$rc"
{ grep -E "DONE|Assert failed|summary:.*(failed|PASS)|ERROR" sby.log || true; } | head -12
exit $rc   # 0 seulement si sby conclut PASS (fid-mut*.sh attendent un échec et lisent la sortie, pas ce code)
