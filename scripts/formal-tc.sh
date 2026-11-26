#!/bin/bash
# Projet 11 (H) : temps constant du coeur engendre, restreint aux donnees : deux copies de la fonction d'etat suivant de mkTop
# (scripts/formal-sched.py), voir scripts/formal-tc.py et docs/temps-constant-cadrage.md.
# Usage : scripts/formal-tc.sh [taches]   GEN=<dossier de mkTop.v> OUT=<dossier>   taches : tc_alu tc_alu_mut_div tc_alu_nocontract ...
set -e
root=$(cd "$(dirname "$0")/.." && pwd)
w=${OUT:-$root/tmp/formal-tc}
export PATH="${FORMAL_TOOLS:-$HOME/formal-tools/inst}/bin:$PATH"
FROZEN=$root/verif/formal/gen
GEN=${GEN:-$FROZEN}
ORDER=$GEN/mkTop.sched; [ -f "$ORDER" ] || ORDER=$FROZEN/mkTop.order
mkdir -p "$w"; cd "$w"; rm -rf tc_*
python3 "$root/scripts/formal-sched.py" "$GEN/mkTop.v" "$ORDER" . > /dev/null
cp "$root/verif/formal/fifo2_ns.v" "$root/verif/formal/bram_ns.v" .
mk() { # nom classe options
  python3 "$root/scripts/formal-tc.py" --class=$2 $3 mkTop_ns.v m_$1.v > /dev/null
  mv m_$1.v.ns.v ns_$1.v
}
mk alu alu ""; mk alum alum ""; mk mem mem ""
mk alu_div alu --mut-div; mk alu_nc alu --no-contract; mk mem_na mem --no-addr; mk mem_div mem --mut-div
cat > tc.sby <<EOS
[tasks]
tc_alu
tc_alum
tc_alu_div
tc_alu_nc
tc_cover
tc_mem
tc_mem_na
tc_mem_div

[options]
mode bmc
tc_cover: mode cover
depth 1
tc_alu_div: expect fail
tc_cover: depth 3
tc_alu_nc: expect fail
tc_mem_na: expect fail
tc_mem_div: expect fail

[engines]
smtbmc yices

[script]
tc_alu: read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v ns_alu.v m_alu.v
tc_alum: read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v ns_alum.v m_alum.v
tc_alu_div: read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v ns_alu_div.v m_alu_div.v
tc_alu_nc: read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v ns_alu_nc.v m_alu_nc.v
tc_cover: read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v ns_mem.v m_mem.v
tc_mem: read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v ns_mem.v m_mem.v
tc_mem_na: read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v ns_mem_na.v m_mem_na.v
tc_mem_div: read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v ns_mem_div.v m_mem_div.v
prep -top tc_miter

[files]
fifo2_ns.v
bram_ns.v
ns_alu.v
m_alu.v
ns_alum.v
m_alum.v
ns_alu_div.v
m_alu_div.v
ns_alu_nc.v
m_alu_nc.v
ns_mem.v
m_mem.v
ns_mem_na.v
m_mem_na.v
ns_mem_div.v
m_mem_div.v
EOS
sby -f tc.sby ${@} 2>&1 | grep -E "DONE|Assert failed|ERROR|Elapsed" | sed 's/^SBY *[0-9:]* //'
