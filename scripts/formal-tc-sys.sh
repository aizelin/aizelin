#!/bin/bash
# Projet 11 (H), system.v : le minutage des réponses (latence RAM, MMIO, interruption du CLINT) ne dépend que de l'adresse
# et des données écrites dans le CLINT : deux copies du vrai system.v composé (RAM corrigée, CLINT, UART, SPI), sans mkTop.
# Voir scripts/formal-tc-sys.py et docs/temps-constant-cadrage.md §6.
# Usage : scripts/formal-tc-sys.sh [taches]   B=<bedrock2 avec processor/integration/system.v> OUT=<dossier>
#   taches : tcs_prove tcs_cover tcs_addr tcs_clint (défaut : toutes)
set -e
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
B=${B:-$root/deps/bedrock2}
w=${OUT:-$root/tmp/formal-tc-sys}
export PATH="${FORMAL_TOOLS:-$HOME/formal-tools/inst}/bin:$PATH"
test -f "$B/processor/integration/system.v" || { echo "system.v introuvable sous $B" >&2; exit 2; }
mkdir -p "$w"; cd "$w"; rm -rf tcs_*
UART=1 UART_DIV=${UART_DIV:-27} python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v > /dev/null
python3 "$root/scripts/formal-tc-sys.py" system.v tcs_ok.v > /dev/null
python3 "$root/scripts/formal-tc-sys.py" --no-addr system.v tcs_addr.v > /dev/null
python3 "$root/scripts/formal-tc-sys.py" --no-clint system.v tcs_clint.v > /dev/null
cat > tcs.sby <<EOF
[tasks]
tcs_prove
tcs_cover
tcs_addr
tcs_clint

[options]
tcs_prove: mode prove
tcs_prove: depth 2
tcs_cover: mode cover
tcs_cover: depth 12
tcs_addr: mode bmc
tcs_addr: depth 6
tcs_addr: expect fail
tcs_clint: mode bmc
tcs_clint: depth 8
tcs_clint: expect fail

[engines]
smtbmc yices

[script]
tcs_prove: read_verilog -formal -sv -DSYNTHESIS tcs_ok.v
tcs_cover: read_verilog -formal -sv -DSYNTHESIS tcs_ok.v
tcs_addr: read_verilog -formal -sv -DSYNTHESIS tcs_addr.v
tcs_clint: read_verilog -formal -sv -DSYNTHESIS tcs_clint.v
prep -top tc_sys_miter

[files]
tcs_ok.v
tcs_addr.v
tcs_clint.v
EOF
rc=0; sby -f tcs.sby ${@} > sby.out 2>&1 || rc=$?
{ grep -E "DONE|Assert failed|ERROR|Elapsed clock" sby.out || true; } | sed 's/^SBY *[0-9:]* //'
exit $rc
