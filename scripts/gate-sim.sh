#!/usr/bin/env bash
# J2 : simulation AU NIVEAU DES PORTES de la netlist ECP5 complète (mémoire programme comprise),
# avec Verilator, comparée à la simulation RTL du même banc (référence produite par
# scripts/diff-verilog.sh). Chaque requête du processeur vers l'extérieur est comparée :
# instant, adresse, sens d'écriture, masque d'octets et donnée (quand elle est définie).
# Verilator est à 2 états : les données indéfinies du RTL (x) ne sont pas comparables.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
lib="$BSC_HOME/lib/Verilog"
gen="$root/hw/rtl/generated"
ref="$root/tmp/hw-diff/regenere"
ysh="$(dirname "$(command -v yosys)")/../share/yosys"
w="$root/tmp/gate-sim"; rm -rf "$w"; mkdir -p "$w"; cd "$w"

[ -f "$ref/rq.log" ] || { echo "Référence RTL absente : lancer scripts/diff-verilog.sh" >&2; exit 1; }

yosys -q -p "read_verilog -sv $gen/mkTop.v $gen/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v; \
hierarchy -check -top mkTop; synth_ecp5 -top mkTop -noflatten; write_verilog -noattr netlist.v" > /dev/null 2>&1

cp "$ref"/system.v "$ref"/program?.hex .
# le banc consultait des signaux internes du RTL, absents de la netlist
python3 - <<'PY'
import re
s = open("system.v", encoding="utf-8").read()
s = re.sub(r"\$dumpvars\(.*?\);", "", s, flags=re.S).replace('$dumpfile("system.vcd");', "")
open("system.v", "w", encoding="utf-8", newline="\n").write(s)
PY

verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN \
  -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -j "${JOBS:-6}" --top-module system -I"$ysh/ecp5" \
  -o vgl system.v netlist.v "$ysh/ecp5/cells_sim.v" > build.log 2>&1
./obj_dir/vgl 2>&1 | grep '^RQ' > rq.log

python3 - "$ref/rq.log" rq.log <<'PY'
import sys, re
ref = [l.rstrip("\n") for l in open(sys.argv[1], encoding="utf-8", errors="replace") if l.startswith("RQ")]
got = [l.rstrip("\n") for l in open(sys.argv[2], encoding="utf-8", errors="replace") if l.startswith("RQ")]
pat = re.compile(r"RQ t=(\d+) addr=(\w+) data=(\w+) wr=(\d) be=(\w+)")
bad = 0; undef = 0
for r, g in zip(ref, got):
    pr, pg = pat.match(r), pat.match(g)
    if not pr or not pg: bad += 1; continue
    a, b = pr.groups(), pg.groups()
    if "x" in a[2].lower(): undef += 1; a = a[:2] + ("",) + a[3:]; b = b[:2] + ("",) + b[3:]
    if a != b: bad += 1
print("requêtes : RTL=%d, portes=%d ; données indéfinies non comparées=%d ; écarts=%d" % (len(ref), len(got), undef, bad))
if bad == 0 and len(ref) == len(got) and len(ref) > 0:
    print("IDENTIQUE au RTL (instants, adresses, écritures, masques, données définies)")
else:
    sys.exit(1)
PY
