#!/bin/bash
# T4, lecture des opérateurs * / % de mkTop.v : le sens que Yosys donne à ces opérateurs est recoupé par simulation.
#
# scripts/t4-lecteur.sh remplace les huit « assign y = a OP b; » de mkTop.v par des modules à registres (Icarus ne les
# synthétise pas) : seul le câblage est comparé. Ici, leurs largeurs et opérateurs sont relevés dans mkTop.v, mis dans un
# module de test `ops` (opérandes non signés, comme dans le Verilog engendré : aucun « $signed »), lu par Verilator (les
# opérateurs eux-mêmes) et par Yosys (read_verilog, proc, puis techmap et simplemap : les opérateurs deviennent des portes
# génériques, la netlist est réécrite par write_verilog). Les deux sont simulés par Verilator (les netlists en portes de
# division et de multiplication se simulent trop lentement avec Icarus : 10 s par vecteur). Un banc applique les mêmes opérandes (zéros, uns, puissances
# de deux, valeurs aléatoires) aux deux et compare toutes les sorties. Division et reste : diviseur non nul (le cas
# du diviseur nul est indéfini en Verilog, non comparé).
# Contre-épreuve : une porte de chaque netlist est faussée, le banc doit échouer.
# Ce que cela ne couvre pas : l'équivalence entre ces portes génériques et les blocs MULT18X18D de la netlist finale est
# démontrée par scripts/t4-chain.sh (étape p2 → p2m, lemme de distributivité), pas ici.
#
# Prérequis : le Verilog de production (GEN, défaut $CLONE/hw/rtl/generated-iaddr12) n'est pas dans le dépôt : il est
# engendré par scripts/regen-verilog.sh dans un clone construit (CLONE) ; sans lui le script échoue.
#
# Usage : scripts/t4-ops.sh [dossier de travail]     Variables : GEN, CLONE, N1, N2 (nombres de vecteurs)
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
W=${1:-$HOME/t4-ops}
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}
rm -rf "$W"; mkdir -p "$W"; cd "$W"
rc=0
# deux séries : opérandes de 64 bits au plus (4000 vecteurs par défaut, N1), puis le multiplieur de 128 bits (400 vecteurs, N2)
for cfg in "0 64 ${N1:-4000}" "64 256 ${N2:-400}"; do
set -- $cfg; LO=$1; HI=$2; N=$3
mkdir -p "s$HI"; cd "s$HI"
python3 -I - "$GEN/mkTop.v" "$N" "$LO" "$HI" <<'PY' || exit 1
import re, sys
t = open(sys.argv[1]).read(); N = int(sys.argv[2]); LO = int(sys.argv[3]); HI = int(sys.argv[4])
widths = {}
for m in re.finditer(r"\b(?:wire|reg|input|output)\s*(?:\[\s*(\d+)\s*:\s*0\s*\])?\s*([^;]+);", t):
    w = int(m.group(1)) + 1 if m.group(1) else 1
    for name in m.group(2).split(","):
        name = name.strip()
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_$]*", name):
            widths.setdefault(name, w)
ops = set()
for m in re.finditer(r"\bassign\s+([A-Za-z_][\w$]*)\s*=\s*([A-Za-z_][\w$]*)\s*([*/%])\s*([A-Za-z_][\w$]*)\s*;", t):
    y, a, o, b = m.groups()
    ops.add((o, widths[a], widths[b], widths[y]))
if "$signed" in t:
    sys.exit("$signed présent : le test suppose des opérandes non signés")
ops = sorted(o for o in ops if LO < o[1] <= HI)
if not ops:
    sys.exit("aucun opérateur de largeur dans ]%d, %d]" % (LO, HI))
print("opérateurs de mkTop.v (op, largeur a, largeur b, largeur y) :", ops)
dec, ports, body = [], [], []
for i, (o, aw, bw, yw) in enumerate(ops):
    ports += ["input [%d:0] a%d, input [%d:0] b%d, output [%d:0] y%d" % (aw - 1, i, bw - 1, i, yw - 1, i)]
    body.append("  assign y%d = a%d %s b%d;" % (i, i, o, i))
open("ops.v", "w").write("module ops(\n  " + ",\n  ".join(ports) + ");\n" + "\n".join(body) + "\nendmodule\n")
tb = ["`timescale 1ns/1ps", "module tb;"]
for i, (o, aw, bw, yw) in enumerate(ops):
    tb += ["  reg [%d:0] a%d; reg [%d:0] b%d; wire [%d:0] y%d, z%d;" % (aw - 1, i, bw - 1, i, yw - 1, i, i)]
tb += ["  ops o(" + ", ".join(".a%d(a%d), .b%d(b%d), .y%d(y%d)" % (i, i, i, i, i, i) for i in range(len(ops))) + ");",
       "  ops_y y(" + ", ".join(".a%d(a%d), .b%d(b%d), .y%d(z%d)" % (i, i, i, i, i, i) for i in range(len(ops))) + ");",
       "  integer n, errs = 0;",
       "  function [255:0] pick; input integer k; input [255:0] r; input integer w;",
       "    reg [255:0] v;",
       "    begin",
       "      case (k % 8)",
       "        0: v = 0; 1: v = 1; 2: v = ~0; 3: v = (256'd1 << (r[7:0] % w)); 4: v = (256'd1 << (r[7:0] % w)) - 1;",
       "        default: v = r;",
       "      endcase",
       "      pick = v;",
       "    end",
       "  endfunction",
       "  reg [255:0] r1, r2;",
       "  initial begin",
       "    for (n = 0; n < %d; n = n + 1) begin" % N,
       "      r1 = {$urandom, $urandom, $urandom, $urandom, $urandom, $urandom, $urandom, $urandom};",
       "      r2 = {$urandom, $urandom, $urandom, $urandom, $urandom, $urandom, $urandom, $urandom};"]
for i, (o, aw, bw, yw) in enumerate(ops):
    tb.append("      a%d = pick(n / 8, r1, %d); b%d = pick(n, r2, %d);%s" % (i, aw, i, bw, " if (b%d == 0) b%d = 1;" % (i, i) if o in "/%" else ""))
tb += ["      #1;"]
for i in range(len(ops)):
    tb.append("      if (y%d !== z%d) begin errs = errs + 1; if (errs <= 5) $display(\"ECART op %d : %%h %%h -> %%h / %%h\", a%d, b%d, y%d, z%d); end" % (i, i, i, i, i, i, i))
tb += ["    end", "    $display(\"tb_ops : %d vecteurs, %%0d ecarts\", errs);" % N, "    if (errs == 0) $display(\"PASS\"); else $display(\"FAIL\");", "    $finish;", "  end", "endmodule"]
open("tb_ops.v", "w").write("\n".join(tb) + "\n")
PY
yosys -q -l ys.log -p "read_verilog -sv ops.v
hierarchy -check -top ops
proc
techmap
simplemap
opt_clean
rename ops ops_y
write_verilog -noattr ops_y.v" > /dev/null 2>&1 || { echo "ÉCHEC : Yosys"; tail -5 ys.log; exit 1; }
echo "==> opérateurs d'opérandes de ]$LO, $HI] bits  : Verilator (opérateur) contre Yosys (portes génériques), mêmes opérandes"
vl() { verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT --converge-limit 1000000 -j 2 --top-module tb -Mdir "$1" -o sim tb_ops.v ops.v "$2" > "$1.build.log" 2>&1 && "./$1/sim" 2>&1; }
vl obj ops_y.v > ops.log || { echo "ÉCHEC : compilation"; tail -5 obj.build.log; exit 1; }; grep -E "^(tb_|ECART|PASS|FAIL)" ops.log | head -6
grep -q "^PASS" ops.log || rc=1
# contre-épreuve : la première porte ET de la netlist devient OU
python3 -I - <<'PY'
import re
t = open("ops_y.v").read()
u, k = re.subn(r"(assign \S+ = \S+) & (\S+;)", r"\1 | \2", t, count=1)
if k != 1:
    u, k = re.subn(r"(assign \S+ = \S+) \^ (\S+;)", r"\1 & \2", t, count=1)
assert k == 1, "aucune porte à fausser"
open("ops_mut.v", "w").write(u)
PY
vl objm ops_mut.v > mut.log
if grep -q "^FAIL" mut.log; then echo "    contre-épreuve : refusée ($(grep -m1 '^ECART' mut.log | cut -c1-70))"
else echo "    contre-épreuve : ACCEPTÉE ou en échec"; rc=1; fi
cd ..
done
echo "code : $rc (dossier $W)"
exit $rc
