#!/usr/bin/env bash
# J2 : le module `ram` de system.v (4 mémoires d'octets de 8 192 mots) synthétisé en blocs RAM
# DP16KD se comporte-t-il comme son RTL ? Banc aléatoire (verif/ram-bram/tb.v), iverilog.
# Avec le cells_sim.v de Yosys tel quel, la primitive DP16KD est vide : toutes les lectures
# donnent « x » (7 606 écarts sur 7 606). Avec le modèle de scripts/mk-dp16kd-sim.py : 0 écart.
# Usage : scripts/ram-bram-check.sh [stock]    (« stock » = cells_sim.v non modifié, pour voir l'échec)
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
integ="$root/deps/bedrock2/processor/integration"
ysh="$(dirname "$(command -v yosys)")/../share/yosys"
w="$root/tmp/ram-bram"; rm -rf "$w"; mkdir -p "$w"; cd "$w"
cp "$integ"/system.v "$integ"/program?.hex .
python3 - <<'PY'
s = open("system.v").read()
a = s.index("module ram"); b = s.index("endmodule", a) + len("endmodule")
open("ram.v", "w").write("`default_nettype none\n" + s[a:b] + "\n")
PY
yosys -q -p "read_verilog -sv -DSYNTHESIS ram.v; chparam -set LGSZW 13 ram; synth_ecp5 -top ram; rename ram ram_gate; write_verilog -noattr gate.v" > /dev/null 2>&1
echo "DP16KD dans la netlist : $(grep -c DP16KD gate.v)"
if [ "${1:-}" = stock ]; then cells="$ysh/ecp5/cells_sim.v"; else
  python3 "$root/scripts/mk-dp16kd-sim.py" "$ysh/ecp5/cells_sim.v" cells_beh.v > /dev/null; cells=cells_beh.v; fi
iverilog -g2012 -I"$ysh/ecp5" -o sim "$root/verif/ram-bram/tb.v" ram.v gate.v "$cells" 2>&1 | grep -v "Not enough words" || true
vvp sim | tail -3
