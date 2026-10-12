#!/usr/bin/env bash
# J1 : compare le Verilog LIVRÉ avec bedrock2 (mkTop.v de mai 2020) au Verilog RÉGÉNÉRÉ
# (scripts/regen-verilog.sh) par simulation différentielle sur le banc de la démo ampoule.
# Chaque requête du processeur vers le monde extérieur (adresse, donnée, écriture, masque
# d'octets) est journalisée avec son instant ; les deux journaux doivent être identiques.
# C'est une preuve de plausibilité sur UN programme, pas une équivalence formelle.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=../env/versions.env
source "$root/env/versions.env"
eval "$(opam env --switch="${OPAM_SWITCH}")"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"

integ="$root/deps/bedrock2/processor/integration"
kvdir="$root/deps/bedrock2/deps/kami/Kami/Ext/BluespecFrontEnd/verilog"
gen="$root/hw/rtl/generated"
d="$root/tmp/hw-diff"

[ -f "$gen/mkTop.v" ] || { echo "Verilog régénéré absent : lancer scripts/regen-verilog.sh" >&2; exit 1; }

( cd "$integ" && make program0.hex program1.hex program2.hex program3.hex > /dev/null )

rm -rf "$d"; mkdir -p "$d/livre" "$d/regenere"
for v in livre regenere; do
  cp "$integ"/system.v "$integ"/program?.hex "$d/$v/"
  # journalisation ajoutée au banc de test seulement (jamais au processeur)
  python3 - "$d/$v/system.v" <<'PY'
import sys
p = sys.argv[1]
s = open(p, encoding="utf-8").read()
log = '''
`ifndef SYNTHESIS
  always @(posedge clk) if (en_obtain_rq_get)
    $display("RQ t=%0t addr=%h data=%h wr=%b be=%b", $time, mem_rq_addr, mem_rq_data, mem_rq_iswrite, mem_write_byte_enable);
`endif
endmodule'''
k = s.rindex("endmodule")
open(p, "w", encoding="utf-8", newline="\n").write(s[:k] + log + s[k + len("endmodule"):])
PY
done
cp "$integ/mkTop.v" "$d/livre/mkTop.v";  cp "$kvdir/build/mkBramInst.v" "$d/livre/mkBramInst.v"
cp "$gen/mkTop.v"   "$d/regenere/mkTop.v"; cp "$gen/mkBramInst.v"        "$d/regenere/mkBramInst.v"

( cd "$d/livre"    && iverilog -g2012 -y "$kvdir" -y . -o sim.vvp system.v 2>/dev/null \
    && timeout 900 vvp sim.vvp | grep '^RQ' > rq.log )
( cd "$d/regenere" && iverilog -g2012 -y "$BSC_HOME/lib/Verilog" -y . -o sim.vvp system.v 2>/dev/null \
    && timeout 900 vvp sim.vvp | grep '^RQ' > rq.log )

n1="$(wc -l < "$d/livre/rq.log")"; n2="$(wc -l < "$d/regenere/rq.log")"
echo "requêtes : livré=$n1, régénéré=$n2"
if cmp -s "$d/livre/rq.log" "$d/regenere/rq.log" && [ "$n1" -gt 0 ]; then
  echo "IDENTIQUES (adresses, données, masques et instants)"
else
  echo "DIFFÉRENTS : premier écart :"; diff "$d/livre/rq.log" "$d/regenere/rq.log" | head -6; exit 1
fi
