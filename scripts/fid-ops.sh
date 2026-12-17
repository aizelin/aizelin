#!/bin/bash
# T3 fidélité : contrôle de l'impression des opérateurs (proofs/fid/FidOps.v, FidOpsRun.v). Chaque opérateur de Kami
# est imprimé par FidPrint.pw sur des constantes et comparé à la valeur que calcule evalExpr de Kami (ou, pour les
# extensions, à la valeur lue dans leur définition) ; Yosys décide les assertions par calcul de constantes. Une
# contre-épreuve (Sra imprimé comme décalage logique) doit être réfutée.
#   FID=<dossier de travail, défaut ~/fid-dev>   R=<clone construit de bedrock2, défaut ~/risc-v-fresh17>
#   OPAM=<clone dont env/versions.env donne le switch opam, défaut ~/risc-v-mf>
set -e
set -o pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FID=${FID:-$HOME/fid-dev}; R=${R:-$HOME/risc-v-fresh17}; OPAM=${OPAM:-$HOME/risc-v-mf}
B=$R/deps/bedrock2
export PATH=$HOME/formal-tools/inst/bin:$PATH
mkdir -p "$FID"; for f in "$ROOT"/proofs/fid/*.v; do tr -d '\r' < "$f" > "$FID/$(basename "$f")"; done
cd "$OPAM"; source env/versions.env; eval "$(opam env --switch="${OPAM_SWITCH}")"; cd "$FID"
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q . fid"
rm -f fid_optest_*
for f in FidSym FidPrint FidOps FidOpsRun; do rocq c $flags $f.v > "$f.log" 2>&1 || { tail -20 "$f.log"; exit 1; }; done
n=0
for g in ops agg0 agg0b agg1 agg2 agg3; do
  python3 - "$g" <<'Y'
import re, sys
g = sys.argv[1]
t = open('fid_optest_%s.out' % g, encoding='utf-8').read()
m = re.search(r'= "(.*)"\n\s*: string', t, re.S)
assert m, g
open('fid_optest_%s.v' % g, 'w').write(m.group(1).replace('""', '"'))
Y
  a=$(grep -c assert "fid_optest_$g.v"); n=$((n + a))
  yosys -p "read_verilog -formal -sv fid_optest_$g.v; prep -top fid_optest; opt -full; sat -verify -prove-asserts" > yosys.log 2>&1; grep -q "SUCCESS" yosys.log && echo "$g : $a assertions prouvées" || { echo "$g : ÉCHEC"; exit 1; }
done
echo "total : $n assertions"
sed 's/\$signed(\(t[0-9]*\)) >>> /\1 >> /' fid_optest_ops.v > fid_optest_mut.v
cmp -s fid_optest_ops.v fid_optest_mut.v && { echo "contre-épreuve sans effet"; exit 1; }
yosys -p "read_verilog -formal -sv fid_optest_mut.v; prep -top fid_optest; opt -full; sat -verify -prove-asserts" > yosys.log 2>&1; grep -q "proof did fail" yosys.log && echo "contre-épreuve (Sra logique) : réfutée" || { echo "contre-épreuve NON réfutée"; exit 1; }
