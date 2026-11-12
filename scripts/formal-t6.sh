#!/bin/bash
# Écart T6 de docs/tcb.md, lien mécanique entre le modèle Kami `sysMem` (proofs/kernel/KSysMem.v, utilisé par
# KHwSys.hw_system_sys) et le matériel : system.v (RAM, décodage, CLINT, émetteur série), les deux FIFO2 de Top.bsv.
#
#   Kami (KSysMem.sysMem, sysMemX de KSysExtr.v) --scripts/t6-gen.sh--> SysMem.bsv (copie figée verif/formal/gen-t6/)
#   --t6-bsv-glue.py--> SysMemG.bsv --bsc--> mkG.v --t6-ns.py--> mkG_ns.v (fonction d'état suivant du modèle)
#   mkG_ns.v + system.v + FIFO2.v --formal-t6.py--> system_t6.v (miter) --SymbiYosys--> raffinement.
#
# Le miter (verif/formal/t6_link_props.v) applique à chaque cycle du matériel les pas de Kami qui lui correspondent
# (retrait d'une réponse, relais d'une requête, dépôt d'une requête) à l'état du modèle et compare avec l'état suivant
# du matériel. Détail et limites : docs/t6-lien-systemv.md.
#
# Usage : scripts/formal-t6.sh                (dans un clone construit : deps/bedrock2 présent)
#   B=<arbre bedrock2>  OUT=<dossier de travail>  TASKS="t6_prove ..."  BSC=<bsc>  BSC_LIB=<Verilog de la bibliothèque bsc>
#   GEN=<dossier de mkTop.v> (contrôle du câblage des files ; défaut hw/rtl/generated, sinon verif/formal/gen)
# Tâches : t6_prove (induction), t6_bmc (contrôle borné), mutants t6_ram_old, t6_dec, t6_lane, t6_fifo (échec attendu).
set -e
root=$(cd "$(dirname "$0")/.." && pwd)
B=${B:-$root/deps/bedrock2}
w=${OUT:-$root/tmp/formal-t6}
FORMAL_TOOLS=${FORMAL_TOOLS:-$HOME/formal-tools/inst}
export PATH="$FORMAL_TOOLS/bin:$PATH"
BSC=${BSC:-$HOME/bsc-src/inst/bin/bsc}; [ -x "$BSC" ] || BSC=$(command -v bsc || echo "$BSC")
for t in sby yosys yices-smt2 python3; do command -v $t >/dev/null || { echo "outil absent : $t" >&2; exit 2; }; done
[ -x "$BSC" ] || { echo "bsc introuvable : $BSC (env/setup-bsc.sh)" >&2; exit 2; }
test -f "$B/processor/integration/system.v" || { echo "system.v introuvable sous $B" >&2; exit 2; }
frozen=$root/verif/formal/gen-t6; fgen=$root/verif/formal/gen
BSC_LIB=${BSC_LIB:-$HOME/bsc-src/inst/lib/Verilog}; [ -f "$BSC_LIB/FIFO2.v" ] || BSC_LIB=$fgen
GEN=${GEN:-$root/hw/rtl/generated}; [ -f "$GEN/mkTop.v" ] || GEN=$fgen
mkdir -p "$w"; cd "$w"; rm -rf t6_* mkG* SysMem*
echo "== modèle Kami : $(head -1 "$frozen/PROVENANCE.txt") ; $(sha256sum "$frozen/SysMem.bsv" | cut -c1-16)…"
# 1. câblage des files dans le mkTop.v engendré : celui de verif/formal/t6_top.v
for l in "assign obtain_rq_get = rqs\$D_OUT ;" "assign RDY_obtain_rq_get = rqs\$EMPTY_N ;" "assign RDY_send_rs_put = rss\$FULL_N ;" \
         "assign rqs\$DEQ = EN_obtain_rq_get ;" "assign rqs\$CLR = 1'b0 ;" "assign rss\$D_IN = send_rs_put ;" \
         "assign rss\$ENQ = EN_send_rs_put ;" "assign rss\$CLR = 1'b0 ;" \
         "FIFO2 #(.width(32'd69), .guarded(1'd1)) rqs(" "FIFO2 #(.width(32'd32), .guarded(1'd1)) rss("; do
  grep -qF -- "$l" "$GEN/mkTop.v" || { echo "ERREUR : câblage de la file introuvable dans $GEN/mkTop.v : $l" >&2; exit 3; }
done
echo "== câblage des files rqs/rss de $GEN/mkTop.v conforme à t6_top.v"
# 2. modèle : glue -> bsc -> fonction d'état suivant
compile_model() { # $1 dossier  $2 SysMem.bsv ; produit $1/mkG_ns.v
  mkdir -p "$1"
  python3 "$root/scripts/t6-bsv-glue.py" "$2" "$1/SysMemG.bsv"
  ( cd "$1" && "$BSC" -verilog -aggressive-conditions -g mkG -u SysMemG.bsv > bsc.log 2>&1 ) || { grep -i error -A6 "$1/bsc.log" >&2; return 3; }
  python3 "$root/scripts/t6-ns.py" "$1/mkG.v" "$1/mkG_ns.v"
}
# contre-épreuve côté modèle : le registre SPI de sélection de puce n'est plus un périphérique du modèle
sed "s/32'h10024018/32'h10024019/" "$frozen/SysMem.bsv" > SysMem_mut.bsv
cmp -s SysMem_mut.bsv "$frozen/SysMem.bsv" && { echo "mutation du modèle non appliquée" >&2; exit 3; }
echo "== bsc ($("$BSC" -v 2>&1 | head -1)) $(date +%T) : modèle et mutant du modèle"
compile_model t6_model_ok "$frozen/SysMem.bsv" & p1=$!
compile_model t6_model_mut SysMem_mut.bsv & p2=$!
wait $p1 || exit 3; wait $p2 || exit 3
cp t6_model_ok/mkG_ns.v mkG_ns.v; cp t6_model_mut/mkG_ns.v mkG_ns_mut.v
# 3. système composé et miter
UART=1 UART_DIV=27 python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v
python3 "$root/scripts/formal-t6.py" --fifo2 "$BSC_LIB/FIFO2.v" FIFO2_t6.v
python3 "$root/scripts/formal-t6.py" --fifo2 --mute-fifo "$BSC_LIB/FIFO2.v" FIFO2_mut.v
python3 "$root/scripts/formal-t6.py" --system system.v mkG_ns.v system_t6.v
python3 "$root/scripts/formal-t6.py" --system --ancienne-ram system.v mkG_ns.v system_t6_old.v
python3 "$root/scripts/formal-t6.py" --system --mute-dec system.v mkG_ns.v system_t6_dec.v
python3 "$root/scripts/formal-t6.py" --system --mute-lane system.v mkG_ns.v system_t6_lane.v
cp "$root/verif/formal/t6_top.v" "$root/verif/formal/t6.sby" .
echo "== sby $(date +%T) (yosys $(yosys -V | cut -d' ' -f2), $(yices-smt2 --version | head -1))"
rc=0
sel=${TASKS-}
# shellcheck disable=SC2086
sby -f t6.sby $sel 2>&1 | grep -E "^SBY.*(DONE|FAIL|PASS|ERROR|Assert failed|summary|BMC|induction|Checking)|^(ERROR|Error)" | sed 's/^SBY *[0-9:]* //' || rc=${PIPESTATUS[0]}
echo "== résumé"
for d in t6_t6_*; do test -d "$d" && printf "%-18s %s\n" "$d" "$(grep -h "DONE" "$d/logfile.txt" 2>/dev/null | tail -1 | sed 's/^SBY *[0-9:]* //')"; done
exit $rc
