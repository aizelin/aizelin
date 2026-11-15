#!/bin/bash
# Écart T6 de docs/tcb.md, lien mécanique entre le modèle Kami `sysMem` (proofs/kernel/KSysMem.v, utilisé par
# KHwSys.hw_system_sys) et le matériel : system.v (RAM, décodage, CLINT, émetteur série), les deux FIFO2 de Top.bsv.
#
#   Kami (KSysMem.sysMem, sysMemX/Y/Z de KSysExtr.v) --scripts/t6-gen.sh--> SysMem_<lg>.bsv (copies figées
#   verif/formal/gen-t6/) --t6-bsv-glue.py--> SysMemG.bsv --bsc--> mkG.v --t6-ns.py--> mkG_ns.v (état suivant du modèle)
#   mkG_ns.v + system.v + FIFO2.v --formal-t6.py--> system_t6.v (miter) --SymbiYosys--> raffinement.
#
# Le miter (verif/formal/t6_link_props.v) applique à chaque cycle du matériel les pas de Kami qui lui correspondent
# (retrait d'une réponse, relais d'une requête, dépôt d'une requête) à l'état du modèle et compare avec l'état suivant
# du matériel ; les propriétés propres de la RAM, du CLINT, de l'émetteur série et du décodage (system.sby) sont dans
# le même fichier. Détail et limites : docs/t6-lien-systemv.md.
#
# Usage : scripts/formal-t6.sh                (dans un clone construit : deps/bedrock2 présent)
#   B=<arbre bedrock2>  OUT=<dossier de travail>  BSC=<bsc>  BSC_LIB=<Verilog de la bibliothèque bsc>
#   GEN=<dossier de mkTop.v> (contrôle du câblage des files ; défaut hw/rtl/generated, sinon verif/formal/gen)
#   SIZES="8 9" (défaut ; "8 9 10" ajoute 1 Kio) : tailles de mémoire (2^lg octets) ; preuve et couverture à chacune, contre-épreuves à la première
#   MUT=0 : sans les contre-épreuves. Tâches SymbiYosys : à la première taille dix-neuf (preuve, couverture et dix-sept
#     contre-épreuves), aux suivantes deux (preuve, couverture)
#   JOBS=3 : tâches SymbiYosys en parallèle (mémoire : environ 1,5 Go par tâche)
set -e
set -o pipefail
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
SIZES=${SIZES:-"8 9"}; JOBS=${JOBS:-3}
mkdir -p "$w"; cd "$w"; rm -rf lg* system.v
echo "== modèle Kami : $(head -1 "$frozen/PROVENANCE.txt")"
# 1. câblage des files dans le mkTop.v engendré : celui de verif/formal/t6_top.v
for l in "assign obtain_rq_get = rqs\$D_OUT ;" "assign RDY_obtain_rq_get = rqs\$EMPTY_N ;" "assign RDY_send_rs_put = rss\$FULL_N ;" \
         "assign rqs\$DEQ = EN_obtain_rq_get ;" "assign rqs\$CLR = 1'b0 ;" "assign rss\$D_IN = send_rs_put ;" \
         "assign rss\$ENQ = EN_send_rs_put ;" "assign rss\$CLR = 1'b0 ;" \
         "FIFO2 #(.width(32'd69), .guarded(1'd1)) rqs(" "FIFO2 #(.width(32'd32), .guarded(1'd1)) rss("; do
  grep -qF -- "$l" "$GEN/mkTop.v" || { echo "ERREUR : câblage de la file introuvable dans $GEN/mkTop.v : $l" >&2; exit 3; }
done
echo "== câblage des files rqs/rss de $GEN/mkTop.v conforme à t6_top.v"
compile_model() { # $1 dossier  $2 SysMem.bsv  [$3 option du glue : --shift] ; produit $1/mkG_ns.v
  mkdir -p "$1"
  python3 "$root/scripts/t6-bsv-glue.py" "$2" "$1/SysMemG.bsv" ${3-}
  ( cd "$1" && "$BSC" -verilog -aggressive-conditions +RTS -K100M -RTS -steps 2000000000 -g mkG -u SysMemG.bsv > bsc.log 2>&1 ) || { grep -i error -A6 "$1/bsc.log" >&2; return 3; }
  python3 "$root/scripts/t6-ns.py" "$1/mkG.v" "$1/mkG_ns.v"
}
# system.v composé (RAM de T13, CLINT, émetteur série), FIFO2 qui expose sa deuxième place
UART=1 UART_DIV=27 python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v
rc=0
first=1
for lg in $SIZES; do
  d=$w/lg$lg; mkdir -p "$d"; cd "$d"
  echo "== taille 2^$lg octets (LGSZW = $((lg - 2))) : bsc ($("$BSC" -v 2>&1 | head -1)) $(date +%T)"
  if [ $first = 1 ] && [ "${MUT-1}" != 0 ]; then
    # contre-épreuve côté modèle : le registre SPI de sélection de puce n'est plus un périphérique du modèle
    sed "s/32'h10024018/32'h10024019/" "$frozen/SysMem_$lg.bsv" > SysMem_mut.bsv
    cmp -s SysMem_mut.bsv "$frozen/SysMem_$lg.bsv" && { echo "mutation du modèle non appliquée" >&2; exit 3; }
    compile_model "$d/m_mut" SysMem_mut.bsv --shift & p2=$!
  fi
  compile_model "$d/m_ok" "$frozen/SysMem_$lg.bsv" --shift || exit 3
  [ -z "${p2-}" ] || wait $p2 || exit 3
  cp m_ok/mkG_ns.v mkG_ns.v
  if [ $first = 1 ] && [ "${EQUIV-1}" != 0 ]; then
    # la forme « décalage » égale la forme d'origine du glue (accès au vecteur par update/indice), pour tout état et toute entrée
    compile_model "$d/m_orig" "$frozen/SysMem_$lg.bsv" || exit 3
    echo "== équivalence forme d'origine / forme décalage à 2^$lg octets $(date +%T)"
    bash "$root/scripts/t6-equiv.sh" m_orig/mkG_ns.v m_ok/mkG_ns.v m_mut/mkG_ns.v "$d/equiv" || rc=1
  fi
  python3 "$root/scripts/formal-t6.py" --fifo2 "$BSC_LIB/FIFO2.v" FIFO2_t6.v
  python3 "$root/scripts/formal-t6.py" --system ../system.v mkG_ns.v system_t6.v
  cp "$root/verif/formal/t6_top.v" .
  sed "s/@LGSZW@/$((lg - 2))/" "$root/verif/formal/t6.sby" > t6.sby
  echo "== sby (preuve, couverture) $(date +%T) (yosys $(yosys -V | cut -d' ' -f2), $(yices-smt2 --version | head -1))"
  sby -f -j "$JOBS" t6.sby 2>&1 | grep -E "^SBY.*(DONE|FAIL|PASS|ERROR|Assert failed|summary: (Elapsed clock|engine|successful)|Reached)|^(ERROR|Error)" | sed 's/^SBY *[0-9:]* //' || rc=$?
  if [ $first = 1 ] && [ "${MUT-1}" != 0 ]; then
    cp m_mut/mkG_ns.v mkG_ns_mut.v
    python3 "$root/scripts/formal-t6.py" --fifo2 --mute-fifo "$BSC_LIB/FIFO2.v" FIFO2_mut.v
    S="python3 $root/scripts/formal-t6.py --system"
    $S --ancienne-ram ../system.v mkG_ns.v system_t6_old.v
    $S --mute-lane ../system.v mkG_ns.v system_t6_lane.v
    $S --clint-mute ../system.v mkG_ns.v system_t6_clint.v
    $S --uart-mute ../system.v mkG_ns.v system_t6_uart.v
    $S --gpio-mute ../system.v mkG_ns.v system_t6_gpio.v
    for i in 0 1 2 3 4 5 6 7 8 9; do $S --drop=$i ../system.v mkG_ns.v system_t6_drop$i.v >/dev/null; done
    sed "s/@LGSZW@/$((lg - 2))/" "$root/verif/formal/t6_mut.sby" > t6_mut.sby
    echo "== sby (contre-épreuves) $(date +%T)"
    sby -f -j "$JOBS" t6_mut.sby 2>&1 | grep -E "^SBY.*(DONE|ERROR)|^(ERROR|Error)" | sed 's/^SBY *[0-9:]* //' || rc=$?
  fi
  echo "== résumé 2^$lg octets"
  for x in t6_t6_* t6_mut_t6_*; do test -d "$x" && printf "%-18s %s\n" "$x" "$(grep -h "DONE" "$x/logfile.txt" 2>/dev/null | tail -1 | sed 's/^SBY *[0-9:]* //')"; done
  first=0; cd "$w"
done
exit $rc
