#!/bin/bash
# Vérification formelle de system.v (écart T6 de docs/tcb.md) avec SymbiYosys + yices (~/formal-tools, voir
# scripts/eqy-env.sh) : la RAM équivaut à une mémoire d'octets (sémantique de la mémoire de Kami, toute suite de
# requêtes, toute image initiale, taille déployée), le CLINT et l'émetteur série font ce que disent leurs en-têtes,
# le décodage du système répond une fois et une seule à chaque requête RAM ou MMIO connue ; contre-épreuve : la RAM
# d'avant T13 est réfutée. Détail : docs/t6-system-formel.md.
#
# Second volet (verif/formal/top.sby) si le Verilog engendré est là (GEN, défaut hw/rtl/generated, sortie de
# scripts/regen-verilog.sh) : les files FIFO2 de la bibliothèque de bsc (Top.bsv) sont des files en ordre, et le
# processeur engendré respecte le protocole que system.v suppose (une réponse par requête, jamais de file débordée,
# une requête en vol après le chargement initial, chargement initial en lectures RAM) ; enfin la composition du vrai
# system.v et du vrai mkTop, où les hypothèses de chaque côté sur l'autre deviennent des assertions ; et l'étage
# d'exécution inliné dans mkTop.v (LUI, AUIPC, JAL/JALR, OP-IMM, OP avec l'extension M) et l'étage de décodage (classe,
# destination, adresses, octets, opérandes), l'étage mémoire (requêtes, valeur chargée, pc suivant) et l'étage de fetch
# (requête d'instruction, prédiction, correction du pc, BTB) et le contrôle du pipeline (passage direct, époques, une règle
# par cycle, fautes sans requête), le retrait sans trap (registre, pc suivant, correction) et l'entrée en trap au retrait
# (interruptions, désalignement, ecall/ebreak, mret, illégale : mepc, mcause, mtval, mstatus, mtvec) et les instructions
# CSR (lecture, écriture filtrée, permissions, carte des CSR existantes) égalent la sémantique de l'ISA, les règles de Kami
# et la spécification privilégiée (T3, top_exec_prove, top_dec_prove, top_mem_prove, top_fetch_prove, top_ctl_prove,
# top_wb_prove, top_trap_prove, top_csr_prove ; l'enveloppe M compilée à part : formal-m.sh).
#
# Usage : scripts/formal-system.sh            (dans un clone construit : deps/bedrock2 présent)
#   B=<arbre bedrock2>  OUT=<dossier de travail>  UART_DIV=<cycles par bit>  TASKS="ram_prove ..." (sous-ensemble)
#   GEN=<dossier de mkTop.v>  BSC_LIB=<Verilog de la bibliothèque bsc, défaut ~/bsc-src/inst/lib/Verilog>
#     (défauts : hw/rtl/generated et ~/bsc-src s'ils existent, sinon la copie figée verif/formal/gen/, celle que la CI
#      vérifie ; quand les deux existent et diffèrent, le script le signale et échoue : rafraîchir la copie figée)
#   RAPIDE=1 : omet les tâches de plus d'une minute de top.sby (top_mem_*, top_wb_*) — la CI légère
#   LONG=1 : ajoute top_csr_rf1..7 (les autres registres inchangés par une instruction CSR, forme par forme, ABC, longues)
#   Sortie : OUT/system_formal.v, OUT/system_old.v, OUT/system_<tâche>/ (journaux et traces sby), OUT/top_<tâche>/,
#   résumé sur stdout.
set -e
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
B=${B:-$root/deps/bedrock2}
w=${OUT:-$root/tmp/formal}
FORMAL_TOOLS=${FORMAL_TOOLS:-$HOME/formal-tools/inst}
export PATH=$FORMAL_TOOLS/bin:$PATH
for t in sby yosys yices-smt2 python3; do command -v $t >/dev/null || { echo "outil absent : $t" >&2; exit 2; }; done
test -f "$B/processor/integration/system.v" || { echo "system.v introuvable sous $B" >&2; exit 2; }
mkdir -p "$w"; cd "$w"
echo "== system.v composé (fix-system-ram.py, UART=1, DIV=${UART_DIV:-27}) $(date +%T)"
UART=1 UART_DIV=${UART_DIV:-27} python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v
python3 "$root/scripts/formal-system.py" system.v system_formal.v
python3 "$root/scripts/formal-system.py" --ancienne-ram system.v system_old.v
python3 "$root/scripts/formal-system.py" --clint-mute system.v system_clint_mut.v
python3 "$root/scripts/formal-system.py" --uart-mute system.v system_uart_mut.v
cp "$root/verif/formal/mkTop_stub.v" "$root/verif/formal/system.sby" .
echo "== sby $(date +%T) (yosys $(yosys -V | cut -d' ' -f2), $(yices-smt2 --version | head -1))"
rc=0
# les tâches demandées (TASKS) qui appartiennent au fichier sby donné ; toutes si TASKS est vide
tasks_of() { local f=$1 t; [ -z "${TASKS-}" ] && { echo all; return; }
  for t in $TASKS; do sed -n '/^\[tasks\]/,/^$/p' "$f" | grep -x "$t" >/dev/null && echo "$t"; done; return 0; }
run_sby() { local f=$1; local sel; sel=$(tasks_of "$f"); [ -z "$sel" ] && return 0
  if [ "$sel" = all ]; then sel=$(sed -n '/^\[tasks\]/,/^$/p' "$f" | grep -v "^\[\|^$")
    [ "${LONG-0}" = 1 ] || sel=$(echo "$sel" | grep -v "^top_csr_rf")   # top_csr_rf1..7 : ABC, longues, avec LONG=1
    [ "${RAPIDE-0}" = 1 ] && sel=$(echo "$sel" | grep -v "^top_mem_\|^top_wb_"); fi   # RAPIDE=1 : rien au-delà d'une minute
  # shellcheck disable=SC2086
  local o=sby-$(basename "$f").out; sby -f "$f" $sel > "$o" 2>&1 || rc=$?   # le code de sby est le verdict
  { grep -E "^SBY.*(DONE|FAIL|PASS|ERROR|Assert|Assume|summary|BMC|induction|Checking|Writing|Cover|Reached)|^(ERROR|Error)" "$o" || true; } | sed 's/^SBY *[0-9:]* //'; return 0; }
run_sby system.sby
# second volet : files de Top.bsv et protocole du processeur engendré
FROZEN=$root/verif/formal/gen   # copie figée du Verilog engendré et de la bibliothèque de bsc (CI) : verif/formal/gen/README.fr.md
if [ -z "${GEN-}" ]; then GEN=$root/hw/rtl/generated; [ -f "$GEN/mkTop.v" ] || GEN=$FROZEN; fi
if [ -z "${BSC_LIB-}" ]; then BSC_LIB=$HOME/bsc-src/inst/lib/Verilog; [ -f "$BSC_LIB/FIFO2.v" ] || BSC_LIB=$FROZEN; fi
for f in mkTop.v mkBramInst.v; do   # la copie figée doit suivre le Verilog engendré, sinon la CI vérifie un autre matériel
  if [ "$GEN" != "$FROZEN" ] && [ -f "$GEN/$f" ] && ! cmp -s "$GEN/$f" "$FROZEN/$f"; then
    echo "== ERREUR : $FROZEN/$f diffère de $GEN/$f : rafraîchir la copie figée (cp $GEN/{mkTop.v,mkBramInst.v,PROVENANCE.txt} $FROZEN/)"; rc=1; fi
done
for f in FIFO2.v RegFile.v; do
  if [ "$BSC_LIB" != "$FROZEN" ] && [ -f "$BSC_LIB/$f" ] && ! cmp -s "$BSC_LIB/$f" "$FROZEN/$f"; then
    echo "== ERREUR : $FROZEN/$f diffère de $BSC_LIB/$f : rafraîchir la copie figée"; rc=1; fi
done
if [ -f "$GEN/mkTop.v" ] && [ -f "$BSC_LIB/FIFO2.v" ]; then
  echo "== Verilog engendré : $GEN ($(sha256sum "$GEN/mkTop.v" | cut -c1-16)…, $(head -1 "$GEN/PROVENANCE.txt" 2>/dev/null))"
  python3 "$root/scripts/formal-system.py" --fifo2 "$BSC_LIB/FIFO2.v" FIFO2_formal.v
  python3 "$root/scripts/formal-system.py" --fifo2 --fifo2-mute "$BSC_LIB/FIFO2.v" FIFO2_mut.v
  python3 "$root/scripts/formal-system.py" --mktop "$GEN/mkTop.v" mkTop_formal.v
  python3 "$root/scripts/formal-system.py" --mktop --cover "$GEN/mkTop.v" mkTop_cover.v
  python3 "$root/scripts/formal-system.py" --mktop --mute-rs "$GEN/mkTop.v" mkTop_mut_rs.v
  python3 "$root/scripts/formal-system.py" --mktop --mute-stall "$GEN/mkTop.v" mkTop_mut_stall.v
  # composition : le vrai system.v avec le vrai mkTop, hypothèses des deux côtés devenues assertions
  python3 "$root/scripts/formal-system.py" --compose system.v system_full.v
  python3 "$root/scripts/formal-system.py" --mktop --compose "$GEN/mkTop.v" mkTop_full.v
  python3 "$root/scripts/formal-system.py" --mktop --compose --mute-rs "$GEN/mkTop.v" mkTop_full_mut.v
  # étage d'exécution inliné dans mkTop.v (T3 : LUI, AUIPC, JAL/JALR, OP-IMM, OP avec M ; voir aussi scripts/formal-m.sh)
  python3 "$root/scripts/formal-system.py" --mktop --exec-inline "$GEN/mkTop.v" mkTop_exec.v
  python3 "$root/scripts/formal-system.py" --mktop --exec-inline --mute-exec "$GEN/mkTop.v" mkTop_exec_mut.v
  # étage de décodage inliné dans mkTop.v (T3 : classe, destination, adresses, octets, opérandes)
  python3 "$root/scripts/formal-system.py" --mktop --dec-inline "$GEN/mkTop.v" mkTop_dec.v
  python3 "$root/scripts/formal-system.py" --mktop --dec-inline --mute-dec "$GEN/mkTop.v" mkTop_dec_mut.v
  # étage mémoire inliné dans mkTop.v (T3 : requêtes émises, mise en attente, valeur chargée, pc suivant)
  python3 "$root/scripts/formal-system.py" --mktop --mem-inline "$GEN/mkTop.v" mkTop_mem.v
  python3 "$root/scripts/formal-system.py" --mktop --mem-inline --mute-mem "$GEN/mkTop.v" mkTop_mem_mut.v
  # étage de fetch inliné dans mkTop.v (T3 : requête d'instruction, f2d, prédiction, correction du pc, BTB)
  python3 "$root/scripts/formal-system.py" --mktop --fetch-inline "$GEN/mkTop.v" mkTop_fetch.v
  python3 "$root/scripts/formal-system.py" --mktop --fetch-inline --mute-fetch "$GEN/mkTop.v" mkTop_fetch_mut.v
  # contrôle du pipeline inliné dans mkTop.v (T3 : passage direct, époques, une règle par cycle, fautes sans requête)
  python3 "$root/scripts/formal-system.py" --mktop --ctl-inline "$GEN/mkTop.v" mkTop_ctl.v
  python3 "$root/scripts/formal-system.py" --mktop --ctl-inline --mute-ctl "$GEN/mkTop.v" mkTop_ctl_mut.v
  # retrait sans trap inliné dans mkTop.v (T3 : registre de destination, pc suivant de l'ISA, correction)
  python3 "$root/scripts/formal-system.py" --mktop --wb-inline "$GEN/mkTop.v" mkTop_wb.v
  python3 "$root/scripts/formal-system.py" --mktop --wb-inline --mute-wb "$GEN/mkTop.v" mkTop_wb_mut.v
  # entrée en trap au retrait, inlinée dans mkTop.v (T3 : interruptions, désalignement, ecall/ebreak, mret, illégale)
  python3 "$root/scripts/formal-system.py" --mktop --trap-inline "$GEN/mkTop.v" mkTop_trap.v
  python3 "$root/scripts/formal-system.py" --mktop --trap-inline --mute-trap "$GEN/mkTop.v" mkTop_trap_mut.v
  # PMP des données, inlinée dans mkTop.v (T3 : requête permise, faute de cause 5/7 ≡ PmpSpec.pmp_ok avec le mode effectif MPRV)
  python3 "$root/scripts/formal-system.py" --mktop --pmpd-inline "$GEN/mkTop.v" mkTop_pmpd.v
  python3 "$root/scripts/formal-system.py" --mktop --pmpd-inline --mute-pmpd "$GEN/mkTop.v" mkTop_pmpd_mut.v
  # instructions CSR au retrait, inlinées dans mkTop.v (T3 : lecture, écriture filtrée, permissions, carte des CSR)
  python3 "$root/scripts/formal-system.py" --mktop --csr-inline "$GEN/mkTop.v" mkTop_csr.v
  python3 "$root/scripts/formal-system.py" --mktop --csr-inline --mute-csr "$GEN/mkTop.v" mkTop_csr_mut.v
  # invariant des époques, par induction (T3)
  python3 "$root/scripts/formal-system.py" --mktop --epoch-inline "$GEN/mkTop.v" mkTop_epoch.v
  python3 "$root/scripts/formal-system.py" --mktop --epoch-inline --mute-epoch "$GEN/mkTop.v" mkTop_epoch_mut.v
  # borne en cycles entre deux retraits, par induction (T14), seule puis avec le vrai system.v
  python3 "$root/scripts/formal-system.py" --mktop --gap-inline "$GEN/mkTop.v" mkTop_gap.v
  python3 "$root/scripts/formal-system.py" --mktop --gap-inline --compose "$GEN/mkTop.v" mkTop_gap_full.v
  cp "$BSC_LIB/FIFO2.v" FIFO2.v
  cp "$BSC_LIB/RegFile.v" "$GEN/mkBramInst.v" "$root/verif/formal/top.sby" .
  run_sby top.sby
else
  echo "== pas de Verilog engendré sous $GEN (ou FIFO2.v absent de $BSC_LIB) : volet Top.bsv/mkTop non lancé"; rc=1
fi
echo "== résumé"
for d in system_* top_*; do test -d "$d" && printf "%-20s %s\n" "$d" "$(grep -h "DONE\|^summary: \(Elapsed\|engine\)" "$d/logfile.txt" 2>/dev/null | tail -1 | sed 's/^SBY *[0-9:]* //')"; done
exit $rc
