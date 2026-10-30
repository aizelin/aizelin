#!/bin/bash
# Vérification formelle de system.v (écart T6 de docs/tcb.md) avec SymbiYosys + yices (~/formal-tools, voir
# scripts/eqy-env.sh) : la RAM équivaut à une mémoire d'octets (sémantique de la mémoire de Kami, toute suite de
# requêtes, toute image initiale, taille déployée), le CLINT et l'émetteur série font ce que disent leurs en-têtes,
# le décodage du système répond une fois et une seule à chaque requête RAM ou MMIO connue ; contre-épreuve : la RAM
# d'avant T13 est réfutée. Détail : docs/t6-system-formel.md.
#
# Usage : scripts/formal-system.sh            (dans un clone construit : deps/bedrock2 présent)
#   B=<arbre bedrock2>  OUT=<dossier de travail>  UART_DIV=<cycles par bit>  TASKS="ram_prove ..." (sous-ensemble)
#   Sortie : OUT/system_formal.v, OUT/system_old.v, OUT/system_<tâche>/ (journaux et traces sby), résumé sur stdout.
set -e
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
# shellcheck disable=SC2086
sby -f system.sby ${TASKS-} 2>&1 | grep -E "^SBY.*(DONE|FAIL|PASS|ERROR|Assert|Assume|summary|BMC|induction|Checking|Writing|Cover)|^(ERROR|Error)" | sed 's/^SBY [0-9:]* //' || rc=${PIPESTATUS[0]}
echo "== résumé"
for d in system_*; do test -d "$d" && printf "%-20s %s\n" "$d" "$(grep -h "DONE\|^summary: \(Elapsed\|engine\)" "$d/logfile.txt" 2>/dev/null | tail -1 | sed 's/^SBY [0-9:]* //')"; done
exit $rc
