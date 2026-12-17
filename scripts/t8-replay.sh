#!/bin/bash
# Rejeu complet de T8 sur une tête donnée (la machine de calcul secondaire ou local) : clone neuf à la tête, puis scripts/t8-validate.sh.
# Usage : scripts/t8-replay.sh <commit> [racine-bedrock2]    Variables : CCDIR (défaut ~/compcert-dump), WORK (défaut ~/t8-replay),
#   MEMKB (plafond mémoire virtuelle, défaut 14000000 = ~11,4 Go : Rocq a échoué en silence à 6,5 Go), TMAX (secondes, défaut 14400).
# Sur la machine de calcul secondaire : lancer avec ~/bl.sh <Go> pour la borne de mémoire globale et réserver via ~/coord/claim.sh ; finir avant ~21:30.
set -e
set -o pipefail
ulimit -c 0                              # pas de vidage mémoire (C: plein)
head=${1:?commit}
B=${2:-$HOME/repro-e5fd499/deps/bedrock2}
export KB=${KB:-$HOME/repro-e5fd499-out/kb}   # .vo du noyau, à plat (AbsKernel.vo, K*.vo)
W=${WORK:-$HOME/t8-replay}
src="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
rm -rf "$W"; mkdir -p "$W"
git clone -q "$src" "$W/repo"
(cd "$W/repo" && git checkout -q "$head")
python3 "$W/repo/scripts/t8-order.py" | tail -1      # 0 violation exigé
python3 "$W/repo/scripts/check-docs.py" | tail -1
rc=0
CCDIR=${CCDIR:-$HOME/compcert-dump} OUT="$W/out" \
  GARDE_DELAI="${TMAX:-14400}" python3 "$W/repo/scripts/rocq-guard.py" "${MEMKB:-12000000}" bash "$W/repo/scripts/t8-validate.sh" "$B" > "$W/validate.log" 2>&1 || rc=$?
echo "validate rc=$rc ($W/validate.log ; relevés $W/out/rocq/T8Assump.log, T8Assump2.log)"
exit $rc
