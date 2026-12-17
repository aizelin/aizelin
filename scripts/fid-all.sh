#!/bin/bash
# T3 fidélité : miter de chaque règle (RULES="r1 r2 ..." pour un sous-ensemble), un résumé par règle.
set -o pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
bad=0
for r in ${RULES:-modifyPc wrongEpoch decodeLd decodeSt decodeNm execBypass execNm reqLd reqSt reqLdF reqStF repLd repLdZ repSt wbNm wbNmZ pgmInitRq pgmInitRqEnd pgmInitRs pgmInitRsEnd instFetchRq instFetchRs instFetchRsIgnore irqSample}; do
  o=$(T=${T:-900} bash "$ROOT/scripts/fid-miter.sh" "$r" 2>&1 | grep -oE 'DONE \([A-Z]+|failed assertion [^ ]*|ERROR.*|Traceback|KeyError.*|AssertionError.*' | head -2 | tr '\n' ' ') || true
  echo "== $r : $o"
  case "$o" in "DONE (PASS "*) ;; *) bad=$((bad + 1));; esac   # tout autre verdict (FAIL, ERROR, rien) est un échec
done
echo "fid-all : $bad règle(s) sans DONE (PASS)"
[ "$bad" -eq 0 ]
