#!/bin/bash
# T3 fidélité : miter de chaque règle (RULES="r1 r2 ..." pour un sous-ensemble), un résumé par règle.
ROOT=$(cd "$(dirname "$0")/.." && pwd)
for r in ${RULES:-modifyPc wrongEpoch decodeLd decodeSt decodeNm execBypass execNm reqLd reqSt reqLdF reqStF repLd repLdZ repSt wbNm wbNmZ pgmInitRq pgmInitRqEnd pgmInitRs pgmInitRsEnd instFetchRq instFetchRs instFetchRsIgnore irqSample}; do
  echo "== $r : $(T=${T:-900} bash "$ROOT/scripts/fid-miter.sh" "$r" 2>&1 | grep -oE 'DONE \([A-Z]+|failed assertion [^ ]*|ERROR.*|Traceback|KeyError.*|AssertionError.*' | head -2 | tr '\n' ' ')"
done
