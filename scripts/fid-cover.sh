#!/bin/bash
# T3, palier 20 : non-vacuité des miters de fidélité. Pour chaque règle, le miter de formal-fid.py est écrit avec
# FID_COVER=1 (une instruction « cover » pour la garde, pour chaque branche conditionnelle des assertions et pour
# chaque registre que Kami écrit) et SymbiYosys en mode cover, profondeur 1, doit atteindre chacune : sans cela, une
# hypothèse ou une garde trop forte rendrait des assertions vides.
#   FID=<dossier de travail, défaut ~/fid-dev>  REF=<références, défaut $FID/ref3>  RULES="r1 r2 ..."  T=<délai par règle>
# Sortie : une ligne par règle (« atteintes a/n »), et code de retour 1 si une seule instruction n'est pas atteinte.
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FID=${FID:-$HOME/fid-dev}; export REF=${REF:-$FID/ref3}; OUTD=${OUTD:-$FID/cover}; mkdir -p "$OUTD"
rc=0
for r in ${RULES:-modifyPc wrongEpoch decodeLd decodeSt decodeNm execBypass execNm reqLd reqSt reqLdF reqStF repLd repLdZ repSt wbNm wbNmZ pgmInitRq pgmInitRqEnd pgmInitRs pgmInitRsEnd instFetchRq instFetchRs instFetchRsIgnore irqSample}; do
  FID_COVER=1 OUTD=$OUTD T=${T:-1200} bash "$ROOT/scripts/fid-miter.sh" "$r" > /dev/null 2>&1
  d=$OUTD/m_$r
  n=$(grep -cE '^ *c_[A-Za-z0-9_]+: cover' "$d/fid_miter_$r.v")
  a=$(grep -oE 'Reached cover statement at [^ ]*c_[A-Za-z0-9_]+' "$d/sby.log" | sort -u | wc -l)
  st=$(grep -oE 'DONE \([A-Z]+' "$d/sby.log" | head -1)
  manq=$(grep -oE 'Unreached cover statement at [^ ]*c_[A-Za-z0-9_]+' "$d/sby.log" | sed 's/.*\.//' | sort -u | tr '\n' ' ')
  echo "== $r : atteintes $a/$n ${st:-sans verdict} ${manq:+non atteintes : $manq}"
  { [ "$a" = "$n" ] && [ "$n" -gt 0 ] && [ "$st" = "DONE (PASS" ]; } || rc=1
done
exit $rc
