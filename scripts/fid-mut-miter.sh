#!/bin/bash
# T3, palier 20 : contre-épreuves du branchement des miters de fidélité (scripts/formal-fid.py, FID_MUT). Chaque mutant
# fausse le miter, pas la référence : correspondance registre de Kami <-> registre de mkTop (bit de présence d'une file
# pris en bas, deux registres de même largeur échangés), hypothèse de lecture de la mémoire programme, garde
# supplémentaire de la BRAM, conventions de comparaison (élément d'une file vide, mtip, résultat M de execNm). Chaque
# mutant doit être réfuté : une assertion échoue. La règle choisie doit lire ce que le mutant fausse (execNm ne lit ni
# eEpoch ni stall ; seul instFetchRq lit le port de lecture de la BRAM, instFetchRs lit le registre de réponse).
#   FID=<dossier de travail, défaut ~/fid-dev>  REF=<références, défaut $FID/ref3>  T=<délai par miter>
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FID=${FID:-$HOME/fid-dev}; export REF=${REF:-$FID/ref3}
rc=0
mut() {  # mutant, règle
  local m=$1 r=$2 d=$FID/mutm/${1//:/_}
  mkdir -p "$d"
  FID_MUT=$m OUTD=$d T=${T:-1200} bash "$ROOT/scripts/fid-miter.sh" "$r" > /dev/null 2>&1
  local o; o=$(grep -oE 'DONE \([A-Z]+|Assert failed in [^ ]*|ERROR.*' "$d/m_$r/sby.log" | sed 's/Assert failed in .*\./échec /' | sort -u | tr '\n' ' ')
  echo "== $m ($r) : ${o:-sans verdict}"
  case "$o" in *"DONE (FAIL"*) ;; *) rc=1 ;; esac
}
mut fullbas:f2d instFetchRs
mut fullbas:d2e decodeNm
mut fullbas:w2d wbNm
mut fullbas:e2w execNm
mut permute:fEpoch:pcUpdated modifyPc
mut permute:eEpoch:stall wrongEpoch
mut permute:pinitRqOfs:pinitRsOfs pgmInitRq
mut permute:full_f2d:full_d2e decodeNm
mut sansgarde pgmInitRs
mut bramdecal instFetchRq
mut eltsansfull decodeNm
mut mtip modifyPc
mut sansism execNm
# contre-épreuve de la non-vacuité (scripts/fid-cover.sh) : garde du miter rendue trop forte (f2d supposée vide) ;
# fid-cover.sh doit la signaler (cas atteints chez Kami, pas dans le miter)
o=$(FID_MUT=vide:f2d OUTD=$FID/mutm/vide_f2d RULES=decodeNm T=${T:-1200} bash "$ROOT/scripts/fid-cover.sh"); c=$?
echo "== vide:f2d (decodeNm, non-vacuité) : $(echo "$o" | grep -o 'ATTEINT CHEZ KAMI' | wc -l) cas signalés, rc=$c"
[ "$c" = 1 ] && echo "$o" | grep -q 'ATTEINT CHEZ KAMI' || rc=1
exit $rc
