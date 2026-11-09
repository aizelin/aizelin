#!/bin/bash
# T3, palier 20 : non-vacuité des miters de fidélité. Pour chaque règle, le miter de formal-fid.py est écrit avec
# FID_COVER=1 : pour la garde, chaque branche conditionnelle des assertions et chaque registre que Kami écrit, un
# « c_<cas> : cover (G et cas) » (G : garde du miter, avec la disponibilité des files de l'environnement et la garde
# supplémentaire de la BRAM) et son double « k_<cas> : cover (garde de Kami et cas vu de Kami) ». SymbiYosys en mode
# cover, profondeur 1. Le mode cover s'arrête au premier cas inatteignable sans examiner les suivants : on relance sans
# les cas déjà décidés (atteints ou non) jusqu'à les avoir tous décidés (smtbmc --keep-going ne convient pas : il tient
# ensuite pour vraies les assertions déjà réfutées, et le résultat dépend de l'ordre).
# Verdict : un c_<cas> inatteignable est accepté seulement si k_<cas> l'est aussi (le vide vient de Kami : file que la
# règle vide toujours, méthode toujours appelée...) ; si k_<cas> est atteint, ce sont les contraintes du miter qui
# rendent l'assertion vide, et le contrôle échoue, sauf exception nommée dans EXC. Seule exception : readVal_d de
# pgmInitRs et pgmInitRsEnd, que la garde supplémentaire !proc_m1_readRq du Verilog exclut (raffinement de
# docs/t3-fidelite-cadrage.md §5.4 : dans ces états mkTop ne tire pas la règle, ce que a_guard affirme, et ils ne sont
# pas atteignables). Les hypothèses (assume) contraignent aussi le côté Kami : ce contrôle ne les voit pas ; c'est
# scripts/fid-miter-audit.py qui n'admet que la lecture de la BRAM, sur une entrée libre.
#   FID=<dossier de travail, défaut ~/fid-dev>  REF=<références, défaut $FID/ref3>  RULES="r1 r2 ..."  T=<délai par appel>
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FID=${FID:-$HOME/fid-dev}; export REF=${REF:-$FID/ref3}; OUTD=${OUTD:-$FID}/cover; mkdir -p "$OUTD"
export PATH=$HOME/formal-tools/inst/bin:$PATH
EXC=" pgmInitRs:readVal_d pgmInitRsEnd:readVal_d "
rc=0
for r in ${RULES:-modifyPc wrongEpoch decodeLd decodeSt decodeNm execBypass execNm reqLd reqSt reqLdF reqStF repLd repLdZ repSt wbNm wbNmZ pgmInitRq pgmInitRqEnd pgmInitRs pgmInitRsEnd instFetchRq instFetchRs instFetchRsIgnore irqSample}; do
  FID_COVER=1 OUTD=$OUTD T=${T:-1200} bash "$ROOT/scripts/fid-miter.sh" "$r" > /dev/null 2>&1
  d=$OUTD/m_$r; v=$d/fid_miter_$r.v; rm -f "$d/sby.all.log"
  tous=$(grep -oE '^ *[ck]_[A-Za-z0-9_]+:' "$v" | tr -d ' :' | sort -u)
  att=""; non=""; err=""; tours=0
  while :; do
    tours=$((tours + 1)); cat "$d/sby.log" >> "$d/sby.all.log"
    st=$(grep -oE 'DONE \([A-Z]+' "$d/sby.log" | head -1)
    case "$st" in "DONE (PASS"|"DONE (FAIL") ;; *) err="appel $tours : ${st:-sans verdict}"; break ;; esac
    a1=$(grep -oE 'reached cover statement [^ ]*\.[ck]_[A-Za-z0-9_]+' "$d/sby.log" | sed 's/.*\.//')
    n1=$(grep -oE 'Unreached cover statement at [ck]_[A-Za-z0-9_]+' "$d/sby.log" | sed 's/.*at //')
    [ -z "$a1$n1" ] && { err="appel $tours : aucun cas décidé"; break; }
    att="$att $a1"; non="$non $n1"
    reste=$(comm -23 <(echo "$tous") <(echo $att $non | tr ' ' '\n' | sort -u))
    [ -z "$reste" ] && break
    for c in $a1 $n1; do sed -i "/^ *$c:/d" "$v"; done
    (cd "$d" && timeout "${T:-1200}" sby -f m.sby > sby.log 2>&1)
  done
  att=$(echo $att | tr ' ' '\n' | sort -u | grep .); non=$(echo $non | tr ' ' '\n' | sort -u | grep .)
  cas=$(echo "$tous" | grep '^c_' | sed 's/^c_//')
  n=$(echo "$cas" | grep -c .); a=$(echo "$att" | grep -c '^c_')
  ligne=""
  for c in $(echo "$non" | grep '^c_' | sed 's/^c_//'); do
    if echo "$non" | grep -qx "k_$c"; then ligne="$ligne $c(vide chez Kami)"
    else case "$EXC" in *" $r:$c "*) ligne="$ligne $c(garde supplémentaire, §5.4)";; *) ligne="$ligne $c(ATTEINT CHEZ KAMI)"; rc=1;; esac; fi
  done
  echo "== $r : atteints $a/$n en $tours appel(s)${ligne:+ ; non atteints :$ligne}${err:+ ; ERREUR $err}"
  [ -n "$err" ] && rc=1
done
exit $rc
