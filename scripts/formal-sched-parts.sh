#!/bin/bash
# Ordonnanceur de bsc (T3) : la preuve de formal-sched.sh découpée en une assertion par tâche (formal-sched.py --only=ID).
# Chaque tâche ne garde que le cône d'influence de son assertion : yices ne conclut pas sur le miter entier (docs/t3-ordonnanceur.md).
#
# Usage : scripts/formal-sched-parts.sh
#   GEN, ORDER, OUT, FORMAL_TOOLS comme formal-sched.sh ; JOBS=<tâches en parallèle> (défaut 2) ;
#   TMO=<secondes de yices par tâche> (défaut 600), puis SAT_TMO=<secondes du SAT de Yosys> (défaut 3600) sur celles que yices
#   ne finit pas (NOSAT=1 : sans ce repli) ; MUTE=1 : contre-épreuve (--mute-sched), au moins une tâche doit échouer ;
#   PARTS="B:proc_m10_pc A:proc_m12_execNm ..." (défaut : toutes) ; ENGINE="smtbmc yices" (abc bmc3 refuse un réseau combinatoire).
# Résultat : $OUT/parts.txt, une ligne « verdict durée assertion [solveur] » par tâche (PASS, FAIL, TIMEOUT) ; code de sortie 1
# si une tâche n'est pas PASS (hors MUTE).
set -e
set -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
# un seul lancement lourd à la fois, avec mémoire libre suffisante (BUILD_LOCK=0 pour s'en passer)
if [ "${BUILD_LOCK-1}" != 0 ]; then . "$root/scripts/build-lock.sh"; build_lock_or_exit formal-sched-parts; fi
w=${OUT:-$root/tmp/formal-sched-parts}
FORMAL_TOOLS=${FORMAL_TOOLS:-$HOME/formal-tools/inst}
export PATH=$FORMAL_TOOLS/bin:$PATH
FROZEN=$root/verif/formal/gen
if [ -z "${GEN-}" ]; then GEN=$root/hw/rtl/generated; [ -f "$GEN/mkTop.v" ] || GEN=$FROZEN; fi
if [ -z "${ORDER-}" ]; then ORDER=$GEN/mkTop.sched; [ -f "$ORDER" ] || ORDER=$FROZEN/mkTop.order; fi
JOBS=${JOBS:-2}; TMO=${TMO:-600}; SAT_TMO=${SAT_TMO:-3600}; ENGINE=${ENGINE:-smtbmc yices}
mkdir -p "$w"; cd "$w"; rm -rf p_* parts.txt base
python3 "$root/scripts/formal-sched.py" --list-parts "$GEN/mkTop.v" "$ORDER" base > parts.list
cp "$root/verif/formal/fifo2_ns.v" "$root/verif/formal/bram_ns.v" base/
parts=${PARTS:-$(cat parts.list)}
cat > base/one.sby <<EOF
[options]
mode bmc
depth 1
[engines]
$ENGINE
[script]
read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v mkTop_ns.v sched_miter.v
prep -flatten -top sched_miter
opt -full
[files]
fifo2_ns.v
bram_ns.v
mkTop_ns.v
sched_miter.v
EOF
one() {
  id=$1; d=p_$(echo "$id" | tr -c 'A-Za-z0-9_\n' '_')
  mkdir -p "$d"; cp base/fifo2_ns.v base/bram_ns.v base/mkTop_ns.v base/one.sby "$d/"
  python3 "$root/scripts/formal-sched.py" ${MUTE:+--mute-sched} --only="$id" "$GEN/mkTop.v" "$ORDER" "$d" >/dev/null
  rm -rf "$d/one"; s=$(date +%s)
  if (cd "$d" && timeout "$TMO" sby -f one.sby >out.txt 2>&1); then v=PASS; else
    if grep -q "Status: failed\|DONE (FAIL" "$d/one/logfile.txt" 2>/dev/null; then v=FAIL; else v=TIMEOUT; fi; fi
  e=yices
  if [ "$v" = TIMEOUT ] && [ -z "${NOSAT-}" ]; then
    # repli : le SAT (minisat) de Yosys conclut sur les assertions que yices ne finit pas (pc, BTB, files de correction) ;
    # le registre factice f_tick (réservé à ABC) est retiré, sat n'accepte pas de $dff
    e=sat
    (cd "$d" && timeout $((SAT_TMO + 100)) yosys -q -l sat.log -p "read_verilog -formal -sv -DBSV_NO_INITIAL_BLOCKS fifo2_ns.v bram_ns.v mkTop_ns.v sched_miter.v; prep -flatten -top sched_miter; opt -full; delete t:\$dff; opt_clean; chformal -lower; sat -verify -prove-asserts -set-assumes -timeout $SAT_TMO" >/dev/null 2>&1) || true
    if grep -q "no model found: SUCCESS" "$d/sat.log" 2>/dev/null; then v=PASS
    elif grep -q "model found: FAIL" "$d/sat.log" 2>/dev/null; then v=FAIL; fi
  fi
  printf "%s %ds %s [%s]\n" "$v" $(( $(date +%s) - s )) "$id" "$e" >> parts.txt
}
export -f one; export root GEN ORDER TMO SAT_TMO NOSAT w MUTE
echo $parts | tr ' ' '\n' | xargs -P "$JOBS" -I{} bash -c 'one {}'
echo "== $(grep -c '^PASS' parts.txt) PASS, $(grep -c '^FAIL' parts.txt) FAIL, $(grep -c '^TIMEOUT' parts.txt) TIMEOUT"
sort parts.txt
[ -n "${MUTE-}" ] || ! grep -qv '^PASS' parts.txt
