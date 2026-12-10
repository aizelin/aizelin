#!/bin/bash
# T3 fidélité : mkTop_ns.v (fonction d'état suivant de mkTop.v, scripts/formal-sched.py de l'ordonnanceur) dans
# $FID/ns, avec ses modules annexes (files, BRAM).
#   FID=<dossier de travail, défaut ~/fid-dev>   SCHED=<dossier de formal-sched.py, fifo2_ns.v, bram_ns.v et
#   mkTop.order ; défaut : le dépôt s'il les a (verif/formal/), sinon $FID/sched>
set -e
set -o pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FID=${FID:-$HOME/fid-dev}
if [ -z "$SCHED" ]; then if [ -f "$ROOT/scripts/formal-sched.py" ]; then SCHED=$ROOT/scripts; else SCHED=$FID/sched; fi; fi
ORDER=$ROOT/verif/formal/gen/mkTop.order; [ -f "$ORDER" ] || ORDER=$SCHED/mkTop.order
AUX=$ROOT/verif/formal; [ -f "$AUX/fifo2_ns.v" ] || AUX=$SCHED
mkdir -p "$FID/ns"; cd "$FID/ns"
python3 "$SCHED/formal-sched.py" "$ROOT/verif/formal/gen/mkTop.v" "$ORDER" . | tail -3
cp "$AUX/fifo2_ns.v" "$AUX/bram_ns.v" .
ls
