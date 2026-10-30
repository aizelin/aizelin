#!/bin/bash
# Aizelin Lab : simule l'image de la démo sur le RTL régénéré avec le banc de trace verif/lab/tb_lab.v, contrôle
# la trace (scripts/lab-trace.py) et l'écrit pour l'interface lab/index.html.
# Prérequis : une image assemblée (program0..3.hex, écrits par scripts/demo.sh dans son dossier OUT) et le Verilog
# régénéré (GEN_OUT=hw/rtl/generated-iaddr12 IADDR=12 scripts/regen-verilog.sh).
# Variables : CLONE (arbre bedrock2 construit, défaut ~/risc-v), IMG (dossier des program*.hex, défaut
# ~/demo-build), GEN (Verilog, défaut $CLONE/hw/rtl/generated-iaddr12), CYCLES (défaut 200000), OUT (défaut
# ~/lab-build), TRACE (défaut lab/traces/demo.trace du dépôt), PIPEFROM et PIPELEN (fenêtre où le contenu des
# étages du pipeline est enregistré à chaque cycle ; défaut 4100 et 8000 : amorçage, premier trap, deux caractères),
# REUSE (non vide : garder le simulateur déjà construit dans OUT), LAB_HEAD (lignes d'en-tête ajoutées à la trace,
# voir scripts/lab-trace.py ; utilisé par scripts/lab-prog.sh), PIPEALL (non vide : contenu des étages à chaque
# cycle de toute la simulation, contrôlé puis écrit à côté de la trace en <nom>.pipe.gz, que la page charge au besoin),
# SIMARGS (options de plus pour le simulateur, par exemple +mtimecmp=0 : ligne « #@ banc » d'un programme nu).
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CLONE=${CLONE:-$HOME/risc-v}; B=$CLONE/deps/bedrock2
GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}
IMG=${IMG:-$HOME/demo-build}; OUT=${OUT:-$HOME/lab-build}; CYCLES=${CYCLES:-200000}
PIPEFROM=${PIPEFROM:-4100}; PIPELEN=${PIPELEN:-8000}
TRACE=${TRACE:-$root/lab/traces/demo.trace}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
mkdir -p "$OUT"; cd "$OUT"
cp "$IMG"/program[0-3].hex .
cp "$root/verif/lab/tb_lab.v" tb_lab.v
python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v > /dev/null

# REUSE : seulement si le simulateur a été construit avec ce banc (copie dans obj/ ; un banc plus ancien ignorerait
# par exemple +mtimecmp)
if [ -n "$REUSE" ] && [ -x obj/sim ] && cmp -s tb_lab.v obj/tb_lab.v; then
  echo "==> simulateur déjà construit dans $OUT"
else
  echo "==> construction du simulateur (Verilator)"
  verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT \
      -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-6}" \
      --top-module tb -Mdir obj -o sim tb_lab.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" \
      "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 || { tail -20 build.log; exit 1; }
  cp tb_lab.v obj/tb_lab.v
fi

echo "==> simulation ($CYCLES cycles)"
# PIPEALL=1 : pipeline de tous les cycles, écrit à côté de la trace en .pipe.gz (scripts/lab-trace.py, PIPEFILE)
rm -f pipe.txt
./obj/sim +cycles=$CYCLES +trace=raw.txt +pipefrom=$PIPEFROM +pipelen=$PIPELEN ${PIPEALL:+"+pipefile=pipe.txt"} $SIMARGS > sim.out
mkdir -p "$(dirname "$TRACE")"
PIPEFILE=${PIPEALL:+pipe.txt} python3 "$root/scripts/lab-trace.py" raw.txt . "$TRACE" ${NOTE:+"$NOTE"}
ls -la "$TRACE"
