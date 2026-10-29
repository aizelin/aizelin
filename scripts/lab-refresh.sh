#!/usr/bin/env bash
# Aizelin Lab : refait d'un coup tout ce qui, dans lab/, dépend du Verilog (après un changement du matériel, de
# system.v ou de la spécification), dans l'ordre où chaque étape a besoin de la précédente :
#   traces  — traces de la démo et du mode sécurité (scripts/lab-trace.sh, scripts/lab-securite.sh), sur l'image IMG,
#             contrôlée d'abord contre l'image formelle (scripts/hex-to-coq.py --check proofs/kernel/KImageWords.v) ;
#   prog    — traces des programmes nus (scripts/lab-prog.sh), qui réécrit leurs en-têtes : les lignes de
#             concordance des étapes suivantes sont donc toujours refaites après elle ;
#   spec    — ligne « # spec » des sept traces : rejeu contre la spécification extraite de Coq, par un binaire
#             spec-check déjà construit (SPEC) ou par scripts/spec-check.sh STAMP=1 sur le clone construit CLONE ;
#   sail    — ligne « # sail » des programmes nus : confrontation au modèle officiel Sail (scripts/sail-lab.py ;
#             SAIL = sail_riscv_sim, SAIL_CONFIG = configuration du cœur écrite par scripts/sail-config.py) ;
#   portes  — ligne « # portes » des programmes nus : processeur aux portes (scripts/prog-gate-sim.sh STAMP=1,
#             mémoire programme de 2^10 mots : GEN10) ;
#   wasm    — simulateur WebAssembly lab/sim (scripts/lab-wasm.sh) ;
#   fpga    — placement réel sur le FPGA, lab/fpga-data.js (scripts/lab-fpga.sh, qui lit l'image de demo.trace) ;
#   aleatoire (hors défaut) — programmes aléatoires de gen.py aux portes (scripts/random-gate-sim.sh, netlist reprise
#             de l'étape portes, SEEDS graines par variante, défaut 10).
# Une étape qui échoue arrête le script (une trace sans sa ligne de concordance ne doit pas passer inaperçue).
# Variables : CLONE (system.v, défaut ~/risc-v), GEN (Verilog à mémoire programme de 2^12 mots, défaut
# $CLONE/hw/rtl/generated-iaddr12), GEN10 (défaut $CLONE/hw/rtl/generated), IMG (image vérifiée program0..3.hex,
# défaut ~/demo-build), SPEC, SAIL, SAIL_CONFIG, STEPS (défaut « traces prog spec sail portes wasm fpga »),
# OUT (dossier de travail, défaut ~/lab-refresh : chaque étape y repart d'un sous-dossier vide, pour ne jamais
# reprendre un simulateur construit sur l'ancien Verilog), JOBS (compilations, défaut 2), BSC_HOME, EMSDK.
# À la fin : état de lab/ dans git (ce qui a changé est à relire, puis à commiter avec la documentation).
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export CLONE=${CLONE:-$HOME/risc-v}
export GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}
GEN10=${GEN10:-$CLONE/hw/rtl/generated}
IMG=${IMG:-$HOME/demo-build}; OUT=${OUT:-$HOME/lab-refresh}
STEPS=${STEPS:-traces prog spec sail portes wasm fpga}
export JOBS=${JOBS:-2}
T=$root/lab/traces
progs=$(cd "$root/verif/lab/prog" && ls *.s | grep -v '^lib\.s$' | sed 's/\.s$//')
has() { case " $STEPS " in *" $1 "*) return 0 ;; *) return 1 ;; esac; }
fresh() { rm -rf "${OUT:?}/$1"; mkdir -p "$OUT/$1"; echo "$OUT/$1"; }
step() { echo; echo "######## $1 ($(date +%H:%M:%S))"; }
mkdir -p "$OUT"

if has traces; then
  step "traces de la démo et du mode sécurité"
  python3 "$root/scripts/hex-to-coq.py" "$IMG" --check "$root/proofs/kernel/KImageWords.v"
  IMG=$IMG OUT=$(fresh trace) bash "$root/scripts/lab-trace.sh"
  IMG=$IMG OUT=$(fresh securite) bash "$root/scripts/lab-securite.sh"
fi

if has prog; then
  step "traces des programmes nus"
  OUT=$(fresh prog) bash "$root/scripts/lab-prog.sh"
fi

if has spec; then
  step "rejeu contre la spécification extraite de Coq (# spec)"
  traces="$T/demo.trace $T/securite.trace"; for n in $progs; do traces="$traces $T/prog-$n.trace"; done
  if [ -n "${SPEC:-}" ]; then
    for t in $traces; do
      echo "== $(basename "$t")"
      SPEC_STAMP=1 "$SPEC" "$t" > "$OUT/spec.out"
      grep -v '^STAMP ' "$OUT/spec.out" || true
      s=$(sed -n 's/^STAMP //p' "$OUT/spec.out")
      [ -n "$s" ] || { echo "pas de ligne « # spec » pour $t"; exit 1; }
      # comme scripts/spec-check.sh STAMP=1 : juste après la première ligne
      awk -v s="$s" 'NR == 1 { print; print "# spec " s; next } /^# spec / { next } { print }' "$t" > "$t.spec" && mv "$t.spec" "$t"
    done
  else
    # shellcheck disable=SC2086
    STAMP=1 bash "$root/scripts/spec-check.sh" "$CLONE" $traces
  fi
fi

if has sail; then
  step "confrontation au modèle officiel Sail (# sail)"
  : "${SAIL:?SAIL (sail_riscv_sim) requis pour l'étape sail}" "${SAIL_CONFIG:?SAIL_CONFIG requis pour l'étape sail}"
  [ -d "$OUT/prog" ] || { echo "étape sail : les ELF de l'étape prog manquent ($OUT/prog)"; exit 1; }
  for n in $progs; do
    t=$T/prog-$n.trace
    SAIL_STAMP=1 python3 "$root/scripts/sail-lab.py" "$t" "$OUT/prog/$n/prog.elf" "$SAIL" "$SAIL_CONFIG" > "$OUT/sail.out"
    grep -v '^STAMP ' "$OUT/sail.out" || true
    # après la ligne « # spec » s'il y en a une, sinon après la première ligne (comme « # portes »)
    S=$(sed -n 's/^STAMP //p' "$OUT/sail.out") python3 - "$t" <<'PY'
import os
import sys
t = sys.argv[1]
L = [l for l in open(t, encoding="utf-8").read().split("\n") if not l.startswith("# sail ")]
at = 2 if len(L) > 1 and L[1].startswith("# spec ") else 1
open(t, "w", encoding="utf-8", newline="\n").write("\n".join(L[:at] + ["# sail " + os.environ["S"]] + L[at:]))
PY
  done
fi

if has portes; then
  step "programmes nus aux portes (# portes)"
  [ -d "$OUT/prog" ] || { echo "étape portes : les images de l'étape prog manquent ($OUT/prog)"; exit 1; }
  GEN=$GEN10 PROGOUT=$OUT/prog OUT=$(fresh portes) STAMP=1 JOBS=1 bash "$root/scripts/prog-gate-sim.sh"
fi

if has wasm; then
  step "simulateur WebAssembly (lab/sim)"
  OUT=$(fresh wasm) bash "$root/scripts/lab-wasm.sh"
fi

if has fpga; then
  step "placement sur le FPGA (lab/fpga-data.js)"
  OUT=$(fresh fpga) bash "$root/scripts/lab-fpga.sh"
fi

if has aleatoire; then
  step "programmes aléatoires de gen.py aux portes"
  [ -f "$OUT/portes/gate.v" ] || { echo "étape aleatoire : la netlist de l'étape portes manque ($OUT/portes)"; exit 1; }
  GEN=$GEN10 GATE_FROM=$OUT/portes OUT=$(fresh aleatoire) SEEDS=${SEEDS:-10} JOBS=1 bash "$root/scripts/random-gate-sim.sh"
fi

step "fin"
git -C "$root" status --short -- lab/ || true
