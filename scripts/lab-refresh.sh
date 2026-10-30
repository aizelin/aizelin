#!/usr/bin/env bash
# Aizelin Lab : refait d'un coup tout ce qui, dans lab/, dépend du Verilog (après un changement du matériel, de
# system.v ou de la spécification), dans l'ordre où chaque étape a besoin de la précédente :
#   traces  — traces de la démo et du mode sécurité (scripts/lab-trace.sh, scripts/lab-securite.sh), sur l'image IMG,
#             contrôlée d'abord contre l'image formelle (scripts/hex-to-coq.py --check proofs/kernel/KImageWords.v),
#             avec le pipeline de toute la simulation à côté (PIPEALL=1 : traces/demo.pipe.gz, securite.pipe.gz) ;
#   prog    — traces des programmes nus (scripts/lab-prog.sh), qui réécrit leurs en-têtes : les lignes de
#             concordance des étapes suivantes sont donc toujours refaites après elle ;
#   spec    — ligne « # spec » des traces (démo, mode sécurité, programmes nus) : rejeu contre la spécification extraite
#             de Coq, par un binaire spec-check déjà construit (SPEC) ou par scripts/spec-check.sh STAMP=1 sur le clone
#             construit CLONE ;
#   sail    — ligne « # sail » des programmes nus : confrontation au modèle officiel Sail (scripts/sail-lab.py ;
#             SAIL = sail_riscv_sim, SAIL_CONFIG = configuration du cœur écrite par scripts/sail-config.py ; pas de
#             ligne pour un banc à mtimecmp non nul, dont l'instant en cycles n'a pas d'équivalent dans Sail) ;
#   portes  — ligne « # portes » des programmes nus : processeur aux portes (scripts/prog-gate-sim.sh STAMP=1,
#             mémoire programme de 2^10 mots : GEN10) ;
#   wasm    — simulateur WebAssembly lab/sim (scripts/lab-wasm.sh) ;
#   fpga    — placement réel sur le FPGA, lab/fpga-data.js (scripts/lab-fpga.sh, qui lit l'image de demo.trace) ;
#   aleatoire (hors défaut) — programmes aléatoires de gen.py aux portes (scripts/random-gate-sim.sh, netlist reprise
#             de l'étape portes, SEEDS graines par variante, défaut 10) ;
#   interruptions (hors défaut) — campagnes d'interruptions asynchrones contre la spécification (scripts/irq-async.sh :
#             async, async-trap, async-u ; binaire SPEC requis), bilans dans OUT/irq-*/resultats.txt.
# Les prérequis de toutes les étapes choisies sont vérifiés avant la première ; une étape qui échoue arrête le script
# (une trace sans sa ligne de concordance ne doit pas passer inaperçue).
# Mesure du 2026-10-29 (Verilog de main à 551e388, clone neuf de lab-3d) : les sept traces refaites identiques à celles
# du dépôt, les cinq programmes nus avec en plus leur ligne « # sail », sim.js et sim.wasm identiques, fpga-data.js au
# même placement (seule la note de provenance diffère), 12 programmes aléatoires identiques aux portes (SEEDS=2).
# Variables : CLONE (system.v, défaut ~/risc-v), GEN (Verilog à mémoire programme de 2^12 mots, défaut
# $CLONE/hw/rtl/generated-iaddr12), GEN10 (défaut $CLONE/hw/rtl/generated), IMG (image vérifiée program0..3.hex,
# défaut ~/demo-build), SPEC, SAIL, SAIL_CONFIG, STEPS (défaut « traces prog spec sail portes wasm fpga »),
# OUT (dossier de travail, défaut ~/lab-refresh : chaque étape y repart d'un sous-dossier vide, pour ne jamais
# reprendre un simulateur construit sur l'ancien Verilog), JOBS (compilations, défaut 2), BSC_HOME, EMSDK,
# FPGA_NOTE (provenance affichée au niveau FPGA, NOTE de scripts/lab-fpga.sh ; défaut : date du Verilog et fréquence),
# PROGS (programmes nus à refaire, par exemple un programme ajouté ; défaut : tous ; donné, l'étape spec ne refait
# que leurs traces, pas celles de la démo et du mode sécurité).
# À la fin : état de lab/ dans git (ce qui a changé est à relire, puis à commiter avec la documentation).
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export CLONE=${CLONE:-$HOME/risc-v}
export GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}
GEN10=${GEN10:-$CLONE/hw/rtl/generated}
IMG=${IMG:-$HOME/demo-build}; OUT=${OUT:-$HOME/lab-refresh}
STEPS=${STEPS:-traces prog spec sail portes wasm fpga}
export JOBS=${JOBS:-2}
unset NOTE   # variable de scripts/lab-trace.sh (note en tête d'une trace) : jamais héritée de l'appelant
T=$root/lab/traces
progs=${PROGS:-$(cd "$root/verif/lab/prog" && ls *.s | grep -v '^lib\.s$' | sed 's/\.s$//')}
has() { case " $STEPS " in *" $1 "*) return 0 ;; *) return 1 ;; esac; }
fresh() { rm -rf "${OUT:?}/$1"; mkdir -p "$OUT/$1"; echo "$OUT/$1"; }
step() { echo; echo "######## $1 ($(date +%H:%M:%S))"; }
# prérequis de toutes les étapes choisies, vérifiés avant la première (les étapes durent des heures en tout)
need=() integ=$CLONE/deps/bedrock2/processor/integration
chk() { [ -e "$1" ] || need+=("$2 : $1"); }
chk "$integ/system.v" "system.v (CLONE)"
if has traces || has prog || has wasm || has fpga; then chk "$GEN/mkTop.v" "Verilog (GEN)"; fi
if has traces; then chk "$IMG/program0.hex" "image vérifiée (IMG)"; fi
if has interruptions; then chk "${SPEC:-SPEC non défini}" "spec-check (SPEC), pour l'étape interruptions"; fi
if has spec; then
  if [ -n "${SPEC:-}" ]; then chk "$SPEC" "spec-check (SPEC)"
  else chk "$CLONE/deps/bedrock2/processor/src/processor/SpecExec.vo" "clone construit (CLONE) ou binaire SPEC"; fi
fi
if has sail; then chk "${SAIL:-SAIL non défini}" "sail_riscv_sim (SAIL)"; chk "${SAIL_CONFIG:-SAIL_CONFIG non défini}" "configuration Sail (SAIL_CONFIG)"; fi
if has portes || has aleatoire; then chk "$GEN10/mkTop.v" "Verilog à 2^10 mots (GEN10)"; fi
if has wasm; then chk "${EMSDK:-$HOME/ext/emsdk}/emsdk_env.sh" "Emscripten (EMSDK)"; fi
if has fpga; then chk "$integ/ecp5evn.lpf" "contraintes de la carte (CLONE)"; fi
if [ ${#need[@]} -gt 0 ]; then printf 'prérequis manquant : %s\n' "${need[@]}"; exit 1; fi
mkdir -p "$OUT"

if has traces; then
  step "traces de la démo et du mode sécurité"
  python3 "$root/scripts/hex-to-coq.py" "$IMG" --check "$root/proofs/kernel/KImageWords.v"
  PIPEALL=1 IMG=$IMG OUT=$(fresh trace) bash "$root/scripts/lab-trace.sh"
  PIPEALL=1 IMG=$IMG OUT=$(fresh securite) bash "$root/scripts/lab-securite.sh"
fi

if has prog; then
  step "traces des programmes nus"
  PROGS="$progs" OUT=$(fresh prog) bash "$root/scripts/lab-prog.sh"
fi

if has spec; then
  step "rejeu contre la spécification extraite de Coq (# spec)"
  traces=""; [ -n "${PROGS:-}" ] || traces="$T/demo.trace $T/securite.trace"
  for n in $progs; do traces="$traces $T/prog-$n.trace"; done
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
    # banc à mtimecmp non nul (programme asynchrone) : le fil se lève à un cycle du matériel, que Sail ne connaît pas (son
    # CLINT compte les instructions) : pas de ligne « # sail »
    b=$(sed -n 's/^# banc +mtimecmp=//p' "$t")
    if [ -n "$b" ] && [ "$((16#$b))" != 0 ]; then echo "prog-$n : banc +mtimecmp=$b, sans équivalent dans Sail : pas de ligne « # sail »"; continue; fi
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
  PROGS="$progs" GEN=$GEN10 PROGOUT=$OUT/prog OUT=$(fresh portes) STAMP=1 JOBS=1 bash "$root/scripts/prog-gate-sim.sh"
fi

if has wasm; then
  step "simulateur WebAssembly (lab/sim)"
  OUT=$(fresh wasm) bash "$root/scripts/lab-wasm.sh"
fi

if has fpga; then
  step "placement sur le FPGA (lab/fpga-data.js)"
  NOTE=${FPGA_NOTE:-} OUT=$(fresh fpga) bash "$root/scripts/lab-fpga.sh"
fi

if has aleatoire; then
  step "programmes aléatoires de gen.py aux portes"
  [ -f "$OUT/portes/gate.v" ] || { echo "étape aleatoire : la netlist de l'étape portes manque ($OUT/portes)"; exit 1; }
  GEN=$GEN10 GATE_FROM=$OUT/portes OUT=$(fresh aleatoire) SEEDS=${SEEDS:-10} JOBS=1 bash "$root/scripts/random-gate-sim.sh"
fi

if has interruptions; then
  step "interruptions asynchrones contre la spécification (irq-async)"
  for p in async async-trap async-u; do
    echo "== $p"
    SPEC=$SPEC PROG=$p OUT=$(fresh irq-$p) bash "$root/scripts/irq-async.sh" | tail -n 9
  done
fi

step "fin"
git -C "$root" status --short -- lab/ || true
