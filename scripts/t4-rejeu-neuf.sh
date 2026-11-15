#!/bin/bash
# T4 : rejeu d'ensemble, depuis un clone neuf, de tout ce que la branche t4-lecture-blocs affirme. Sort 0 seulement si
# chaque étape passe :
#   1. Verilog de production (mkTop.v, mémoire programme de 2^12 mots) régénéré par scripts/regen-verilog.sh ;
#   2. scripts/t4-ops.sh        : lecture des opérateurs * / % par simulation (4000 puis 400 vecteurs, contre-épreuves) ;
#   3. scripts/t4-mul-preuve.sh : MULT18X18D = référence pour toutes les entrées (Rocq, « Closed under the global context ») ;
#   4. scripts/t4-blocs.sh      : modèles DP16KD et MULT18X18D face à la référence, par simulation, et contre-épreuves ;
#   5. scripts/t4-dp-formal.sh  : DP16KD = référence, preuve par induction dans les deux modes de la netlist, simulation des
#                                 copies instrumentées, quatre contre-épreuves ;
#   6. scripts/t4-regfile-formal.sh : RegFile.v, cinq ports, adresses de 10 et 12 bits, trois contre-épreuves.
# Le script refuse un clone modifié (git status non vide) et note dans PROVENANCE.txt la révision, les versions d'outils
# et les empreintes du Verilog de production.
#
# Prérequis : un clone de la branche ; deps/bedrock2 doit être le sous-module construit au même commit (Target.ml de Kami
# écrit par le build de Kami). Si deps/bedrock2 est vide, DEPS_SRC=<clone construit au même commit> le remplace par un lien
# (le Target.ml n'est alors pas reconstruit ici : c'est la part de T3 que ce script ne rejoue pas). PATH : yosys, sby,
# yices-smt2, z3, iverilog, vvp, verilator, opam (rocq), bsc dans BSC_HOME (défaut ~/bsc-src/inst).
#
# Usage : scripts/t4-rejeu-neuf.sh [dossier de travail]
# Variables : DEPS_SRC, BSC_HOME, BL (Go réservés par étape lourde via ~/bl.sh, défaut 6 ; vide : sans bl.sh), SKIP_REGEN=1
# (réutilise GEN), GEN (dossier du Verilog de production).
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
W=${1:-$HOME/t4-rejeu-out}; BL=${BL-6}
mkdir -p "$W"; W=$(cd "$W" && pwd)
cd "$root"
[ -z "$(git status --porcelain)" ] || { echo "ÉCHEC : le clone n'est pas propre (git status)"; exit 2; }
bl() { if [ -n "$BL" ] && [ -x "$HOME/bl.sh" ]; then "$HOME/bl.sh" "$BL" "$@"; else "$@"; fi; }
for t in yosys sby yices-smt2 z3 iverilog vvp verilator python3; do command -v $t >/dev/null || { echo "outil absent : $t"; exit 2; }; done
if [ -n "${DEPS_SRC:-}" ] && [ ! -e deps/bedrock2/deps/kami/Kami/Ext/Ocaml/Target.ml ]; then
  [ "$(git -C "$DEPS_SRC" ls-tree HEAD deps/bedrock2 | awk '{print $3}')" = "$(git ls-tree HEAD deps/bedrock2 | awk '{print $3}')" ] \
    || { echo "ÉCHEC : DEPS_SRC n'est pas au même commit de bedrock2"; exit 2; }
  rmdir deps/bedrock2 2>/dev/null; ln -sfn "$DEPS_SRC/deps/bedrock2" deps/bedrock2
fi
GEN=${GEN:-$W/gen-iaddr12}
{ echo "t4-rejeu-neuf le $(date -u +%Y-%m-%dT%H:%MZ)"; echo "révision : $(git rev-parse HEAD) ($(git log -1 --format=%s))"
  echo "bedrock2 : $(git ls-tree HEAD deps/bedrock2 | awk '{print $3}')"
  echo "yosys : $(yosys -V)"; echo "sby : $(command -v sby)"; echo "yices : $(yices-smt2 --version | head -1)"; echo "z3 : $(z3 --version)"
  echo "iverilog : $(iverilog -V 2>&1 | head -1)"; echo "verilator : $(verilator --version)"; } > "$W/PROVENANCE.txt"
cat "$W/PROVENANCE.txt"
declare -A res dur; order=""
step() {  # nom, commande...
  local n=$1 t0=$SECONDS; shift; order="$order $n"
  echo "==> $n"; "$@" > "$W/$n.log" 2>&1; res[$n]=$?; dur[$n]=$((SECONDS - t0))
  tail -4 "$W/$n.log" | sed 's/^/      /'; echo "    $n : code ${res[$n]}, ${dur[$n]} s"
}
# Garde contre un code 0 sans production : le journal d'une étape doit porter ses marques (nombre minimal de lignes) et
# aucune ligne « ACCEPTÉE » (contre-épreuve non réfutée) ni « ÉCHEC ». Une marque absente met l'étape en échec (code 97).
expect() {  # étape, motif, minimum
  local n=$1 pat=$2 min=$3 c
  [ "${res[$n]:-1}" = 0 ] || return 0
  c=$(grep -c -- "$pat" "$W/$n.log"); [ "$c" -ge "$min" ] || { echo "    $n : marque « $pat » vue $c fois (attendu au moins $min)"; res[$n]=97; }
  if grep -q "ACCEPTÉE\|ÉCHEC" "$W/$n.log"; then echo "    $n : ligne ACCEPTÉE ou ÉCHEC dans le journal"; res[$n]=97; fi
}
[ -f deps/bedrock2/deps/kami/Kami/Ext/Ocaml/Target.ml ] && sha256sum deps/bedrock2/deps/kami/Kami/Ext/Ocaml/Target.ml >> "$W/PROVENANCE.txt"
if [ -z "${SKIP_REGEN:-}" ]; then
  step regen env GEN_OUT="$GEN" IADDR=12 bash scripts/regen-verilog.sh
  [ -f "$GEN/mkTop.v" ] && ( cd "$GEN" && sha256sum mkTop.v mkBramInst.v ) >> "$W/PROVENANCE.txt"
fi
if [ -f "$GEN/mkTop.v" ]; then
  step ops env GEN="$GEN" CLONE="$root" bash scripts/t4-ops.sh "$W/ops"; expect ops "0 ecarts" 2; expect ops "refusée" 2
  step blocs bl env GEN="$GEN" CLONE="$root" bash scripts/t4-blocs.sh "$W/blocs"; expect blocs "refusée" 3
  [ -f "$W/blocs/modes.json" ] && step dpformal env BLOCS="$W/blocs" BL=${BL:-} bash scripts/t4-dp-formal.sh "$W/dp-formal"
  expect dpformal "PROUVÉ" 2; expect dpformal "refusée" 4
else
  echo "ÉCHEC : pas de Verilog de production ($GEN/mkTop.v)"; res[regen]=${res[regen]:-1}
fi
step mul bash scripts/t4-mul-preuve.sh; expect mul "Closed under the global context" 1
step regfile env BL= bash scripts/t4-regfile-formal.sh "$W/regfile"; expect regfile "PROUVÉ" 10; expect regfile "refusée" 3
echo; echo "== bilan ($(cat "$W/PROVENANCE.txt" | sed -n 2p))"; rc=0
for n in $order; do printf '   %-10s %-22s %s s\n' "$n" "$([ "${res[$n]}" = 0 ] && echo PASS || echo "ÉCHEC (code ${res[$n]})")" "${dur[$n]}"; [ "${res[$n]}" = 0 ] || rc=1; done
for n in ops blocs dpformal mul regfile; do case " $order " in *" $n "*) ;; *) echo "   $n : non exécuté"; rc=1;; esac; done
# version de Yosys réellement employée par SymbiYosys (son lanceur peut préférer celle de sa suite à celle du PATH)
for d in dp-formal/g/dpf_0 regfile/rf_10_1; do v=$(grep -h -m1 -o "Yosys 0[^ ]*" "$W/$d/model/design.log" 2>/dev/null); echo "   sby ($d) : ${v:-version non relevée}"; done
echo "code : $rc (dossier $W)"; exit $rc
