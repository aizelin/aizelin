#!/bin/bash
# Spécification exécutable : rejoue des traces d'Aizelin Lab contre le pas de la spécification, extrait de Coq.
#
# Usage : scripts/spec-check.sh [CLONE] [TRACE...]
#   CLONE : clone construit (scripts/j0-build.sh, puis scripts/mk-priv-bridge.sh et make du dossier processor, qui
#           compile processor/SpecExec.v) ; défaut ~/risc-v
#   TRACE : traces à rejouer (format de scripts/lab-trace.sh) ; défaut lab/traces/demo.trace et
#           lab/traces/securite.trace du clone
#
# Étapes, dans CLONE/tmp/spec : compile verif/spec/SpecExtract.v (axiomes des théorèmes de SpecExec, extraction
# OCaml spec_exec.ml/.mli), réécrit une valeur de l'extraction pour le typage d'OCaml (voir plus bas), compile le
# pilote verif/spec/spec_check.ml (et verif/spec/spec_run.ml, pour scripts/arch-test.sh), rejoue chaque trace
# (contrôles : en tête de spec_check.ml).
# STAMP=1 : écrit dans chaque trace qui concorde une ligne d'en-tête « # spec … », affichée par Aizelin Lab.
# Sortie 0 si toutes les traces concordent.
set -e
set -o pipefail
ROOT=${1:-$HOME/risc-v}
shift || true
B=$ROOT/deps/bedrock2
source "$ROOT/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
test -f "$B/processor/src/processor/SpecExec.vo" ||
  { echo "processor/SpecExec.vo absent : lancer scripts/mk-priv-bridge.sh puis make dans $B/processor" >&2; exit 1; }
W=$ROOT/tmp/spec
rm -rf "$W"; mkdir -p "$W"; cd "$W"
cp "$ROOT/verif/spec/SpecExtract.v" "$ROOT/verif/spec/spec_check.ml" "$ROOT/verif/spec/spec_run.ml" .
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/compiler/src/compiler compiler -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q . ''"
eval rocq c $flags SpecExtract.v > extract.log 2>&1 || { cat extract.log; exit 1; }
grep -v "^Warning\|extraction\|deprecated\|^File\|^ *$\|^\[\|reserved\|output-directory" extract.log || true
test -f spec_exec.ml && test -f spec_exec.mli
# coq_Monad_free : l'extraction écrit [return = Obj.magic (fun _ x -> Coq_ret x)], une application dont le type ne se
# généralise pas (restriction de valeur d'OCaml) et contredit l'interface engendrée ; on écrit
# [fun _ x -> Obj.magic (Coq_ret x)], même calcul (Obj.magic est l'identité).  Une seule occurrence attendue.
sed -i 's/(Obj.magic (fun _ x -> Coq_ret x))/(fun _ x -> Obj.magic (Coq_ret x))/' spec_exec.ml
test "$(grep -c 'fun _ x -> Obj.magic (Coq_ret x)' spec_exec.ml)" = 1
ocamlfind ocamlopt -package unix -linkpkg -w -a spec_exec.mli spec_exec.ml spec_check.ml -o spec-check
ocamlfind ocamlopt -package unix -linkpkg -w -a spec_exec.cmx spec_run.ml -o spec-run   # scripts/arch-test.sh (SPEC_RUN)
if [ "${BUILD_ONLY:-0}" = 1 ]; then exit 0; fi   # scripts/spec-random.sh : construction seule
if [ $# -eq 0 ]; then set -- "$ROOT/lab/traces/demo.trace" "$ROOT/lab/traces/securite.trace"; fi
rc=0
for t in "$@"; do
  echo "== $(basename "$t")"
  if [ "${STAMP:-0}" = 1 ]; then
    # STAMP=1 : si la trace concorde, sa ligne d'en-tête « # spec … » (affichée par Aizelin Lab) est écrite ou
    # remplacée, juste après la première ligne
    SPEC_STAMP=1 ./spec-check "$t" > stamp.out 2>/dev/null || rc=1
    grep -v '^STAMP ' stamp.out
    if grep -q '^STAMP ' stamp.out; then
      s=$(grep '^STAMP ' stamp.out | cut -c7-)
      awk -v s="$s" 'NR == 1 { print; print "# spec " s; next } /^# spec / { next } { print }' "$t" > "$t.spec" && mv "$t.spec" "$t"
      echo "ligne « # spec » écrite dans $t"
    fi
  else
    ./spec-check "$t" 2>/dev/null || rc=1
  fi
done
exit $rc
