#!/bin/bash
# T6 : imprime en Bluespec le modèle Kami `sysMem` (proofs/kernel/KSysMem.v, KSysExtr.sysMemX/Y/W/Z : mémoire de 2^8,
# 2^9, 2^10 et 2^15 octets) avec l'imprimeur de Kami (le même, patché, que scripts/regen-verilog.sh pour le processeur) :
# Rocq (extraction) -> Target.ml -> PP.ml -> SysMem_<lg>.bsv. Les résultats sont comparés aux copies figées
# verif/formal/gen-t6/SysMem_<lg>.bsv, que scripts/formal-t6.sh compile ensuite (bsc) sans Rocq ; enfin
# scripts/t6-param.py contrôle que les trois tailles ne diffèrent que par leurs constantes de taille.
# Avec --update, les copies figées sont réécrites.
#
# Usage : scripts/t6-gen.sh [--update]      (dans un clone dont proofs/kernel/KSysMem.vo et KSysDev.vo sont construits)
#   OUT=<dossier de travail> (défaut tmp/t6-gen)
# Prérequis : l'arbre bedrock2 construit (scripts/kernel-build.sh), opam switch de env/versions.env.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$root/env/versions.env"
eval "$(opam env --switch="${OPAM_SWITCH}")"
B="${B:-$root/deps/bedrock2}"
out="${OUT:-$root/tmp/t6-gen}"
frozen="$root/verif/formal/gen-t6"
kami="$B/deps/kami/Kami/Ext/Ocaml"
mkdir -p "$out"; rm -rf "$out"/*
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/compiler/src/compiler compiler -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q $root/proofs/kernel ''"
echo "== Rocq : KSysExtr"
cd "$root/proofs/kernel"
eval rocq c $flags KSysExtr.v 2>&1 | grep -i "error" -A5 || true
# imprimeur : compilé une fois
w="$out/print"; mkdir -p "$w"; cd "$w"
cp "$kami"/{PP.ml,Main.ml,Header.bsv} .
mkdir -p Kami/Ext/Ocaml && cp PP.ml Kami/Ext/Ocaml/PP.ml
patch -p1 < "$root/patches/kami/0002-imprimeur-bluespec-pour-zmod.patch" > /dev/null
patch -p1 < "$root/patches/kami/0004-imprimeur-bluespec-extensions-typees.patch" > /dev/null
cp Kami/Ext/Ocaml/PP.ml PP.ml
sed -i 's/(match targetB iAddrSize with/(match targetB with/' Main.ml
rc=0
for pair in sysMemX:8 sysMemY:9 sysMemW:10 sysMemZ:15; do
  name=${pair%%:*}; lg=${pair##*:}
  echo "== extraction et impression de $name (mémoire de 2^$lg octets)"
  d="$out/ex$lg"; mkdir -p "$d"
  cat > "$d/ExtractSys.v" <<EOF
Require Import Kami.Synthesize Kami.Ext.BSyntax.
Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlString.
Require Import KSysExtr.
Extraction Language OCaml.
Set Extraction Optimize.
Set Extraction KeepSingleton.
Unset Extraction AutoInline.
Set Extraction Output Directory ".".
Definition targetS := getModuleS $name.
Definition targetB := ModulesSToBModules targetS.
Extraction "TargetSys.ml" targetB.
EOF
  ( cd "$d" && eval rocq c $flags ExtractSys.v 2>&1 | grep -i "error" -A5 || true )
  test -f "$d/TargetSys.ml" || { echo "extraction échouée ($name)" >&2; exit 1; }
  p="$w/p$lg"; mkdir -p "$p"; cp "$w"/{PP.ml,Main.ml,Header.bsv} "$p/"
  cp "$d/TargetSys.ml" "$p/Target.ml"; cp "$d/TargetSys.mli" "$p/Target.mli"
  ( cd "$p" && ocamlfind ocamlopt -package str -linkpkg Target.mli Target.ml PP.ml Main.ml -o Main.native 2> ocamlopt.log \
    && ./Main.native -header Header.bsv -top SysMem "$out/SysMem_$lg.bsv" )
  sha256sum "$out/SysMem_$lg.bsv"
  if [ "${1-}" = "--update" ]; then
    mkdir -p "$frozen"; cp "$out/SysMem_$lg.bsv" "$frozen/SysMem_$lg.bsv"
  else
    cmp "$out/SysMem_$lg.bsv" "$frozen/SysMem_$lg.bsv" && echo "SysMem_$lg.bsv identique à la copie figée" \
      || { echo "ERREUR : SysMem_$lg.bsv diffère de la copie figée (t6-gen.sh --update après relecture)" >&2; rc=1; }
  fi
done
if [ "${1-}" = "--update" ]; then
  { echo "SysMem_<lg>.bsv imprimés par t6-gen.sh le $(date -u +%Y-%m-%dT%H:%MZ)"
    echo "Kami (sous-module) : $(git -C "$B/deps/kami" rev-parse HEAD)"
    ( cd "$frozen" && sha256sum SysMem_*.bsv ); } > "$frozen/PROVENANCE.txt"
  echo "copies figées mises à jour : $frozen"
fi
python3 "$root/scripts/t6-param.py" "$frozen" || rc=1
exit $rc
