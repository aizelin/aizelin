#!/bin/bash
# T6 : imprime en Bluespec le modèle Kami `sysMem` (proofs/kernel/KSysMem.v, KSysExtr.sysMemX) avec l'imprimeur de
# Kami (le même, patché, que scripts/regen-verilog.sh pour le processeur) : Rocq (extraction) -> Target.ml -> PP.ml
# -> SysMem.bsv. Le résultat est comparé à la copie figée verif/formal/gen-t6/SysMem.bsv, que scripts/formal-t6.sh
# compile ensuite (bsc) sans Rocq. Avec --update, la copie figée est réécrite.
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
echo "== Rocq : KSysExtr, extraction de sysMemX"
cd "$root/proofs/kernel"
eval rocq c $flags KSysExtr.v 2>&1 | grep -v "^Warning\|deprecated\|^$\|notation\|level\|tolerance\|removed\|^File\|compatib" || true
cat > "$out/ExtractSys.v" <<'EOF'
Require Import Kami.Synthesize Kami.Ext.BSyntax.
Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlString.
Require Import KSysExtr.
Extraction Language OCaml.
Set Extraction Optimize.
Set Extraction KeepSingleton.
Unset Extraction AutoInline.
Set Extraction Output Directory ".".
Definition targetS := getModuleS sysMemX.
Definition targetB := ModulesSToBModules targetS.
Extraction "TargetSys.ml" targetB.
EOF
( cd "$out" && eval rocq c $flags ExtractSys.v 2>&1 | grep -i "error" -A5 || true )
test -f "$out/TargetSys.ml" || { echo "extraction échouée" >&2; exit 1; }
echo "== imprimeur Bluespec (PP.ml porté pour Zmod : patches/kami/0002, 0004)"
w="$out/print"; mkdir -p "$w"; cd "$w"
cp "$kami"/{PP.ml,Main.ml,Header.bsv} .
cp "$out/TargetSys.ml" Target.ml; cp "$out/TargetSys.mli" Target.mli
mkdir -p Kami/Ext/Ocaml && cp PP.ml Kami/Ext/Ocaml/PP.ml
patch -p1 < "$root/patches/kami/0002-imprimeur-bluespec-pour-zmod.patch" > /dev/null
patch -p1 < "$root/patches/kami/0004-imprimeur-bluespec-extensions-typees.patch" > /dev/null
cp Kami/Ext/Ocaml/PP.ml PP.ml
sed -i 's/(match targetB iAddrSize with/(match targetB with/' Main.ml
ocamlfind ocamlopt -package str -linkpkg Target.mli Target.ml PP.ml Main.ml -o Main.native 2> ocamlopt.log
./Main.native -header Header.bsv -top SysMem "$out/SysMem.bsv"
sha256sum "$out/SysMem.bsv"
if [ "${1-}" = "--update" ]; then
  mkdir -p "$frozen"; cp "$out/SysMem.bsv" "$frozen/SysMem.bsv"
  { echo "SysMem.bsv imprimé par t6-gen.sh le $(date -u +%Y-%m-%dT%H:%MZ)"
    echo "Kami (sous-module) : $(git -C "$B/deps/kami" rev-parse HEAD)"
    ( cd "$frozen" && sha256sum SysMem.bsv ); } > "$frozen/PROVENANCE.txt"
  echo "copie figée mise à jour : $frozen"
else
  cmp "$out/SysMem.bsv" "$frozen/SysMem.bsv" && echo "SysMem.bsv identique à la copie figée" \
    || { echo "ERREUR : SysMem.bsv diffère de la copie figée (t6-gen.sh --update après relecture)" >&2; exit 1; }
fi
