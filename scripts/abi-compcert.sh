#!/bin/bash
# T9 : compile proofs/compcert-bridge/AbiCompCert.v, qui charge les définitions de la convention d'appel de CompCert
# (riscV/Machregs, Conventions1, Locations) à côté de riscv-coq et de proofs/priv/KernelAbi.v, et vérifie que les trois appels
# système de sw/user/sys.s la respectent.  Prérequis : CompCert construit par scripts/setup-compcert.sh dans le MÊME switch
# opam (même version de Rocq), et bedrock2 construit avec KernelAbi.vo (scripts/j0-build.sh).
# Usage : scripts/abi-compcert.sh [racine-bedrock2]      (défaut ~/risc-v/deps/bedrock2, sous WSL)
# Variables : CCDIR (CompCert, défaut ~/compcert), OUT (défaut ~/abi-compcert), EXTRA_PROC (dossier d'un KernelAbi.vo de plus).
# Sortie : échoue si une dépendance autre que Archi.ptr64 (Parameter de CompCert, false pour rv32-linux) apparaît.
set -e
set -o pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$root/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
B=${1:-$HOME/risc-v/deps/bedrock2}; CC=${CCDIR:-$HOME/compcert}; OUT=${OUT:-$HOME/abi-compcert}
mkdir -p "$OUT"; cp "$root/proofs/compcert-bridge/AbiCompCert.v" "$OUT"/; cd "$OUT"
extra=(); [ -n "$EXTRA_PROC" ] && extra=(-Q "$EXTRA_PROC" processor)
flags=(-Q "$B/deps/coqutil/src/coqutil" coqutil -Q "$B/deps/riscv-coq/src/riscv" riscv -Q "$B/deps/kami/Kami" Kami
       -Q "$B/processor/src/processor" processor "${extra[@]}"
       -Q "$CC/lib" compcert.lib -Q "$CC/common" compcert.common -Q "$CC/riscV" compcert.riscV
       -Q "$CC/backend" compcert.backend -Q "$CC/flocq" Flocq)
rocq c "${flags[@]}" AbiCompCert.v > AbiCompCert.log 2>&1 || { grep -v "^Warning\|deprecated" AbiCompCert.log | head -40; exit 1; }
grep -v "^Warning\|deprecated\|^\[\|^$\|^File.*characters" AbiCompCert.log || true
# Axiomes : seul Archi.ptr64 est attendu (Parameter de CompCert).
if [ -n "$(grep -E "^[A-Za-z_.0-9']+ :" AbiCompCert.log | grep -Ev "^Archi\.ptr64 : bool" || true)" ]; then
  echo "axiome inattendu :" >&2; grep -E "^[A-Za-z_.0-9']+ :" AbiCompCert.log | grep -Ev "^Archi\.ptr64 : bool" >&2; exit 1
fi
echo "AbiCompCert : les trois appels système respectent la convention d'appel externe de CompCert (hors Archi.ptr64)"
