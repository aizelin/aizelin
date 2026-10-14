#!/usr/bin/env bash
# Compile les fichiers Rocq du dossier proofs/ (hors sous-modules) contre les dépendances déjà
# construites de deps/bedrock2 (make processor/end2end fait). Usage : scripts/proofs-build.sh [fichier.v ...]
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$root/env/versions.env"
eval "$(opam env --switch="${OPAM_SWITCH}")"
b="$root/deps/bedrock2"
flags="-Q $b/deps/coqutil/src/coqutil coqutil -Q $b/deps/riscv-coq/src/riscv riscv -Q $b/deps/kami/Kami Kami -Q $b/processor/src/processor processor -Q $root/proofs/priv Priv"
files=("$@"); [ ${#files[@]} -gt 0 ] || files=("$root"/proofs/priv/*.v)
for f in "${files[@]}"; do
  echo "==> $f"
  rocq c $flags "$f" 2>&1 | grep -v "^Warning\|^\[\|deprecated\|^File.*characters\|^$\|Abbreviation" || true
done
