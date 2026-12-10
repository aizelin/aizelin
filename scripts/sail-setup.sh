#!/usr/bin/env bash
# Crée le switch opam du compilateur Sail (OCaml 4.14.2, sail 0.20.3, rocq-sail-stdpp), utilisé par
# scripts/sail-proof.sh pour produire la sortie Rocq du modèle sail-riscv et pour fournir les sources de stdpp
# et de SailStdpp.  Le switch du projet (riscv-verified) n'est pas touché.
# Prérequis système : z3, cmake, libgmp-dev, zlib1g-dev, pkg-config (apt, voir env/setup-ubuntu.sh).
# Usage : scripts/sail-setup.sh        Variable : SWITCH (défaut : SAIL_OPAM_SWITCH de env/versions.env).
# La compilation de Sail dure plusieurs dizaines de minutes.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$root/env/versions.env"
SW="${SWITCH:-$SAIL_OPAM_SWITCH}"
if grep -qx "$SW" <<<"$(opam switch list --short)"; then echo "switch $SW déjà présent"; exit 0; fi
opam switch create "$SW" "ocaml-base-compiler.$OCAML_VERSION" -y
opam repo add rocq-released https://rocq-prover.org/opam/released --switch "$SW" -y
opam update --switch "$SW"
opam install --switch "$SW" -y "sail.$SAIL_COMPILER_VERSION" "rocq-sail-stdpp.$SAIL_COMPILER_VERSION" \
  "rocq-core.$ROCQ_VERSION" "rocq-stdlib.$ROCQ_VERSION"
echo "switch $SW prêt : $(opam exec --switch "$SW" -- sail --version)"
