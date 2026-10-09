#!/usr/bin/env bash
# Installation de l'environnement sous Ubuntu 24.04 (WSL2).
# Étape 1 : paquets système. Étape 2 : opam + switch épinglé + Rocq. Les sous-modules
# se récupèrent avec scripts/j0-build.sh ; l'outillage matériel de pointe (OSS CAD
# Suite, bsc) est traité en J1/J2 une fois ses versions fixées dans env/versions.env.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=versions.env
source "$here/versions.env"

if ! grep -q "VERSION_ID=\"${UBUNTU_RELEASE}\"" /etc/os-release; then
  echo "Attention : ce script vise Ubuntu ${UBUNTU_RELEASE}." >&2
fi

echo "==> Paquets système"
sudo apt-get update
# `time` : requis par TIMED=1 dans les builds bedrock2 (la CI Debian l'installe aussi).
sudo apt-get install -y \
  build-essential git curl wget ca-certificates unzip time \
  m4 pkg-config libgmp-dev bubblewrap \
  python3 python3-pip \
  opam \
  yosys nextpnr-ecp5 fpga-trellis verilator iverilog gtkwave \
  gcc-riscv64-unknown-elf binutils-riscv64-unknown-elf

echo "==> opam"
if [ -z "${OCAML_VERSION}" ] || [ -z "${ROCQ_VERSION}" ]; then
  echo "OCAML_VERSION / ROCQ_VERSION sont vides dans env/versions.env." >&2
  exit 1
fi

opam init --bare --disable-sandboxing -y
if ! opam switch list --short | grep -qx "${OPAM_SWITCH}"; then
  opam switch create "${OPAM_SWITCH}" "ocaml-base-compiler.${OCAML_VERSION}" -y
fi
eval "$(opam env --switch="${OPAM_SWITCH}")"

# rocq-core et rocq-stdlib existent en 9.2.0 dans le dépôt opam par défaut (vérifié le
# 2026-10-09). Le méta-paquet rocq-prover 9.2 n'y figure pas ; l'image de la CI de bedrock2
# l'installe, donc d'éventuels paquets en plus (IDE) n'entrent pas dans le build.
opam install -y "rocq-core.${ROCQ_VERSION}" "rocq-stdlib.${ROCQ_VERSION}" dune

echo "==> Vérification"
rocq --print-version
ocamlfind ocamlopt -version
echo "Switch '${OPAM_SWITCH}' prêt (OCaml ${OCAML_VERSION}, Rocq ${ROCQ_VERSION}). Ne pas faire 'opam upgrade'."
