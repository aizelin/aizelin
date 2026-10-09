#!/usr/bin/env bash
# Installation de l'environnement sous Ubuntu 24.04 (WSL2).
# Étape 1 : paquets système. Étape 2 : opam + switch épinglé. Rien d'autre :
# les sous-modules et l'outillage matériel de pointe (OSS CAD Suite, bsc) sont
# traités en J0/J1/J2 une fois les versions fixées dans env/versions.env.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=versions.env
source "$here/versions.env"

if ! grep -q "VERSION_ID=\"${UBUNTU_RELEASE}\"" /etc/os-release; then
  echo "Attention : ce script vise Ubuntu ${UBUNTU_RELEASE}." >&2
fi

echo "==> Paquets système"
sudo apt-get update
sudo apt-get install -y \
  build-essential git curl wget ca-certificates unzip \
  m4 pkg-config libgmp-dev bubblewrap \
  python3 python3-pip \
  opam \
  yosys nextpnr-ecp5 fpga-trellis verilator iverilog gtkwave \
  gcc-riscv64-unknown-elf binutils-riscv64-unknown-elf

echo "==> opam"
if [ -z "${OCAML_VERSION}" ] || [ -z "${ROCQ_VERSION}" ]; then
  echo "OCAML_VERSION / ROCQ_VERSION sont vides dans env/versions.env." >&2
  echo "C'est l'étape J0 : lire la CI de bedrock2, fixer les versions, relancer." >&2
  exit 1
fi

opam init --bare --disable-sandboxing -y
if ! opam switch list --short | grep -qx "${OPAM_SWITCH}"; then
  opam switch create "${OPAM_SWITCH}" "ocaml-base-compiler.${OCAML_VERSION}" -y
fi
eval "$(opam env --switch="${OPAM_SWITCH}")"
opam install dune -y

# L'installation de Rocq/Coq (nom de paquet, dépôt opam) dépend de la version
# retenue en J0 : on suit le README/CI de bedrock2 et on complète ce script.
echo "==> Switch '${OPAM_SWITCH}' prêt (OCaml ${OCAML_VERSION}, Rocq ${ROCQ_VERSION} à installer, voir J0)."
