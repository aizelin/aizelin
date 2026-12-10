#!/usr/bin/env bash
# Installation de l'environnement sous Ubuntu 24.04 (WSL2).
# Usage : bash env/setup-ubuntu.sh [apt|opam|all]   (défaut : all)
#   apt  : paquets système. Demande root ; depuis Windows : `wsl -u root -- bash env/setup-ubuntu.sh apt`
#   opam : opam + switch épinglé + Rocq. À lancer en utilisateur normal (pas root).
# Les sous-modules se récupèrent avec scripts/j0-build.sh ; l'outillage matériel de pointe
# (OSS CAD Suite, bsc) est traité en J1/J2 une fois ses versions fixées dans env/versions.env.
set -euo pipefail

phase="${1:-all}"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=versions.env
source "$here/versions.env"

if ! grep -q "VERSION_ID=\"${UBUNTU_RELEASE}\"" /etc/os-release; then
  echo "Attention : ce script vise Ubuntu ${UBUNTU_RELEASE}." >&2
fi

SUDO="sudo"
[ "$(id -u)" -eq 0 ] && SUDO=""

if [ "$phase" = apt ] || [ "$phase" = all ]; then
  echo "==> Paquets système"
  $SUDO apt-get update
  # `time` : requis par TIMED=1 dans les builds bedrock2 (la CI Debian l'installe aussi).
  $SUDO apt-get install -y \
    build-essential git curl wget ca-certificates unzip time \
    m4 pkg-config libgmp-dev bubblewrap \
    python3 python3-pip \
    opam \
    yosys nextpnr-ecp5 fpga-trellis verilator iverilog gtkwave \
    gcc-riscv64-unknown-elf binutils-riscv64-unknown-elf
fi

if [ "$phase" = opam ] || [ "$phase" = all ]; then
  if [ "$(id -u)" -eq 0 ]; then
    echo "La phase opam doit tourner en utilisateur normal, pas en root." >&2
    exit 1
  fi
  echo "==> opam"
  if [ -z "${OCAML_VERSION}" ] || [ -z "${ROCQ_VERSION}" ]; then
    echo "OCAML_VERSION / ROCQ_VERSION sont vides dans env/versions.env." >&2
    exit 1
  fi

  opam init --bare --disable-sandboxing -y
  if ! grep -qx "${OPAM_SWITCH}" <<<"$(opam switch list --short)"; then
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
fi
