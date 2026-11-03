#!/usr/bin/env bash
# J9 : installe le flux ASIC libre dans ~/asic-tools (sans sudo) : nix-portable, LibreLane au tag
# épinglé (outils fournis par son environnement Nix, binaires du cache de la FOSSi Foundation) et le
# PDK sky130 que cette version de LibreLane épingle (téléchargé par ciel dans $PDK_ROOT).
# Idempotent. Usage (depuis Windows) : MSYS_NO_PATHCONV=1 wsl -d Ubuntu-24.04 -- bash scripts/asic-setup.sh
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
case "$HOME" in /mnt/*) echo "HOME sous /mnt : refusé" >&2; exit 1;; esac
# shellcheck source=asic-env.sh
source "$root/scripts/asic-env.sh"
mkdir -p "$ASIC_TOOLS/bin"

if [ ! -x "$NP" ]; then
  echo "==> nix-portable $NP_VERSION"
  curl -fL -o "$NP.part" "https://github.com/DavHau/nix-portable/releases/download/$NP_VERSION/nix-portable-x86_64"
  echo "$NP_SHA256  $NP.part" | sha256sum -c -
  chmod +x "$NP.part"; mv "$NP.part" "$NP"
fi

if [ ! -d "$LL_SRC" ]; then
  echo "==> LibreLane $LIBRELANE_TAG"
  git clone -q --depth 1 --branch "$LIBRELANE_TAG" https://github.com/librelane/librelane "$LL_SRC.part"
  mv "$LL_SRC.part" "$LL_SRC"
fi
git -C "$LL_SRC" log --oneline -1

echo "==> Environnement Nix de LibreLane (premier lancement : téléchargement de plusieurs Go)"
ll_run "librelane --version; yosys -V; openroad -version; magic -dnull -noconsole --version; netgen -batch quit 2>&1 | head -2; klayout -v"

echo "==> PDK sky130 épinglé par LibreLane (ciel)"
ll_run "librelane --pdk-root '$PDK_ROOT' --pdk sky130A --smoke-test" | tail -5
ls "$PDK_ROOT"
