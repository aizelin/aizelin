#!/usr/bin/env bash
# Installe le compilateur Bluespec (bsc) pour régénérer le Verilog du processeur (J1).
# Usage : bash env/setup-bsc.sh [apt|build|all]   (défaut : all)
#   apt   : paquets système (GHC 9.4.7 d'Ubuntu, Tcl, outils). Demande root :
#           depuis Windows, `wsl -u root -- bash env/setup-bsc.sh apt`.
#   build : bibliothèque Haskell strict-concurrency (hash vérifié) puis bsc, en utilisateur normal.
# Résultat : $BSC_HOME (défaut ~/bsc-src/inst) contenant bin/bsc.
set -euo pipefail
phase="${1:-all}"
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
# shellcheck source=versions.env
source "$here/versions.env"
SRC="${BSC_SRC:-$HOME/bsc-src}"

if [ "$phase" = apt ] || [ "$phase" = all ]; then
  SUDO="sudo"; [ "$(id -u)" -eq 0 ] && SUDO=""
  echo "==> Paquets système pour bsc"
  $SUDO apt-get install -y ghc libghc-regex-compat-dev libghc-syb-dev libghc-old-time-dev \
    libghc-split-dev tcl-dev autoconf gperf flex bison libgmp-dev pkg-config
fi

if [ "$phase" = build ] || [ "$phase" = all ]; then
  [ "$(id -u)" -ne 0 ] || { echo "La phase build doit tourner en utilisateur normal." >&2; exit 1; }

  echo "==> strict-concurrency ${STRICT_CONCURRENCY_VERSION} (bsc l'exige ; pas de paquet Ubuntu)"
  # Le cabal d'Ubuntu (3.8) ne valide plus les clés de signature actuelles de Hackage : on récupère
  # donc la source en HTTPS et on vérifie son hash épinglé, au lieu de désactiver la vérification.
  if ! grep -q strict-concurrency <<<"$(ghc-pkg list --simple-output strict-concurrency 2>/dev/null)"; then
    tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
    curl -sSfL --proto '=https' --tlsv1.2 -o "$tmp/sc.tar.gz" \
      "https://hackage.haskell.org/package/strict-concurrency-${STRICT_CONCURRENCY_VERSION}/strict-concurrency-${STRICT_CONCURRENCY_VERSION}.tar.gz"
    echo "${STRICT_CONCURRENCY_SHA256}  $tmp/sc.tar.gz" | sha256sum -c -
    tar -xzf "$tmp/sc.tar.gz" -C "$tmp"
    ( cd "$tmp/strict-concurrency-${STRICT_CONCURRENCY_VERSION}" \
      && runghc Setup.lhs configure --user --prefix="$HOME/.cabal" \
      && runghc Setup.lhs build && runghc Setup.lhs install )
  fi

  echo "==> bsc ${BSC_TAG} (${BSC_REV})"
  if [ ! -d "$SRC/.git" ]; then
    mkdir -p "$SRC"; git -C "$SRC" init -q
    git -C "$SRC" remote add origin https://github.com/B-Lang-org/bsc.git
  fi
  git -C "$SRC" fetch -q --depth 1 origin "$BSC_REV"
  git -C "$SRC" checkout -q FETCH_HEAD
  git -C "$SRC" submodule update --init --depth 1
  ( cd "$SRC" && make -j"${JOBS:-6}" install-src > build.log 2>&1 )
  "$SRC/inst/bin/bsc" -v 2>&1 | head -1
fi
