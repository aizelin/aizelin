#!/usr/bin/env bash
# J9 : environnement commun des scripts asic-*.sh (à sourcer).
# Outils hors dépôt dans ~/asic-tools (ASIC_TOOLS) : nix-portable, LibreLane, PDK sky130 (ciel).
# Versions épinglées ici ; scripts/asic-setup.sh les installe.
ASIC_TOOLS="${ASIC_TOOLS:-$HOME/asic-tools}"
NP_VERSION="v012"
# condensé relevé au premier téléchargement (2026-10-30) : la page de version n'en publie pas
NP_SHA256="b409c55904c909ac3aeda3fb1253319f86a89ddd1ba31a5dec33d4a06414c72a"
LIBRELANE_TAG="3.0.16"
# nix-portable : magasin Nix dans $ASIC_TOOLS/.nix-portable, exécution dans un espace de noms utilisateur
# (bwrap), donc sans sudo ; le cache binaire est celui de LibreLane (FOSSi Foundation).
export NP_LOCATION="$ASIC_TOOLS"
export NP_RUNTIME="${NP_RUNTIME:-bwrap}"
export TMPDIR="$ASIC_TOOLS/tmp"
export NIX_CONFIG="extra-substituters = https://nix-cache.fossi-foundation.org
extra-trusted-public-keys = nix-cache.fossi-foundation.org:3+K59iFwXqKsL7BNu6Guy0v+uTlwsxYQxjspXzqLYQs=
extra-experimental-features = nix-command flakes"
export PDK_ROOT="$ASIC_TOOLS/pdk"
# nombre de fils de LibreLane (routage, STA par coin, DRC KLayout) : la mémoire de WSL est partagée
export _OPENLANE_MAX_CORES="${ASIC_JOBS:-3}"
# version d'open_pdks épinglée par LibreLane 3.0.16 (librelane/pdk_hashes.yaml), téléchargée par ciel
PDK_HASH="8afc8346a57fe1ab7934ba5a6056ea8b43078e71"
SKY130A="$PDK_ROOT/ciel/sky130/versions/$PDK_HASH/sky130A"
NP="$ASIC_TOOLS/bin/nix-portable"
LL_SRC="$ASIC_TOOLS/librelane-$LIBRELANE_TAG"
mkdir -p "$TMPDIR" "$PDK_ROOT"

# ll_run CMD... : exécute CMD dans l'environnement Nix de LibreLane (outils : yosys, openroad, magic,
# netgen, klayout, ciel, librelane).
ll_run() { "$NP" nix-shell "$LL_SRC/shell.nix" --run "$*"; }
