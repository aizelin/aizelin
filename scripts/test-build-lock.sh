#!/usr/bin/env bash
# Test de scripts/build-lock.sh (Linux/WSL, flock) : doublon refusé, places limitées, seuil de mémoire.
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export BUILD_LOCK_DIR; BUILD_LOCK_DIR=$(mktemp -d); trap 'rm -rf "$BUILD_LOCK_DIR"; kill $(jobs -p) 2>/dev/null' EXIT
export BUILD_LOCK_POLL=1 BUILD_LOCK_MEM_MB=1
bad=0
verdict() { local nom="$1" want="$2" got="$3"; if [ "$got" = "$want" ]; then echo "OK   $nom (code $got)"; else echo "ECHEC $nom : code $got, attendu $want"; bad=$((bad + 1)); fi; }
bash "$here/build-lock.sh" cible-a sleep 6 & sleep 1
BUILD_LOCK_WAIT=0 bash "$here/build-lock.sh" cible-a true 2>/dev/null; verdict "second lancement de la même cible refusé" 1 $?
BUILD_LOCK_WAIT=0 bash "$here/build-lock.sh" cible-b true 2>/dev/null; verdict "autre cible acceptée (place 2 sur 3)" 0 $?
bash "$here/build-lock.sh" cible-c sleep 5 & bash "$here/build-lock.sh" cible-d sleep 5 & sleep 1
BUILD_LOCK_WAIT=0 bash "$here/build-lock.sh" cible-e true 2>/dev/null; verdict "quatrième cible sans place : délai" 2 $?
wait
BUILD_LOCK_WAIT=2 BUILD_LOCK_MEM_MB=99999999 bash "$here/build-lock.sh" cible-f true 2>/dev/null; verdict "seuil de mémoire inatteignable : délai" 2 $?
BUILD_LOCK_WAIT=0 bash "$here/build-lock.sh" cible-a true 2>/dev/null; verdict "cible libre après la fin du premier" 0 $?
echo "$bad échec(s)"; [ "$bad" -eq 0 ]
