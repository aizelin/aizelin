#!/usr/bin/env bash
# Verrou des calculs lourds (à sourcer) : places limitées, pas de doublon d'une même cible, attente de mémoire libre.
#
#   source "$(dirname "${BASH_SOURCE[0]}")/build-lock.sh"
#   build_lock CIBLE            # ou : build_lock_or_exit CIBLE
#
# CIBLE : nom de la construction (ex. kernel-build, formal-sched) ; une seule exécution à la fois par nom.
#   - doublon : refusé tout de suite (code 1), « déjà en cours » avec le PID du premier ;
#   - places  : N verrous flock ~/.cache/aizelin/slot-K.lock (K = 1..N) ; attend une place libre ;
#   - mémoire : attend que MemAvailable (/proc/meminfo) dépasse le seuil avant de rendre la main.
# Les verrous tiennent tant que le processus (et ses enfants) vit : rien à libérer, la mort du script les rend.
# Variables : BUILD_LOCK_SLOTS (défaut 3), BUILD_LOCK_MEM_MB (défaut 3000), BUILD_LOCK_WAIT (secondes d'attente
#   maximale, défaut 7200 ; 0 = ne pas attendre), BUILD_LOCK_DIR (défaut ~/.cache/aizelin), BUILD_LOCK_POLL (défaut 5 s).
# Codes : 0 verrou pris, 1 doublon, 2 délai dépassé (places ou mémoire), 3 flock absent.
# Pourquoi pas pgrep : `pgrep -f "rocq c"` ne voit pas `rocqworker --kind=compile` (compilations en double mesurées le 2026-12-08).

build_lock_mem_mb() { awk '/^MemAvailable:/ {printf "%d", $2 / 1024; exit}' /proc/meminfo; }

build_lock() {
  local cible="${1:?cible}" dir="${BUILD_LOCK_DIR:-$HOME/.cache/aizelin}"
  local n="${BUILD_LOCK_SLOTS:-3}" mem="${BUILD_LOCK_MEM_MB:-3000}" wait_s="${BUILD_LOCK_WAIT:-7200}" poll="${BUILD_LOCK_POLL:-5}"
  command -v flock >/dev/null || { echo "build-lock : flock absent" >&2; return 3; }
  mkdir -p "$dir" || return 3
  local nom="${cible//[^A-Za-z0-9_.-]/_}"
  exec {BUILD_LOCK_TFD}>>"$dir/cible-$nom.lock" || return 3
  if ! flock -n "$BUILD_LOCK_TFD"; then
    echo "build-lock : « $cible » est déjà en cours (PID $(cat "$dir/cible-$nom.pid" 2>/dev/null || echo ?)) : refus du doublon" >&2
    exec {BUILD_LOCK_TFD}>&-; return 1
  fi
  echo $$ > "$dir/cible-$nom.pid"
  local t0=$SECONDS k got=0
  while :; do
    for ((k = 1; k <= n; k++)); do
      exec {BUILD_LOCK_SFD}>>"$dir/slot-$k.lock"
      if flock -n "$BUILD_LOCK_SFD"; then got=$k; break; fi
      exec {BUILD_LOCK_SFD}>&-
    done
    [ "$got" -gt 0 ] && break
    if [ $((SECONDS - t0)) -ge "$wait_s" ]; then echo "build-lock : aucune place libre sur $n après ${wait_s} s" >&2; return 2; fi
    sleep "$poll"
  done
  while [ "$(build_lock_mem_mb)" -lt "$mem" ]; do
    if [ $((SECONDS - t0)) -ge "$wait_s" ]; then
      echo "build-lock : MemAvailable $(build_lock_mem_mb) Mo < $mem Mo après ${wait_s} s" >&2; return 2; fi
    sleep "$poll"
  done
  echo "build-lock : « $cible » démarre (place $got/$n, MemAvailable $(build_lock_mem_mb) Mo)" >&2
}

build_lock_or_exit() { build_lock "$@" || exit $?; }

# lancé directement : build-lock.sh CIBLE commande... (verrou puis exécution de la commande)
if [ "${BASH_SOURCE[0]}" = "$0" ]; then
  [ $# -ge 2 ] || { echo "usage : source build-lock.sh ; ou : build-lock.sh CIBLE commande [args...]" >&2; exit 2; }
  c="$1"; shift; build_lock_or_exit "$c"; exec "$@"
fi
