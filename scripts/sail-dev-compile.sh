#!/usr/bin/env bash
# Mise au point : compile UN module de proofs/sail dans un clone déjà construit (les .vo des dépendances présents).
# Usage : WORK=... BED=... scripts/sail-dev-compile.sh Module   (journal : $WORK/Module.log)
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$root/env/versions.env"
eval "$(opam env --switch="$OPAM_SWITCH" --set-switch)"
WORK="${WORK:?}"; BED="${BED:?}"; lib="$WORK/lib"; mdl="$WORK/model"
base="-Q $BED/deps/coqutil/src/coqutil coqutil -Q $BED/deps/riscv-coq/src/riscv riscv -Q $BED/deps/kami/Kami Kami -Q $BED/processor/src/processor processor -R $lib/stdpp stdpp -R $lib/SailStdpp SailStdpp"
cd "$root"
python3 scripts/rocq-guard.py "${GARDE_KO:-9000000}" rocq c $base -R "$mdl" Riscv -R "$root/proofs/sail" Aizelin.Sail "proofs/sail/$1.v" >"$WORK/$1.log" 2>&1 && echo "OK $1" || { echo "ECHEC $1"; grep -A15 "^Error" "$WORK/$1.log" | head -40; exit 1; }
