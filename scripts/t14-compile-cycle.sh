#!/bin/bash
# T14 lot 3c bis : compile KCycleN.v (proofs/kernel) hors build complet.  Prérequis : scripts/t14-compile-stubs.sh déjà passé
# (~/t14s contient KernelMT2N.vo ...) et un dossier KB de .vo du noyau (défaut ~/final-main3-kb, contient KRTEmbedQ.vo).
# Usage : scripts/t14-compile-cycle.sh   ; variables : ROOT (clone construit), KB, W (dossier de travail, défaut ~/t14cy), S (défaut ~/t14s)
set -e
ROOT=${ROOT:-$HOME/final-main3}
KB=${KB:-$HOME/final-main3-kb}
W=${W:-$HOME/t14cy}
S=${S:-$HOME/t14s}
B=$ROOT/deps/bedrock2
SRC=$(cd "$(dirname "$0")/.." && pwd)/proofs/kernel
source "$ROOT/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
mkdir -p "$W"; cp "$SRC/KCycleN.v" "$W"/; cd "$W"
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/LiveVerif/src/LiveVerif LiveVerif -Q $B/processor/src/processor processor -Q $S processor -Q $B/deps/kami/Kami Kami -Q $KB '' -Q $W ''"
eval /usr/bin/time -f "%es_%MKB" rocq c $flags KCycleN.v 2>&1 | grep -v "^Warning\|deprecated\|^\[\|^$\|tolerat\|higher level\|level at\|custom:\|characters"
test -f KCycleN.vo
printf 'Require KCycleN.\nPrint Assumptions KCycleN.exit_cont_QN.\nPrint Assumptions KCycleN.tramp_kernel_exit_RT_QN.\nPrint Assumptions KCycleN.trap_cycle_RT_QN.\n' > AssumpCy.v
eval rocq c $flags AssumpCy.v 2>&1 | grep -v "^Warning\|deprecated\|characters\|^$"
