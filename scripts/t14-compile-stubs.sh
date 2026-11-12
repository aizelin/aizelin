#!/bin/bash
# T14 lot 3c : compile hors build complet les fichiers KernelMTN/KernelSnipN/KernelMT2N (proofs/priv) contre un arbre
# bedrock2 dont le dossier processor est déjà construit.  Usage : scripts/t14-compile-stubs.sh [racine-du-clone-construit] [dossier]
set -e
ROOT=${1:-$HOME/final-main3}
W=$(cd "$(dirname "$0")/.." && pwd)
OUT=${2:-$HOME/t14s}
B=$ROOT/deps/bedrock2
source "$ROOT/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
mkdir -p "$OUT"; cd "$OUT"
for f in KernelCount KernelMTN KernelSnipN KernelMT2N KernelEmbedN; do cp "$W/proofs/priv/$f.v" .; done
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q $OUT processor"
for f in KernelCount KernelMTN KernelSnipN KernelMT2N KernelEmbedN; do
  echo "== $f"; rocq c $flags $f.v 2>&1 | grep -v "^Warning\|deprecated\|^\[\|^$\|tolerat\|higher level\|level at\|custom:" || true
  test -f $f.vo
done
cat > Assump.v <<'EOT'
Require processor.KernelMTN processor.KernelSnipN processor.KernelMT2N.
Print Assumptions processor.KernelMTN.MTN_tail.
Print Assumptions processor.KernelMTN.MTN_csrrw.
Print Assumptions processor.KernelMTN.MTN_mret.
Print Assumptions processor.KernelSnipN.MTN_snip.
Print Assumptions processor.KernelMT2N.MTN_saves.
Print Assumptions processor.KernelMT2N.MTN_loads.
Print Assumptions processor.KernelMT2N.tramp_RTN.
Print Assumptions processor.KernelMT2N.trap_exit_RTN.
Print Assumptions processor.KernelMT2N.trap_entry_RTN.
Print Assumptions processor.KernelMT2N.trap_exit_a0_RTN.
Check @processor.KernelMT2N.trap_entry_RTN.
Check @processor.KernelMT2N.trap_exit_a0_RTN.
Check @processor.KernelSnipN.MTN_snip.
EOT
echo "Require processor.KernelEmbedN. Print Assumptions processor.KernelEmbedN.RTN_embed." >> Assump.v
rocq c $flags Assump.v 2>&1 | grep -v "^Warning\|deprecated\|characters\|^$"
