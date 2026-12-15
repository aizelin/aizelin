#!/bin/bash
# Compile KSpecRunQ et KServedQ dans une copie de ~/merge-neuf-out/kb (jamais d'écriture dans l'original).
WT=/mnt/d/aizelin/RISC-V-portkhw-c; B=$HOME/merge-neuf/deps/bedrock2; O=$HOME/portkhw-c-kb
[ -d $O ] || cp -a $HOME/merge-neuf-out/kb $O
source $HOME/merge-neuf/env/versions.env; eval "$(opam env --switch="${OPAM_SWITCH}")"
cd $O
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/LiveVerif/src/LiveVerif LiveVerif -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q . ''"
for M in "$@"; do
  cp $WT/proofs/kernel/$M.v $O/$M.v
  eval timeout 1500 rocq c $flags $M.v > $M.log 2>&1; echo $M rc=$?
  grep -n -A12 "^Error" $M.log | head -30 | cut -c1-230
  tail -n 12 $M.log | cut -c1-200
done
