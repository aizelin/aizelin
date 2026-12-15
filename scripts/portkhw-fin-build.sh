#!/bin/bash
# Compile KHwSysQ KHwLQ KSpecRunQ KServedQ (lots A,B,C fusionnés) dans une copie de ~/portkhw-a-kb.
WT=/mnt/d/aizelin/RISC-V-portkhw-fin; B=$HOME/merge-neuf/deps/bedrock2; O=$HOME/portkhw-fin-kb
[ -d $O ] || cp -a $HOME/portkhw-a-kb $O
source $HOME/merge-neuf/env/versions.env; eval "$(opam env --switch="${OPAM_SWITCH}")"
cd $O
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/LiveVerif/src/LiveVerif LiveVerif -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q . ''"
for M in KHwSysQ KHwLQ KSpecRunQ KServedQ; do
  cp $WT/proofs/kernel/$M.v $O/$M.v
  if [ $M = KSpecRunQ ]; then printf '\nPrint Assumptions spec_run_inv_Q.\nPrint Assumptions spec_run_output_Q.\n' >> $M.v; fi
  if [ $M = KServedQ ]; then printf '\nPrint Assumptions hw_served_Q.\nPrint Assumptions hinvQOD_reset.\n' >> $M.v; fi
  eval timeout 3000 rocq c $flags $M.v > $M.log 2>&1; echo $M rc=$?
  grep -n -A12 "^Error" $M.log | head -30 | cut -c1-230
  grep -A8 "Axioms:\|Closed under" $M.log | cut -c1-200
done
