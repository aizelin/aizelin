#!/bin/bash
# Compile les preuves du micronoyau (proofs/kernel) contre un arbre bedrock2 dont le dossier
# processor est déjà construit (make processor). Usage : scripts/kernel-build.sh [racine-du-clone]
# Le résultat (.vo) va dans $OUT (par défaut ~/kernel-build).
set -e
ROOT=${1:-$HOME/risc-v}
B=$ROOT/deps/bedrock2
OUT=${OUT:-$HOME/kernel-build}
source "$ROOT/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
mkdir -p "$OUT"; cp "$(dirname "$0")"/../proofs/kernel/*.v "$OUT"/
cd "$OUT"
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/LiveVerif/src/LiveVerif LiveVerif -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q . ''"
for f in AbsKernel KArr KSend KRecv Kernel KIso KCompile KLink KEnd KChain KStore KDom KChain2 KChain3 KConf KChain4 KChain5 KChain6 KChain7 KChain8 KLayout KImageLayout KImageStat KExist KImageMem KImageBoot KImageEx KFinal; do
  echo "== $f"; eval rocq c $flags $f.v 2>&1 | grep -v "^Warning\|deprecated\|^\[\|^$\|tolerat\|higher level\|level at\|custom:\|^File.*characters" || true
  test -f $f.vo
done
printf 'Require Import KEnd KIso KChain KChain2 KChain3 KChain4 KChain5 KChain6 KChain7 KChain8.\nRequire processor.KernelBoot processor.KernelUSys.\nPrint Assumptions KEnd.kernel_roundtrip.\nPrint Assumptions KIso.isolation_concrete.\nPrint Assumptions KChain.tramp_kernel_exit.\nPrint Assumptions KChain2.trap_cycle.\nPrint Assumptions KChain3.user_trap_cycle.\nPrint Assumptions KChain4.user_phase_cycle.\nPrint Assumptions KChain5.boot_phase_cycle.\nPrint Assumptions processor.KernelBoot.boot_encodes.\nPrint Assumptions processor.KernelBoot.boot_correct.\nPrint Assumptions KChain6.good_after_cycle.\nPrint Assumptions KChain6.loop_step.\nPrint Assumptions KChain6.live_all.\nPrint Assumptions KChain7.boot_good.\nPrint Assumptions KChain7.boot_live.\nPrint Assumptions KernelUSys.user_UT.\nPrint Assumptions KChain8.good2_after_cycle.\nPrint Assumptions KChain8.loop_step2.\nPrint Assumptions KChain8.live_all2.\nPrint Assumptions KChain8.boot_live2.\nRequire KImageStat.\nPrint Assumptions KImageStat.stat2_img.\nRequire KFinal.\nPrint Assumptions KFinal.system_runs.\nRequire KImageMem KImageBoot KImageEx.\nPrint Assumptions KImageMem.instrs_kernel_valid.\nPrint Assumptions KImageBoot.ctxs_img_all.\nPrint Assumptions KImageEx.E_pcode_ex.\nPrint Assumptions KImageEx.dynboot_img.\nPrint Assumptions KChain8.live_allA.\nPrint Assumptions KChain8.boot_liveA.\nPrint Assumptions KFinal.system_runs_abs.\nPrint Assumptions KFinal.abs_isolation.\nRequire processor.KernelMT.\nPrint Assumptions processor.KernelMT.MT_tail.\nPrint Assumptions processor.KernelMT.MT_lw.\nPrint Assumptions processor.KernelMT.MT_sw.\nPrint Assumptions processor.KernelMT.MT_jal.\nPrint Assumptions processor.KernelMT.MT_csrrw.\nPrint Assumptions processor.KernelMT.MT_csrr.\nPrint Assumptions processor.KernelMT.MT_mret.\nRequire processor.KernelMT2.\nPrint Assumptions processor.KernelMT2.MT_saves.\nPrint Assumptions processor.KernelMT2.MT_loads.\nPrint Assumptions processor.KernelMT2.tramp_RT.\nPrint Assumptions processor.KernelMT2.trap_exit_RT.\nPrint Assumptions processor.KernelMT2.trap_entry_RT.\nRequire processor.KernelEmbedS.\nPrint Assumptions processor.KernelEmbedS.interpret_embed_S.\nPrint Assumptions processor.KernelEmbedS.RT_embed_S.\n' > pa.v
eval rocq c $flags pa.v 2>&1 | grep -v "^Warning\|deprecated" | tail -170
