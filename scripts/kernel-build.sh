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
for f in AbsKernel KArr KCost KSend KRecv Kernel KTrapIrq KIso KCompile KKernelCost KLink KEnd KChain KKernelCostLog KStore KDom KChain2 KChain3 KConf KChain4 KChain5 KChain6 KChain7 KUCon KUConImg KChain8 KLayout KImageLayout KImageStat KExist KImageMem KImageBoot KImageEx KImageWords KImageHex KImageHex2 KRTEmbed KSafeImg KRTEmbedQ KRTEmbedQN KChain9 KFinal KReset KFinalC KHwInv KHwMem KHwIrq KHw KChain10 KHwL KIsoMem KHwIso KHwNI KOut KTwoRun KHwOut KLive KHwLive KHwProg KSpecRun KSysMem KSysProc KSysDev KSysExtr KHwSys KHwSysOut KBound KBoundSys KBoundDischarge KCycleN KRTEmbedQN2 KSafeN KHwSimN KHwCycles KResetN KServed; do
  echo "== $f"; eval rocq c $flags $f.v 2>&1 | grep -v "^Warning\|deprecated\|^\[\|^$\|tolerat\|higher level\|level at\|custom:\|^File.*characters" || true
  test -f $f.vo
done
printf 'Require KTrapIrq.\nPrint Assumptions KTrapIrq.kernel_trap_i_ok.\nRequire Import KEnd KIso KChain KChain2 KChain3 KChain4 KChain5 KChain6 KChain7 KChain8.\nRequire processor.KernelBoot processor.KernelUSys.\nPrint Assumptions KEnd.kernel_roundtrip.\nPrint Assumptions KIso.isolation_concrete.\nPrint Assumptions KChain.tramp_kernel_exit.\nPrint Assumptions KChain2.trap_cycle.\nPrint Assumptions KChain3.user_trap_cycle.\nPrint Assumptions KChain4.user_phase_cycle.\nPrint Assumptions KChain5.boot_phase_cycle.\nPrint Assumptions processor.KernelBoot.boot_encodes.\nPrint Assumptions processor.KernelBoot.boot_correct.\nPrint Assumptions KChain6.good_after_cycle.\nPrint Assumptions KChain6.loop_step.\nPrint Assumptions KChain6.live_all.\nPrint Assumptions KChain7.boot_good.\nPrint Assumptions KChain7.boot_live.\nPrint Assumptions KernelUSys.user_UT.\nPrint Assumptions KChain8.good2_after_cycle.\nPrint Assumptions KChain8.loop_step2.\nPrint Assumptions KChain8.live_all2.\nPrint Assumptions KChain8.boot_live2.\nRequire KImageStat.\nPrint Assumptions KImageStat.stat2_img.\nRequire KFinal.\nPrint Assumptions KFinal.system_runs.\nRequire KImageMem KImageBoot KImageEx.\nPrint Assumptions KImageMem.instrs_kernel_valid.\nPrint Assumptions KImageBoot.ctxs_img_all.\nPrint Assumptions KImageEx.E_pcode_ex.\nPrint Assumptions KImageEx.dynboot_img.\nPrint Assumptions KChain8.live_allA.\nPrint Assumptions KChain8.boot_liveA.\nPrint Assumptions KFinal.system_runs_abs.\nPrint Assumptions KFinal.abs_isolation.\nRequire KImageHex2.\nPrint Assumptions KImageHex2.img_mem_boot.\nPrint Assumptions KImageHex2.dynboot_hex.\nPrint Assumptions KImageHex2.Hled_img.\nPrint Assumptions KFinal.system_runs_hex.\nPrint Assumptions KFinal.system_runs_abs_hex.\nRequire KReset processor.KernelBootRT.\nPrint Assumptions processor.KernelBootRT.boot_RT.\nPrint Assumptions KReset.img_CodeAt.\nPrint Assumptions KReset.img_XAt.\nPrint Assumptions KReset.system_from_reset.\nRequire processor.KernelMT.\nPrint Assumptions processor.KernelMT.MT_tail.\nPrint Assumptions processor.KernelMT.MT_lw.\nPrint Assumptions processor.KernelMT.MT_sw.\nPrint Assumptions processor.KernelMT.MT_jal.\nPrint Assumptions processor.KernelMT.MT_csrrw.\nPrint Assumptions processor.KernelMT.MT_csrr.\nPrint Assumptions processor.KernelMT.MT_mret.\nRequire processor.KernelMT2.\nPrint Assumptions processor.KernelMT2.MT_saves.\nPrint Assumptions processor.KernelMT2.MT_loads.\nPrint Assumptions processor.KernelMT2.tramp_RT.\nPrint Assumptions processor.KernelMT2.trap_exit_RT.\nPrint Assumptions processor.KernelMT2.trap_entry_RT.\nRequire processor.KernelEmbedS.\nPrint Assumptions processor.KernelEmbedS.interpret_embed_S.\nPrint Assumptions processor.KernelEmbedS.RT_embed_S.\nRequire processor.KernelGateImg.\nPrint Assumptions processor.KernelFrame.RT_frame.\nPrint Assumptions processor.KernelGateImg.gate_img.\nPrint Assumptions processor.KernelGateImg.RT_embed_restricted.\nPrint Assumptions processor.KernelMT2.trap_exit_a0_RT.\nRequire processor.KernelMTN processor.KernelSnipN processor.KernelMT2N.\nPrint Assumptions processor.KernelMTN.MTN_tail.\nPrint Assumptions processor.KernelSnipN.MTN_snip.\nPrint Assumptions processor.KernelMT2N.tramp_RTN.\nPrint Assumptions processor.KernelMT2N.trap_exit_RTN.\nPrint Assumptions processor.KernelMT2N.trap_entry_RTN.\nPrint Assumptions processor.KernelMT2N.trap_exit_a0_RTN.\nRequire KCycleN.\nPrint Assumptions KCycleN.exit_cont_QN.\nPrint Assumptions KCycleN.tramp_kernel_exit_RT_QN.\nPrint Assumptions KCycleN.trap_cycle_RT_QN.\nRequire KRTEmbed KSafeImg.\nPrint Assumptions KRTEmbed.trap_cycle_RT.\nPrint Assumptions KRTEmbed.leaf_safe.\nPrint Assumptions KSafeImg.Fk_dom_img.\nPrint Assumptions KSafeImg.ksafe_img.\nPrint Assumptions processor.KernelUSys.user_store_confined.\nPrint Assumptions processor.KernelPmpProc.pmp_p0_store_confined.\nPrint Assumptions processor.KernelPmpProc.pmp_p1_store_confined.\nRequire KRTEmbedQ KChain9.\nPrint Assumptions KRTEmbedQ.leaf_safe_Q.\nPrint Assumptions KChain9.ksafeG_img.\nRequire processor.KernelUSysR KFinalC.\nPrint Assumptions processor.KernelUSysR.user_UTR.\nPrint Assumptions processor.KernelUSysR.UT_RM.\nPrint Assumptions KChain9.good2_step.\nPrint Assumptions KChain9.liveC_all.\nPrint Assumptions KFinalC.system_from_reset_C.\nRequire KHwInv KHwMem.\nPrint Assumptions KHwInv.sysinv_step.\nPrint Assumptions KHwInv.sysinv_reset.\nPrint Assumptions KHwMem.riscvMemInit_img.\nRequire KHwIrq KHw.\nPrint Assumptions KHwIrq.fetchok_of_unch.\nPrint Assumptions processor.KernelIrqRun.run1_irq.\nPrint Assumptions processor.KernelUnch.sat_unch.\nPrint Assumptions KHw.hinv_step.\nPrint Assumptions KHw.hinv_reset.\nPrint Assumptions KHw.hw_system.\nRequire KChain10 KHwL.\nPrint Assumptions KChain10.good2L_step.\nPrint Assumptions KChain10.boot_good2L.\nPrint Assumptions KHwL.system_from_reset_L.\nPrint Assumptions KHwL.hinvL_step.\nPrint Assumptions KHwL.hinvL_reset.\nPrint Assumptions KHwL.hw_system_abs.\nRequire KIsoMem KHwIso.\nPrint Assumptions KIsoMem.ksafeH_img.\nPrint Assumptions KIsoMem.good2L_iso_step.\nPrint Assumptions KHwIso.sysinvI_reset.\nPrint Assumptions KHwIso.hinvI_step.\nPrint Assumptions KHwIso.hinvI_reset.\nPrint Assumptions KHwIso.hw_system_iso.\nRequire processor.KernelPmpSnip.\nPrint Assumptions processor.KernelPmpSnip.Trip_snip.\nPrint Assumptions processor.KernelPmpSnip.MT_snip.\nPrint Assumptions processor.KernelUSys.user_load_confined.\nPrint Assumptions processor.KernelUSys.user_fetch_confined.\nRequire KOut.\nPrint Assumptions KChain9.ksafeGW_img.\nPrint Assumptions KOut.auto_next.\nPrint Assumptions KOut.goodO_step.\nPrint Assumptions KOut.system_from_reset_O.\nRequire KHwOut.\nPrint Assumptions KHwOut.sysinvO_log.\nPrint Assumptions KHwOut.hw_output.\nRequire KLive.\nPrint Assumptions KOut.goodO_step_m.\nPrint Assumptions KLive.goodO_reach.\nPrint Assumptions KLive.system_output_live.\nPrint Assumptions KLive.system_output.\nRequire KHwLive.\nPrint Assumptions KHwLive.runsTo_xle.\nPrint Assumptions KHwLive.hinvO_live.\nPrint Assumptions KHwLive.hw_output_live.\nRequire processor.KamiProgress.\nPrint Assumptions processor.KamiProgress.exec_fires.\nPrint Assumptions processor.KamiProgress.init_phase.\nPrint Assumptions processor.KamiProgress.proc_exec_progress.\nPrint Assumptions processor.KamiProgress.proc_progress.\nRequire processor.KamiPipeRelD.\nPrint Assumptions processor.KamiPipeRelD.p4mm_proc_stepSim.\nPrint Assumptions processor.KamiPipeRelD.p4mm_proc_init.\nPrint Assumptions processor.KamiPipeRelD.p4mm_behavior_rel.\nPrint Assumptions processor.KamiPipeRelD.p4mm_step_rel.\nPrint Assumptions processor.KamiPipeRelD.PipeRS_table.
Require processor.KamiPipeInvC processor.KamiPipeInv processor.KamiPipeProg.
Print Assumptions processor.KamiPipeInvC.p3st_prog_inv_ok.
Print Assumptions processor.KamiPipeInv.reachable_kinds.
Print Assumptions processor.KamiPipeInv.p4mm_kinv.
Print Assumptions processor.KamiPipeProg.progress_step.
Print Assumptions processor.KamiPipeProg.p4mm_progress.
Print Assumptions processor.KamiPipeProg.p4mm_progress_run.
Print Assumptions processor.KamiPipeProg.p4mm_progress_rel.
Print Assumptions processor.KamiPipeProg.p4mm_progress_proc.
Require processor.KamiHwProg KHwProg.
Print Assumptions processor.KamiHwProg.proc_step_class.
Print Assumptions processor.KamiHwProg.spec_step.
Print Assumptions processor.KamiHwProg.p4mm_spec_progress.
Require processor.KernelUSysN KBound.
Print Assumptions processor.KernelUSysN.user_UTN.
Print Assumptions processor.KernelCount.runsToN_trans.
Print Assumptions KBound.gap_deadline.
Require KBoundSys.
Print Assumptions KBoundSys.goodO_step_cnt.
Print Assumptions KBoundSys.output_char_cycles.
Require KBoundDischarge KSafeN.
Print Assumptions KBoundDischarge.kernelbound_of_ksafe.
Print Assumptions KSafeN.ksafeGWN_img_final.
Print Assumptions KSafeN.output_char_cycles_img.
Print Assumptions KSafeN.output_char_steps_img.
Print Assumptions KSafeN.output_char_cycles_sim.
Require KHwSimN processor.KamiHwSim.
Print Assumptions KHwSimN.liveI_evN.
Require KHwCycles.
Print Assumptions KHwCycles.hw_char_cycles.
Require KResetN processor.KernelBootN.
Print Assumptions KResetN.reset_boot_steps.
Require KServed.
Print Assumptions KServed.hw_served.
Print Assumptions processor.KernelBootN.boot_RTN.
Print Assumptions processor.KamiHwSim.p4mm_cycles_bound.
Print Assumptions processor.KamiHwLoaded.loaded_stable.
Print Assumptions processor.KernelHwSim.cycles_bound.
Print Assumptions processor.KernelCount.runsToN_of_metric.
Require processor.KernelCountRun processor.KernelCountGate KKernelCostLog KRTEmbedQN.
Print Assumptions processor.KernelCount.runsToN_of_metric_inv.
Print Assumptions processor.KernelCountRun.run1_cnt.
Print Assumptions processor.KernelCountRun.cstep_counted.
Print Assumptions processor.KernelCountGate.RTN_embed_restricted.
Print Assumptions KCost.cost_call.
Print Assumptions KKernelCost.kernel_trap_compiled_cost.
Print Assumptions KKernelCostLog.kernel_trap_compiled_log_N.
Print Assumptions KRTEmbedQN.kernel_exit_RTN_Q.
Require KRTEmbedQN2.
Print Assumptions KRTEmbedQN2.kernel_exit_RT_QN.
Print Assumptions KHwProg.liveI_ev.
Print Assumptions KHwProg.hinvO_ev.
Print Assumptions KHwProg.p4mm_output_progress.
Print Assumptions KHwProg.hw_output_progress.
Require KSpecRun.
Print Assumptions KSpecRun.spec_run_inv.
Print Assumptions KSpecRun.spec_run_output.
Require processor.KernelAbi.
Print Assumptions processor.KernelAbi.abi_contract.
Print Assumptions processor.KernelAbi.stubs_write_only.
Require processor.KernelUserNI KHwNI.
Print Assumptions processor.KernelUserNI.user_phase_ni.
Print Assumptions processor.KernelUserNI.user_phase_obs_ni.
Print Assumptions KHwNI.goodN_of.
Print Assumptions KHwNI.hw_system_ni.
Require KTwoRun.
Print Assumptions KTwoRun.phase_acts_congr.
Print Assumptions KChain9.ksafeGWA_img.
Print Assumptions KUConImg.UC_img.
' > pa.v
eval rocq c $flags pa.v 2>&1 | grep -v "^Warning\|deprecated" | tail -3000
