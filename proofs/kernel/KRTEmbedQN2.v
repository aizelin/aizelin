(** T14 lot 3a bis : le noyau compilé suivi de la sortie, sous la forme de [KCycleN.KernelExitQN_spec]
    (interface avec le lot 3c) : [kernel_exit_RT_QN : KernelExitQN_spec (fun capn => KERNEL_COST_B capn + 54)].
    Preuve : [KRTEmbedQN.kernel_exit_RTN_Q] avec [nx := 54] et [HXC := KCycleN.exit_cont_QN]. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.

Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import processor.KernelPmpProc.
Require Import KRTEmbed KRTEmbedQ.
Require Import processor.KernelMTN processor.KernelMT2N processor.KernelCount.

Open Scope Z_scope.
Require Import KRTEmbedQN KKernelCost KCycleN.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Theorem kernel_exit_RT_QN : KernelExitQN_spec (fun capn => (Z.to_nat (KERNEL_COST_B capn) + 54)%nat).
Proof.
  unfold KernelExitQN_spec.
  intros p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
    R mH stack_lo Rdata0 Rx b h1 tramp_pc jal_imm Q.
  intros HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok HCfg Hhw Hpmp Hmpp Hcbm Hcb Hdom HQk.
  refine (kernel_exit_RTN_Q 54 p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts
            npn nen capn R mH stack_lo Rdata0 Rx b h1 tramp_pc jal_imm Q
            HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok HCfg Hhw Hpmp Hmpp Hcbm Hcb Hdom HQk _).
  intros b' mR Hnp' Hl1' Hcur' Hcbm' Hcb' HCfg' Hhw' Hra4' HK HQ.
  exact (exit_cont_QN p_funcs ret_addr stack_lo stack_hi Rdata0 Rx _ tramp_pc jal_imm cur cbase qbase tdom tsrc tdst curp ctxs qs
           doms srcs dsts npn nen capn (eq map.empty) b' mR h1 Q Hnp' Hl1' Hcur' Hcbm' Hcb' HCfg' Hhw' Hra4' HK HQ).
Qed.
