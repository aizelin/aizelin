(** * T8 (B1'') : le premier état utilisateur du consommateur, prêt pour le crt0

    DÉMONTRÉ : [cons_start_priv] : depuis l'état de départ de l'image (hypothèses de [kernel_switch_first_user]), le
    noyau atteint le premier état utilisateur du consommateur [s1 = (m1, mc1, h21, User)] et pour celui-ci les trois
    prémisses de [T8LinkSegCons.cons_crt0_priv] tiennent : [UEnv cfgP1 (getMem m1) (getXAddrs m1) h21] (par [UEnv_of_Dyn] et
    [h_pmpcfg0 h21 = cfgP1], de [kernel_switch_first_user]), [getPc m1 = pcZ 0x3000] et [getNextPc m1 = getPc m1 + 4] ; la
    conclusion de [cons_crt0_priv] (les trois premiers pas du crt0 sur la machine privilégiée) en découle pour [s1]. *)
Require Import Coq.Lists.List.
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
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.
Require Import KChain9 KChain10 KIsoMem.
Require Import coqutil.Word.LittleEndianList.
Require Import KHwInv KImageHex2 t8.T8Kernel processor.KernelPmpProc processor.KernelPmpSnip.
Require KOut KImageHex.
Require compcert.common.Memory compcert.common.Values compcert.common.AST compcert.lib.Integers.
Require Import t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Validate t8.T8Real.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3 t8.T8LinkSegCons.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Theorem cons_start_priv (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\
    runsToNonDet.runsTo XS s0
      (fun s1 => exists m1 mc1 h21,
         s1 = mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User /\
         UEnv cfgP1 (RiscvMachine.getMem m1) (RiscvMachine.getXAddrs m1) h21 /\
         RiscvMachine.getPc m1 = pcZ 0x3000 /\
         RiscvMachine.getNextPc m1 = Utility.add (RiscvMachine.getPc m1) (ZToReg 4) /\
         exists mp', det_run interp_action_priv (runN 3)
            (mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User) tt mp' /\
          same_base (mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User) mp' /\
          exists s', Rpm DomU (of_hw h21) User (start s') mp' /\
            (pc s' = ZToReg (12288 + 8 + 16) /\ npc s' = ZToReg (12288 + 8 + 16) /\
             regs s' 1 = ZToReg (12288 + 12) /\ regs s' 2 = ZToReg (12288 + 20480) /\
             forall x, x <> 1 -> x <> 2 -> regs s' x = regs (reduce m1) x)).
Proof.
  intros Hok DB Hhi s0 Hs0.
  destruct (kernel_switch_first_user mb h Hok DB Hhi s0 Hs0) as (m & mc & h2 & Hs & HD & HR).
  exists m, mc, h2. refine (conj Hs _).
  eapply runsToNonDet.runsTo_weaken; [exact HR|].
  intros s1 (curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Es1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1 & E1 & Hpc1 & Hcfg1 & _).
  pose proof (UEnv_of_Dyn imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 (stat2_img E_pcode_ex) HD1 Huh1) as UE.
  rewrite Hcfg1 in UE.
  assert (Hpc : RiscvMachine.getPc m1 = pcZ 0x3000) by exact Hpc1.
  assert (Hnpc : RiscvMachine.getNextPc m1 = Utility.add (RiscvMachine.getPc m1) (ZToReg 4)) by exact Hnn1.
  exists m1, mc1, h21. refine (conj Es1 (conj UE (conj Hpc (conj Hnpc _)))).
  exact (cons_crt0_priv m1 cfgP1 h21 mc1 UE eq_refl Hpc Hnpc).
Qed.

Print Assumptions cons_start_priv.
