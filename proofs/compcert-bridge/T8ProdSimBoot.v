(** * T8 : du démarrage de l'image à la simulation de CompCert du producteur, pour tous les tours

    [producer_sim_boot] : depuis l'état de démarrage de l'image (mêmes hypothèses que [T8LoopRound.producer_rounds]), le premier
    [ecall] (segment de démarrage, [s' = fold_left redS prod16 (reduce m)], exporté par [T8EcallFirstRegs]) puis son contrat du
    noyau (confinement : [T8ConfRun.confined_mD]) donnent, par [T8EcallFirstSim.prod_ecall_sim_real], l'état de CompCert [Q6 0]
    à la première reprise ([PostF_PostA]) ; [T8ProdSimRounds.loop_rounds_sim] le propage à toutes les rondes réelles. *)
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
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).


Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8EcallFirstProd t8.T8EcallFirstProdBootEnv t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallStep t8.T8LinkSegMain5
  t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8LinkLoop3 t8.T8ExecOutCongr t8.T8EcallLinkAsm t8.T8EcallProd t8.T8RoundGen t8.T8EcallFirstRegs t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkDet t8.T8LinkSegMain t8.T8LinkSegMain2 t8.T8LinkSegMain3 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8Rz t8.T8LinkSegRz.
Require Import t8.T8RoundSim t8.T8StepsRed t8.T8LoopRound t8.T8Link t8.T8ConfRun t8.T8Prod t8.T8Producer t8.T8Conf.

Require Import compcert.common.Globalenvs compcert.riscV.Asm.
Require Import t8.T8FirstSeg t8.T8EcallFirstSim t8.T8RoundOk t8.T8RoundSeg t8.T8RoundSegB t8.T8RoundSegC t8.T8EcallFirstRegs t8.T8ProdSimRounds t8.T8Prod t8.T8Producer.

Theorem producer_sim_boot (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0)
  (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      EcallLink s' mu /\ RiscvMachine.getPc mu = ZToReg 0x2074 /\
      forall n, runsToNonDet.runsTo XS t
        (fun s => PRS (cs_of (Wd 0) ctxs_img qs_img) 0x2078 0x2048 (nxtn n 0) s /\
                  exists S', SIMS Hp m0 S' (nxtn n 0) s).
Proof.
  intros Hok DB Hhi s0 Hs0.
  destruct (ecall_first_resume_regs mb h Hok DB Hhi s0 Hs0)
    as (m & mc & h2 & Hs & HD & s' & mu & mcu & t & DS & TS & Hl & Hpc & H8s & H1s & EqS & HU0 & Hpc0 & Hcfg0 & Hrun).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  exists s', mu, mcu, t. refine (conj DS (conj TS (conj Hl (conj Hpc _)))).
  intros n.
  eapply runsToNonDet.runsTo_trans; [exact Hrun|].
  intros s2 (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & Es & HD2 & Hnpc2 & HE2 & Hdom & Hl2 & Hpc2s & H8r & H1r
             & Hpa2 & Huh2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2 & Hcon).
  subst s2.
  assert (HPRS : PRS (cs_of (Wd 0) ctxs_img qs_img) 0x2078 0x2048 0 (sP m2 mc2 (of_hw h22) User)).
  { exists curp2, ctxs2, qs2, R2, m2, mc2, h22.
    exact (conj eq_refl (conj HD2 (conj Hpa2 (conj Huh2 (conj Hnpc2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj Hw2 (conj HDI2 (conj HE2 (conj Hdom (conj Hpc2s (conj H8r H1r))))))))))))))). }
  assert (Hc : ecall_contract_at (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) (T8Prod.mD m0)
                 (fold_left (fun s i => redS i s) prod16 (reduce m)) (getReg (RiscvMachine.getRegs m2) 11) (reduce m2)).
  { rewrite <- EqS. apply Hcon. rewrite Hcfg0. exact (confined_mD Hp m0 Hm0). }
  destruct (prod_ecall_sim_real Hp m0 Hm0 m (h_pmpcfg0 h2) (RiscvMachine.getXAddrs m) h2 HU0 Hpc0
              (getReg (RiscvMachine.getRegs m2) 11)) as (_ & Hs1).
  pose proof (Hs1 (reduce m2) Hc) as Hf.
  rewrite (step_jalr_redR (reduce m2) 0x2048 (or_introl eq_refl) H1r) in Hf.
  first [rewrite (PostF_PostA Hp m0 Hm0) in Hf | rewrite (PostF_PostA Hp m0) in Hf | rewrite PostF_PostA in Hf].
  assert (HQ : Inv 0 Q6) by first [exact (Inv_Q6 Hp m0 Hm0) | exact (Inv_Q6 Hp m0) | exact (Inv_Q6 Hp) | exact Inv_Q6].
  exact (loop_rounds_sim Hp m0 Hm0 (cs_of (Wd 0) ctxs_img qs_img) n Q6 0 ltac:(lia) _ HPRS (conj HQ Hf)).
Qed.

Print Assumptions producer_sim_boot.
