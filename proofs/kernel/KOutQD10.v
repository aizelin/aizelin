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
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys processor.KernelUIdle.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR processor.KernelPmpProc coqutil.Byte riscv.Utility.runsToNonDet.

Require Import processor.KernelPmpProc processor.KernelUSysR processor.KernelProg processor.KernelAnd.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KUConNodeP KOutP KOutQ KStepIF KGoodIB KHwInvI.

Require Import KLoopI KSafeGI KCfgInj KExitCsr KIrqCycle KGood2I KNodeInv KUserAl KNodeInvA KSafeGOI KStepIA KTrapG KChain6. 
Require Import KSiteExt KCfgInj KUserPC.
Require Import KImageHex KImageHex2 KReset KFinalC KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KStepIB KStepIC KSiteExtImg KIrqMem KIrqPend KMemU KNodeInvL KResumeB KFrameL4c KStepID KStepIBn KStepIF KStepIG KIsoMem KMemHi KHiNone KFrameL4 KSafeO KSafeGI KSafeGOI KGoodIB KNodeInv KNodeInvA KUserAl KXProg KStepIGH KLogU KXsProg KTrapG KStepI KStepIA KGood2I KLoopI KHwInvI KHwMem KHwMie KIrqPhase KIrqDrive.
Require Import processor.KernelUnch processor.KernelUserNI processor.KernelPmpSnip.
Require Import KOutQW.
Require Import KOutQS KOutQT KOutQI KOutQI2 KOutQI3 KOutQK.
Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Require Import KUConProl KUConProlQI KOutQJ KOutQN KHwOutD KOutQD KOutQL.
Open Scope Z_scope. Close Scope ilist_scope. Close Scope string_scope.
Local Notation word := (bits 32).
Require Import KOutQD2 KOutQD3 KOutQO KHwOutQ KOutQD7.
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

Require Import KOutQD6 KOutQO.
Local Notation M := (free action result).
Section StepQD10.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Variable Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** Copie de [KHwOutQ.prolA_QO] : la branche interruption se règle par [irq_AX0] (nœud [PNodeX] porté par [UT_XSI_TAULHQI]). *)
  Theorem prolA_QOD_ok : forall s, QInfoAX cs_img s -> Unch img_mem xs_img2 s -> ArmedS s -> HiNone s -> SysInvQOD s.
  Proof.
    intros s HQ HU Harm Hhn. unfold SysInvQOD. pose proof HQ as HQo.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct HQ as (curp & ctxs & qs & R & m0 & mc0 & h0 & n & cp & rp & Hs & HD & Hpmp & Hhi & Hnpc & Hctx & Habs & Hlog & Hc
                    & Hn & Hpc & Hrg & HR & HQ).
    pose proof (Harm curp ctxs qs R m0 mc0 h0 Hs HD) as (HArm & Hcfginj).
    pose proof HArm as HArm'.
    destruct HArm as (Hc0 & _ & _).
    subst s.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    assert (HEc : UEnv cfgP0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) h0) by (rewrite <- Hc0; exact HE0).
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hnr : 0x2000 <= n <= 0x202c) by (unfold ProlPc in Hn; lia).
    assert (Hal : AlPc s0).
    { unfold AlPc. cbn [mpbase getMachine s0]. rewrite Hpc.
      destruct Hn as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ]; vm_compute; reflexivity. }
    assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
    { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
    assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                      (RiscvMachine.getLog m0) h0 s0).
    { refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
      rewrite Hnpc, Hpc. reflexivity. }
    assert (Hps : psite 0x2030 = 0x2074) by (vm_compute; reflexivity).
    assert (Hpx : px8 0x2030 0 = 0) by (vm_compute; reflexivity).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite 0x2030) /\
                     PW 0x2030 0 (psite 0x2030) (RiscvMachine.getRegs mu)))).
    { unfold UT. eapply runsToNonDet.runsTo_weaken;
        [ exact (prol_run n (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                   (RiscvMachine.getLog m0) h0 HEc Hn Hrg s0 HUst) | ].
      intros t Hq.
      assert (Htany : TrapAny (RiscvMachine.getLog m0) h0 t).
      { refine (TrapAt_any _ _ _ _ _ _ Hq (fun m x H => eq_rect _ (fun c => UEnv c m x h0) H _ (eq_sym Hc0)) _ _).
        - intros r Hr'. left. exact (conj eq_refl (proj1 Hr')).
        - apply cfgpc0; [lia | exact Hc0]. }
      refine (conj _ _).
      - unfold phase_log. match goal with |- context [if ?c then _ else _] => replace c with false by first [exact Hnot | exact (eq_sym Hnot)] end. exact Htany.
      - destruct Hq as (mu & mcu & HTS & Hpcu & (HSR & HSV) & _).
        exists mu, mcu. refine (conj HTS (conj _ _)).
        + rewrite Hps. exact Hpcu.
        + unfold PW. rewrite Hpx.
          refine (conj eq_refl (conj (proj1 HSV) (conj (fun _ => conj HSR HSV) (fun H => _)))).
          rewrite Hps in H. vm_compute in H. discriminate H. }
    pose proof (UT_rel _ s0 _ eq_refl Hprot (StConf_of_hw h0 Hpmp) Hhn HUT) as HUTr.
    assert (HPc0 : PmpPc (RiscvMachine.getPc m0) h0).
    { unfold PmpPc. rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by (unfold ProlPc in Hn; lia). apply cfgpc0; [lia | exact Hc0]. }
    assert (HI0 : PNodeX (RiscvMachine.getLog m0) h0 s0).
    { left. exists n, (RiscvMachine.getRegs m0), (RiscvMachine.getMem m0), (RiscvMachine.getXAddrs m0).
      exact (conj Hn (conj Hrg (conj HEc HUst))). }
    refine (UT_XSI_TAULHQI _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              (PNodeX (RiscvMachine.getLog m0) h0)
              eq_refl eq_refl Hprot HU Hnn Hal (nommio_P0 h0 Hpmp Hc0) (StConf_of_hw h0 Hpmp) Hhn HI0
              (fun u mid => pnodeX_step (RiscvMachine.getLog m0) h0 u mid) HUTr _ _ _).
    - intros t ((HTA & _) & _) _ _. exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      destruct HPt as ((_ & Hmu) & HRel).
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp (CtxAll_CtxAllI _ 0%nat _ Hctx) HPC HTS HTA) as HRT.
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone. left.
      assert (Hl0 : logOf t' = outlog 0) by (rewrite Hl; unfold phase_log; match goal with |- context [if ?c then _ else _] => replace c with false by first [exact Hnot | exact (eq_sym Hnot)] end; exact Hlog).
      pose proof (phiso_of imgP s0 t t' (fun x Hown => proj2 HRel x Hown) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)) as HPI.
      pose proof (Good2L_of_CycPostI _ cs_img 0%nat curp ctxs qs _ _ ltac:(rewrite img_npn; lia) ltac:(rewrite img_npn; lia) Hc Habs HC) as HG.
      exists 0%nat. refine (conj (qqiF_of _ t' (or_introl (conj HG (conj HUt' Hoff))) (hinone_phase s0 t' Hhn HPI)) _).
      exact (GoodOQIbase_QInfoI _ _ (case_QPSAX 0%nat curp ctxs qs R m0 mc0 h0 t t' 0x2030 0 cp rp HD Hc HR HQ Hps
               ltac:(rewrite Hpx; vm_compute; reflexivity) Hmu Hl0 HNW)).
    - intros u' b HUu Hpc' Hun Hnn' Hal' Hl Hlo Hmh Hhn' HIu Ht.
      destruct (irq_AX0 curp ctxs qs R m0 mc0 h0 cp rp u' b _ HD Hpmp Hhi Hctx Habs Hlog Hc HR HQ HArm' Hcfginj Hnn Hhn HPc0
                  (fun t Pt => conj (TrapAny_mode _ _ _ (proj1 (proj1 Pt))) (proj1 (proj1 Pt)))
                  Hpc' HUu Hun Hnn' Hal' Hl Hlo Hmh HIu Ht) as (Hv & HX).
      refine (conj Hv _).
      eapply runsToNonDet.runsTo_weaken; [exact HX|]. intros t Ht'. right. exact Ht'.
  Qed.
End StepQD10.
Check prolA_QOD_ok.
Print Assumptions prolA_QOD_ok.
