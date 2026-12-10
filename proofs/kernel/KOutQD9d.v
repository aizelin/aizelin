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
Require Import KOutQD6.
Require Import KChain10 KOutQM KOutQD4 KOutQD5 KOutQD8 KOutQD9.
Require Import KOutQD9a KOutQD9b.
Require Import KOutQD9a KOutQD9b KOutQD9c KOutQD9e.

(** * Lot D, khw-d20 : cas [Good2L imgP cs_img s] de [KOutQD9c.axs_relay_okC] (voir docs/port-khw-conception-armed.md).
    Consommateur 2 courant : un tour de trap mène à [Good2L s'] ([good2L_pre_offXIF]) ; [QQLF] en découle ; la disjonction vient de [relay_conv] ;
    [ArmedS s'] dans la branche [QInfoAX] se tire de [ArmedC s'] (CsrKeepN + [CfgInj_W0Same]) et de [PmpPc] du producteur repris. *)
Section StepQD9d.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem axs_relay_okC_good2L s : Good2L imgP cs_img s -> AXst 2%nat s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> CtxAllS s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => (((QQLF cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\
                                    ((ArmedS s' /\ HiNone s' /\ QInfoAX cs_img s') \/ (ArmedC s' /\ QInfoI 0 s'))) /\ PhaseIso imgP s s'))).
  Proof.
    intros Hg0 Hax HU HO HArm HCA HHn.
    destruct (AXst_QInfoXT 2%nat s Hax) as (cp & rp & HQI).
    pose proof (stat2_img E_pcode_ex) as HS2.
    pose proof Hg0 as Hg1.
    destruct Hg0 as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & Habs).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    pose proof (HArm curp ctxs qs R m0 mc0 h0 eq_refl HD) as HAC.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (Hne0 : (W2N curp <> 0)%nat).
    { revert HA. intros [Ht0 _]. cbn in Ht0. lia. }
    assert (Hhv : tt_hv (2%nat, false, cp, false, rp, false, 0%nat, 0%nat) = false) by reflexivity.
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                    TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
    { refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
    - intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp (CtxAll_CtxAllI _ 0%nat _ Hctx) HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      pose proof (cons_nextXT0 _ curp ctxs qs R m0 mc0 h0 t t' _ HD Hne0 HA Hhv Hlog (proj2 (proj2 HPt)) Hl HNW HX2) as Hg.
      assert (HPI : PhaseIso imgP s0 t')
        by exact (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)).
      pose proof (good2L_of_nextX cs_img curp ctxs qs t t' _ _ Hne0 Hctx Habs HNW Hg) as HG'.
      assert (Hn : nxt (2%nat, false, cp, false, rp, false, 0%nat, 0%nat) = (0%nat, false, cp, false, 0x1C10, false, 0%nat, 0%nat))
        by (cbn [nxt]; rewrite Bool.andb_false_r; reflexivity).
      pose proof (GoodXbaseT_QInfoXT _ _ _ Hg) as HQ'. rewrite Hn in HQ'.
      pose proof (relay_conv cp t' HG' HQ') as Hdisj.
      destruct HC as (curp' & ctxs' & qs' & R' & m & mc & hc & Hs' & HD' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HW0).
      assert (HAC' : ArmedC t').
      { destruct HAC as (Ame & Amv & Aci).
        intros c1 x1 q1 R1 m1 mc1 h1 Hs1 HD1.
        rewrite Hs' in Hs1.
        pose proof (f_equal (fun s => mpcsrs s) Hs1) as Eh. change (of_hw hc = of_hw h1) in Eh.
        injection Hs1 as Em Emc _. subst m1 mc1.
        destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD1) as (E1 & E2 & E3). subst c1 x1 q1.
        rewrite Hs' in HCKN. cbn in HCKN.
        destruct HCKN as (_ & B2 & _ & _ & _ & _ & B7).
        rewrite <- Eh.
        refine (conj B7 (conj (eq_trans B2 Amv) _)).
        exact (CfgInj_W0Same _ _ _ HW0 Aci). }
      assert (HGc : Good2L imgP cs_img t') by exact HG'.
      refine (conj (conj (conj (or_introl (conj HG' (conj HUt' Hoff))) (conj HUt' Hoff)) _) HPI).
      destruct Hdisj as [HQA | HQI].
      + left. refine (conj _ (conj (hinone_phase _ _ HHn HPI) HQA)).
        apply ArmedS_of_C; [exact HAC' | ].
        destruct HG' as (c1 & x1 & q1 & R1 & m1 & mc1 & h1 & Hs1 & HD1 & _ & _ & _ & _ & _ & Hpcc1 & _).
        destruct HQA as (c2 & x2 & q2 & R2a & m2 & mc2 & h2' & n & cp' & rp' & Hs2 & HD2 & _ & _ & _ & _ & _ & _ & _ & Hn2 & Hpc2 & _).
        intros c3 x3 q3 R3 m3 mc3 h3 Hs3 HD3.
        rewrite Hs1 in Hs2, Hs3.
        pose proof (f_equal (fun s => r_pmpcfg0 (mpcsrs s)) Hs2) as Eh2.
        pose proof (f_equal (fun s => r_pmpcfg0 (mpcsrs s)) Hs3) as Eh3.
        injection Hs2 as Em2 Emc2 _. injection Hs3 as Em3 Emc3 _. subst m2 mc2 m3 mc3.
        destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD1 HD2) as (F1 & F2 & F3).
        assert (Hcfg2 : h_pmpcfg0 h2' = h_pmpcfg0 h1) by (exact (eq_sym Eh2)).
        assert (Hcfg3 : h_pmpcfg0 h3 = h_pmpcfg0 h1) by (exact (eq_sym Eh3)).
        rewrite Hcfg3.
        pose proof Hpcc1 as Hpcc'. unfold PmpPc, CfgOfPc in Hpcc'. rewrite Hpc2, unsigned_pcZ in Hpcc'.
        * destruct Hpcc' as (_ & B & _). apply B.
          unfold ProlPc in Hn2; repeat (destruct Hn2 as [E | Hn2]; [ lia | ]); lia.
        * unfold ProlPc in Hn2; repeat (destruct Hn2 as [E | Hn2]; [ lia | ]); lia.
      + right. exact (conj HAC' HQI).
    - intros u' b _ Hpc' _ _ _ Ht. exfalso.
      destruct Hpc' as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Admitted.
End StepQD9d.
