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
Require Import KOutQD9a KOutQD9b KOutQD9c KOutQD9e KOutQD9d KOutQD10.

(** * Lot D, khw-d24 : assemblage (KOutQD11). Étape 1 : [axs_relay_okC] ; étape 2 : [axs_cons_okC] ([ArmedC] et [CtxAllS] portés par le tour du consommateur). *)
Section StepQD11.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem axs_relay_okC_full s : AXst 2%nat s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> CtxAllS s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => (((QQLF cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\
                                    ((ArmedS s' /\ HiNone s' /\ QInfoAX cs_img s') \/ (ArmedC s' /\ QInfoI 0 s'))) /\ PhaseIso imgP s s'))).
  Proof.
    intros H2 HU HO HA HC HH.
    pose proof H2 as H2'. destruct H2' as ((Hqq & _) & _). destruct Hqq as (Hq & _).
    destruct Hq as [(Hg & _ & _) | (HIO & _ & _)].
    - exact (axs_relay_okC_good2L Hled s Hg H2 HU HO HA HC HH).
    - exact (axs_relay_okC_IB Hled s (conj HIO (conj HU HO)) H2 HU HO HA HC HH).
  Qed.

  (** Après un cycle de trap depuis un processus courant <> 0 : [ArmedC] et [CtxAllS] se portent (CsrKeepN, W0Same, CtxAll du cycle). *)
  Lemma cycle_CCtx curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0 (mem : _) (sf : MPrivMachine) :
    Dyn imgP curp ctxs qs R m0 mc0 h0 -> r_meie (of_hw h0) = 0 -> r_mtvm (of_hw h0) = 0 -> CfgInj (pr_npn imgP) ctxs ->
    CycPostI imgP 0%nat curp ctxs qs mem sf -> CsrKeepN (of_hw h0) (mpcsrs sf) ->
    W2N curp <> 0%nat -> CtxAll (pr_npn imgP) ctxs ->
    ArmedC sf /\ CtxAllS sf.
  Proof.
    intros HD Hme Hmv Hcfg HC HCKN Hne HCtx0.
    destruct HC as (curp' & ctxs' & qs' & R' & m & mc & hc & Hs' & HD' & _ & _ & _ & _ & Hctx' & HCall & _ & Hslots & _ & _ & _ & _ & _ & _ & HW0).
    subst sf. cbn [mpcsrs] in HCKN.
    destruct HCKN as (_ & B2 & _ & _ & _ & _ & B7).
    split.
    - intros c1 x1 q1 R1 m1 mc1 h1 Hs1 HD1.
      pose proof (f_equal (fun s => mpcsrs s) Hs1) as Eh. change (of_hw hc = of_hw h1) in Eh.
      injection Hs1 as Em Emc _. subst m1 mc1.
      destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD1) as (E1 & E2 & E3). subst c1 x1 q1.
      rewrite <- Eh.
      exact (conj B7 (conj (eq_trans B2 Hmv) (CfgInj_W0Same _ _ _ HW0 Hcfg))).
    - intros c1 x1 q1 R1 m1 mc1 h1 Hs1 HD1.
      injection Hs1 as Em Emc _. subst m1 mc1.
      destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD1) as (E1 & E2 & E3). subst c1 x1 q1.
      pose proof (Hslots Hne) as Hsl.
      assert (Hp0 : (0 < pr_npn imgP)%nat) by (rewrite img_npn; lia).
      refine (CtxAllI_CtxAll _ 0%nat ctxs' Hctx' Hp0 _).
      unfold slot. rewrite (Hsl 32%nat ltac:(lia)), (Hsl 1%nat ltac:(lia)), (Hsl 8%nat ltac:(lia)).
      exact (proj1 HCtx0 0%nat Hp0).
  Qed.

  Theorem good2L_pre_offXIFC (cs : CS) k a : forall s, Good2L imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s ->
    tt_t a <> 0%nat -> tt_hv a = false ->
    runsTo XSI s (PreM (fun s' => ((Good2L imgP cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\ QInfoXT k (nxt a) s' /\ ArmedC s' /\ CtxAllS s')).
  Proof.     intros s Hg HQI HU HO HAC Hnz Hhv.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & Habs).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    destruct (HAC curp ctxs qs R m0 mc0 h0 eq_refl HD) as (Hme0 & Hmv0 & Hcfg0).
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (Hne0 : (W2N curp <> 0)%nat).
    { revert HA Hnz. destruct a as [ [ [ [ [ [ [t0 py] cp] hv] rp] rv] q0n] q1n]. intros [Ht0 _] Hnz. cbn [tt_t] in Hnz. lia. }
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
      + intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
      + intros sl t HPC HTS HTA HPt HUt.
        pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp (CtxAll_CtxAllI _ 0%nat _ Hctx) HPC HTS HTA) as HRT.
        apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
        refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
        intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
        apply runsToNonDet.runsToDone.
        pose proof (cons_nextXT0 k curp ctxs qs R m0 mc0 h0 t t' a HD Hne0 HA Hhv Hlog (proj2 (proj2 HPt)) Hl HNW HX2) as Hg.
        assert (HPI : PhaseIso imgP s0 t')
          by exact (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)).
        refine (conj (conj (conj (good2L_of_nextX cs curp ctxs qs t t' _ (nxt a) Hne0 Hctx Habs HNW Hg) (conj HUt' Hoff)) HPI) _).
        exact (conj (GoodXbaseT_QInfoXT _ _ _ Hg) (cycle_CCtx curp ctxs qs R m0 mc0 h0 _ t' HD Hme0 Hmv0 Hcfg0 HC HCKN Hne0 Hctx)).
      + intros u' b _ Hpc' _ _ _ Ht. exfalso.
        destruct Hpc' as (_ & Hcs & _).
        refine (IrqOffI_not_taken b u' _ Ht).
        destruct HO as (HO1 & HO2).
        exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.

  Theorem goodIBnL_preXIF0C (cs : CS) k a : forall s, GoodIBnLF imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> CtxAllS s ->
    tt_hv a = false ->
    runsTo XSI s (PreM (fun s' => (((GoodIBnLF imgP cs s' \/ GoodIBrLF imgP cs s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  QInfoXT k (nxt a) s' /\ ArmedC s' /\ CtxAllS s')).
  Proof. intros s Hg HQI HU HO HAC HCS Hhv.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hne & Hust & Hpcc & Habs & Hf).
    destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & Hp0 & Hctx & Hcfg & Hpend & HCKb & Hmeie).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    destruct (HAC curp ctxs qs R m0 mc0 h0 eq_refl HD) as (Hme0 & Hmv0 & Hcfg0).
    pose proof (HCS curp ctxs qs R m0 mc0 h0 eq_refl HD) as HCtxA.
    assert (Hp03 : (p0 < 3)%nat) by (rewrite img_npn in Hp0; exact Hp0).
    pose proof Hpend as Hpend0.
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    assert (Hp00 : p0 = 0%nat).
    { refine (p0_zero_nX k curp ctxs qs m0 p0 hu (AutoXT_AutoXI _ _ _ _ _ _ HA) Hp03 Hne Hf Hpmpu _).
      exact (proj2 Hctx p0 Hp0). }
    subst p0.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                  TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
    { refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (Hne0 : (W2N curp <> 0)%nat) by exact Hne.
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
    - intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      refine (conj (conj (conj (goodIBnL_after_cycleF cs 0%nat curp ctxs qs R m0 mc0 h0 t t' u cs0 hu HS2 HD Hhi Hp0 Hcfg Hpend0 Hne HCKb Hmeie (proj1 (proj2 HPt)) HC HCKN HX2 Hf Habs)
                  (conj HUt' Hoff)) (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)))
                  _).
      pose proof (cons_nextXT0 k curp ctxs qs R m0 mc0 h0 t t' a HD Hne0 HA Hhv Hlog (proj2 (proj2 HPt)) Hl HNW HX2) as Hg.
      exact (conj (GoodXbaseT_QInfoXT _ _ _ Hg) (cycle_CCtx curp ctxs qs R m0 mc0 h0 _ t' HD Hme0 Hmv0 Hcfg0 HC HCKN Hne0 HCtxA)).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.



  Theorem axs_cons_okC s : AXst 1%nat s -> ArmedC s -> CtxAllS s ->
    runsTo XSI s (PreM (fun s' => (AXst 2%nat s' /\ PhaseIso imgP s s') /\ ArmedC s' /\ CtxAllS s')).
  Proof.
    intros H1 HAC HCS. destruct (AXst_QInfoXT 1%nat s H1) as (cp & rp & HQ).
    destruct H1 as ((Hqq & _) & _). destruct Hqq as (Hq & Hhn & _).
    destruct (nxt_shape1 cp rp) as (cp' & Esh).
    assert (Hfin : forall t, QQLF cs_img t -> PhaseIso imgP s t -> QInfoXT 0%nat (nxt (1%nat, false, cp, false, rp, false, 0%nat, 0%nat)) t ->
                       ArmedC t -> CtxAllS t ->
                       (AXst 2%nat t /\ PhaseIso imgP s t) /\ ArmedC t /\ CtxAllS t).
    { intros t Ht HP HQt Ha Hc. rewrite Esh in HQt. exact (conj (conj (mkAXst2 cp' rp t Ht (hinone_phase s t Hhn HP) HQt) HP) (conj Ha Hc)). }
    destruct Hq as [(Hg & HU & HO) | ([Hg | Hg] & HU & HO)].
    - eapply pre_weaken; [ | exact (good2L_pre_offXIFC cs_img 0%nat _ s Hg HQ HU HO HAC ltac:(cbn; discriminate) eq_refl)].
      intros t ((H1 & HP) & HQ' & Ha & Hc). exact (Hfin t (or_introl H1) HP HQ' Ha Hc).
    - eapply pre_weaken; [ | exact (goodIBnL_preXIF0C cs_img 0%nat _ s Hg HQ HU HO HAC HCS eq_refl)].
      intros t ((H1 & HP) & HQ' & Ha & Hc). exact (Hfin t (or_intror H1) HP HQ' Ha Hc).
    - exfalso. exact (goodIBrLF_curp0 cs_img 0%nat _ s Hg HQ HU HO Hhn ltac:(cbn; discriminate)).
  Qed.

  (** Étape 3 (variante C de [KOutQD6.SysInvQOD]) : l'invariant porte [ArmedC] et [CtxAllS] sur la branche [AXs].
      L'état [AXs] n'est atteint dans le pas que par [axs_cons_okC] (qui fournit ces deux faits) ; l'état initial
      armé devra venir d'un [irq_AX0C] (non fait ici : [prolA_QOD_okC]). *)
  Definition QOfinDC (s : MPrivMachine) : Prop := QOfin s \/ (AXs s /\ ArmedC s /\ CtxAllS s).
  Definition SysInvQODC (s : MPrivMachine) : Prop := runsTo XSI s QOfinDC.

  Lemma AXs_UOH s : AXs s -> Unch img_mem xs_img2 s /\ IrqOffI s /\ HiNone s.
  Proof.
    intros H. destruct H as (Hqq & _). destruct Hqq as (Hq & Hhn & _).
    destruct Hq as [(Hg & HU & HO) | ([Hg | Hg] & HU & HO)]; exact (conj HU (conj HO Hhn)).
  Qed.

  Theorem sysinvQOD_step_ok s : SysInvQODC s -> XSI s SysInvQODC.
  Proof.
    intros H. destruct H as [HP | mid Hs Hmid].
    - destruct HP as [HQ | (HA & HAC & HCS)].
      + assert (HQ' : SysInvQO s) by (apply runsToNonDet.runsToDone; exact HQ).
        refine (XSI_weaken s _ _ (sysinvQO_step s HQ') _). intros t Ht.
        eapply runsToNonDet.runsTo_weaken; [exact Ht|]. intros t' H'. left. exact H'.
      + assert (Hm : mpmode s = User).
        { destruct HA as (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & cp & rp & Hs0 & _). rewrite Hs0. reflexivity. }
        destruct (AXs_UOH s HA) as (HU & HO & Hhn).
        destruct (axs_split s HA) as [H1 | H2].
        * refine (XSI_weaken s _ _ (pre_step_XSI s _ Hm (axs_cons_okC s H1 HAC HCS)) _). intros t Ht.
          eapply runsToNonDet.runsTo_weaken; [exact Ht|]. intros t' ((H' & _) & HA' & HC').
          right. exact (conj (proj1 H') (conj HA' HC')).
        * refine (XSI_weaken s _ _ (pre_step_XSI s _ Hm (axs_relay_okC_full s H2 HU HO HAC HCS Hhn)) _). intros t Ht.
          eapply runsToNonDet.runsTo_trans; [exact Ht|]. intros t' (((Hq & HU' & HO') & Hd) & HP).
          destruct Hd as [(Harm & Hhn' & HQA) | (HAc & HQ0)].
          -- eapply runsToNonDet.runsTo_weaken; [exact (axs_prol t' HU' HO' Harm Hhn' HQA)|]. intros t'' H'. left. exact H'.
          -- apply runsToNonDet.runsToDone. left. exists 0%nat.
             exact (conj (qqiF_of _ t' Hq (hinone_phase s t' Hhn HP)) HQ0).
    - exact (XSI_weaken s mid _ Hs Hmid).
  Qed.

  Theorem sysinvQOD_log_ok s : SysInvQODC s -> exists j, logOf s = outlog j.
  Proof.
    intros H. destruct (runsTo_existsI s _ (runsTo_LEI s _ H)) as (t & [(k & (_ & HQ)) | (HA & _)] & Hle).
    - destruct HQ as (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & _ & Hlog & _).
      assert (Hle' : LogExt (logOf s) (outlog k)) by (rewrite <- Hlog; exact Hle).
      exact (outlog_suffix k _ Hle').
    - destruct HA as (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & cp & rp & -> & _ & Hlog & _).
      assert (Hle' : LogExt (logOf s) (outlog 0)) by (rewrite <- Hlog; exact Hle).
      exact (outlog_suffix 0%nat _ Hle').
  Qed.
End StepQD11.
