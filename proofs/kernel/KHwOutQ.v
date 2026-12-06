(** * c2 point (4) étape (c) : [SysInvQO], [HInvQO] et [hw_system_Q_out], le théorème de sortie sur l'image avec interruptions armées.
    Aucun fichier existant modifié.  Hypothèse : [H_prol_irqoff] (prologue interrompu, §4). *)
Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import Kernel KCompile KChain4 KChain6 KChain8 KChain9 KImageStat KImageEx KImageHex KImageHex2 KReset KFinalC KSafeImg
  KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive KUCon KUConImg KSafeO KStepIA.
Require Import processor.KernelEntry processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr
  processor.KernelUSys processor.KernelUSysR processor.KernelUT processor.KernelProt processor.KernelTrip processor.KernelUProd processor.KernelUCons processor.KernelProgs.
Require Import processor.KernelUserNI processor.KernelPmpSnip processor.KernelPmpProc.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Map.Interface.
Require Import KStepI KGood2I KSafeGOI KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB KNodeInv KUserAl KNodeInvA KXProg
  KCfgInj KFrameL4c KSiteExt KExitCsr KResumeB.

Require Import KStepIBn KSafeGI KIrqMem KIrqPhase KIrqPend KNodeInvL KMemU KXsProg KHwInvI KSafeImg KImageStat processor.KernelBoot KSafeO KStepI.
Require Import processor.KernelMT processor.KernelBootRT KStepIB KStepIC KSiteExtImg KHwInv KStepIBn KStepID KChain10 KIso KEnd KChain7 KReset KFinalC KImageBoot KStepIE KChain2 KImageLayout KLayout KExist KImageMem KImageWords KFinal KRTEmbedQ KHwMem KHwInv processor.KamiRiscv processor.KamiPrivEnd processor.Consistency Kami.Syntax Kami.Semantics KChain5 KConf KLink KChain KStore KDom KTrapG processor.KernelSaves processor.KernelXLe.
Require Import processor.KernelXLe.

Require Import KChain8 KLayout KExist KImageMem KImageLayout KImageBoot KRTEmbed KRTEmbedQ KSafeImg KChain7 KLink KEnd KChain.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KStepIF KIsoMem KMemHi KHiNone KFrameL4 KSafeO KSafeGI KSafeGOI KNodeInvL KStepIAA KUserPC KIrqPhase KStepID.

Require Import KStepIGH KNodeInv KNodeInvA KUserAl KLogU KMemU KXsProg KHwInvI KStepIA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB.
Require Import processor.KernelUserNI processor.KernelUSysR.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import KChain8 KLayout KExist KImageMem.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KUConNodeP KOutP KOutQ KStepIF KGoodIB KHwInvI.
Require Import KLoopI KSafeGI KCfgInj KExitCsr KIrqCycle KGood2I KNodeInv KUserAl KNodeInvA KSafeGOI KStepIA KTrapG KChain6.
Require Import KSiteExt KCfgInj KUserPC.
Require Import KImageHex KImageHex2 KReset KFinalC KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KStepIB KStepIC KSiteExtImg KIrqMem KIrqPend KMemU KNodeInvL KResumeB KFrameL4c KStepID KStepIBn KStepIF KStepIG KIsoMem KMemHi KHiNone KFrameL4 KSafeO KSafeGI KSafeGOI KGoodIB KNodeInv KNodeInvA KUserAl KXProg KStepIGH KLogU KXsProg KTrapG KStepI KStepIA KGood2I KLoopI KHwInvI KHwMem KHwMie KIrqPhase KIrqDrive.
Require Import KOutQW.
Require Import KOutQS KOutQT KOutQI KOutQI2 KOutQI3 KOutQK.
Require Import KChain10 KOutQL.
Require Import KUConProl.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KOutP KOutQ KHwInvI.
Require Import KUConNodeP.
Require Import KStepI KGood2I KSafeGOI KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB KNodeInv KUserAl KNodeInvA KXProg
  KCfgInj KFrameL4c KSiteExt KExitCsr KResumeB KStepIBn KSafeGI KIrqMem KIrqPhase KIrqPend KNodeInvL KMemU KXsProg KHwInvI KSafeImg KImageStat KSafeO KStepIB KStepIC KSiteExtImg KHwInv KStepID
  KStepIF KIsoMem KMemHi KHiNone KFrameL4 KStepIGH KLogU KStepIA KStepIG KUserPC.
Require Import KStepIAA.
Require Import KChain8 KLayout KExist KImageMem KImageLayout KImageBoot KImageEx KRTEmbed KRTEmbedQ KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KUConNodeP KOutP KOutQ KGoodIB KLoopI KExitCsr KIrqCycle KNodeInv KTrapG KSiteExt KImageHex KReset KFinalC KIrqPend KResumeB KFrameL4c KIsoMem.
Require Import KOutQW KOutQS KOutQT KOutQI KOutQI2 KOutQI3 KOutQK KChain10 KOutQL KOutQM KOutQJ KOutQN.
Require Import KOutP KOutQI KOutQL KOutQM KOutQN KOutQO KOutQP KOutQ KUConProlQI KStepIGF KStepID KStepIE KStepIF KOut KStepIC KStepIBn.
Open Scope Z_scope.
Local Open Scope list_scope.
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

(** ** La sortie attendue, explicitement *)
Definition outev (i : Z) : LogItem :=
  mmioStoreEvent (n := 4) (pcZ 0x1001200c) (regToInt32 (Utility.sll (msgw i) 16)).

Lemma msgw_not_m1 i : 0 <= i <= 19 -> Utility.reg_eqb (msgw i) (ZToReg (-1)) = false.
Proof.
  intros Hi.
  assert (E: i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/
             i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18 \/ i = 19) by lia.
  repeat (destruct E as [-> | E]; [vm_compute; reflexivity|]). subst i. vm_compute. reflexivity.
Qed.

Lemma outlog_S k : outlog (S k) = outev (Z.of_nat (k mod 20)) :: outlog k.
Proof.
  cbn [outlog]. unfold cons_out. rewrite msgw_not_m1; [reflexivity|].
  pose proof (Nat.mod_upper_bound k 20 ltac:(lia)). lia.
Qed.

Lemma outlog_suffix k l : LogExt l (outlog k) -> exists j, l = outlog j.
Proof.
  revert l. induction k as [|k IH]; intros l (ev & Hev).
  - destruct ev; [exists 0%nat; exact (eq_sym Hev)|discriminate Hev].
  - rewrite outlog_S in Hev. destruct ev as [|x ev].
    + exists (S k). rewrite outlog_S. exact (eq_sym Hev).
    + injection Hev as _ Hev. exact (IH l (ex_intro _ ev Hev)).
Qed.


(** * 1. Cycle d'une phase sans interruption, sans [ArmedS] (états après le premier trap) *)
Section StepQOff.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem good2L_pre_offQIF (cs : CS) k : forall s, Good2L imgP cs s -> QInfoI k s -> Unch img_mem xs_img2 s -> IrqOffI s ->
    runsTo XSI s (PreM (fun s' => ((Good2L imgP cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  (QInfoI k s' \/ QInfoI (S k) s'))).
  Proof.
    intros s Hg HQI HU HO.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & Habs).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    destruct (Nat.eq_dec (W2N curp) 0%nat) as [Hc | Hne0].
    - (* producteur courant *)
      destruct HA as (cp & hv & qn & py & pp & HR & HQ).
      rewrite Hc in HR.
      pose proof HQ as HQ0.
      destruct HQ0 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
      destruct (Q5 Hc) as (n & j & Hpc & HOK & HRW & Hsite & Hpx).
      assert (Hpc2 : RiscvMachine.getPc m0 = pcZ n) by exact Hpc. clear Hpc. rename Hpc2 into Hpc.
      destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
      assert (Hc0 : h_pmpcfg0 h0 = cfgP0).
      { pose proof Hpcc as Hpcc'. unfold PmpPc, CfgOfPc in Hpcc'. rewrite Hpc, unsigned_pcZ in Hpcc' by lia.
        destruct Hpcc' as (_ & B & _). exact (B ltac:(lia)). }
      assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
      { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
      assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                        (RiscvMachine.getLog m0) h0 s0).
      { refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
        refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
        rewrite Hnpc, Hpc. reflexivity. }
      assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                    (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
                                       PW n j (psite n) (RiscvMachine.getRegs mu)))).
      { unfold UT. eapply runsToNonDet.runsTo_weaken;
          [exact (user_ut_cpp_xw (RiscvMachine.getRegs m0) n j (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                    (RiscvMachine.getLog m0) h0 HE0 Hc0 HOK HRW s0 HUst)|].
        intros t (Ha1 & Ha2 & Ha3 & Ha4). refine (conj _ (conj Ha2 (pack_trap h0 n j _ t Ha1 Ha3 Ha4))).
        unfold phase_log.
        match goal with |- context [if ?c then _ else _] => replace c with false by first [exact Hnot | exact (eq_sym Hnot)] end. exact Ha1. }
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
        refine (conj (conj (conj (Good2L_of_CycPostI _ cs 0%nat curp ctxs qs _ _ ltac:(rewrite img_npn; lia) ltac:(rewrite img_npn; lia) Hc Habs HC)
                    (conj HUt' Hoff)) (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)))
                    _).
        left. exact (GoodOQIbase_QInfoI _ _ (prod_next k curp ctxs qs R m0 mc0 h0 t t' n j cp hv qn py pp HD Hc HR HQ Hlog Hpc HOK Hsite Hpx (proj2 (proj2 HPt)) Hl HNW)).
      + intros u' b _ Hpc' _ _ _ Ht. exfalso.
        destruct Hpc' as (_ & Hcs & _).
        refine (IrqOffI_not_taken b u' _ Ht).
        destruct HO as (HO1 & HO2).
        exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
    - (* consommateur courant *)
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
        pose proof (cons_next k curp ctxs qs R m0 mc0 h0 t t' HD Hne0 HA Hlog (proj2 (proj2 HPt)) Hl HNW) as Hg.
        assert (HPI : PhaseIso imgP s0 t')
          by exact (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)).
        destruct Hg as [Hg | Hg].
        * refine (conj (conj (conj (good2L_of_next_ne cs curp ctxs qs t t' _ Hne0 Hctx Habs HNW Hg) (conj HUt' Hoff)) HPI) _).
          left. exact (GoodOQIbase_QInfoI _ _ Hg).
        * refine (conj (conj (conj (good2L_of_next_ne cs curp ctxs qs t t' _ Hne0 Hctx Habs HNW Hg) (conj HUt' Hoff)) HPI) _).
          right. exact (GoodOQIbase_QInfoI _ _ Hg).
      + intros u' b _ Hpc' _ _ _ Ht. exfalso.
        destruct Hpc' as (_ & Hcs & _).
        refine (IrqOffI_not_taken b u' _ Ht).
        destruct HO as (HO1 & HO2).
        exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.
End StepQOff.

(** * 2. La phase des états [QQLF] porte [QInfoI] *)
Section PhaseQ.
  Lemma phaseQ_step k cs s : QQLF cs s -> QInfoI k s ->
    runsTo XSI s (PreM (fun s' => (QQLF cs s' /\ PhaseIso imgP s s') /\ (QInfoI k s' \/ QInfoI (S k) s'))).
  Proof.
    intros [(Hg & HU & HO) | ([Hg | Hg] & HU & HO)] HQ.
    - eapply pre_weaken; [ | exact (good2L_pre_offQIF Hled_img cs k s Hg HQ HU HO)].
      intros t ((H1 & HP) & HQ'). exact (conj (conj (or_introl H1) HP) HQ').
    - eapply pre_weaken; [ | exact (goodIBnL_preQIF Hled_img cs k s Hg HQ HU HO)].
      intros t ((H1 & HP) & HQ'). exact (conj (conj (or_intror H1) HP) HQ').
    - eapply pre_weaken; [ | exact (goodIBL_res_preQIF cs k s Hg HQ HU HO)].
      intros t ((H1 & HP) & HQ'). exact (conj (conj (or_introl H1) HP) HQ').
  Qed.
End PhaseQ.

(** * 3. L'invariant de sortie avec interruptions *)
Definition QOfin (s : MPrivMachine) : Prop := exists k, GoodOQI k s.
Definition SysInvQO (s : MPrivMachine) : Prop := runsTo XSI s QOfin.

Theorem sysinvQO_step s : SysInvQO s -> XSI s SysInvQO.
Proof.
  intros H. destruct H as [HP | mid Hs Hmid].
  - destruct HP as (k & (Hq & Hh & _) & HQ).
    pose proof (QQL_user _ s (QQLF_QQL _ s Hq)) as Hm.
    pose proof (phaseQ_step k cs_img s Hq HQ) as HI.
    destruct HI as [HP | mid Hs Hmid].
    + exfalso. destruct HP as [Hm' _]. rewrite Hm in Hm'. discriminate Hm'.
    + refine (XSI_weaken s mid _ Hs _). intros t Ht.
      apply pre_done. eapply pre_weaken; [ | exact (Hmid t Ht)].
      intros s' ((H1 & H2) & H3).
      pose proof (hinone_phase s s' Hh H2) as Hh'.
      destruct H3 as [H3 | H3]; [exists k | exists (S k)]; exact (conj (qqiF_of _ s' H1 Hh') H3).
  - exact (XSI_weaken s mid _ Hs Hmid).
Qed.

(** Le journal de tout état [SysInvQO] est [outlog j]. *)
Lemma XSI_LE s mid : XSI s mid -> XSI s (fun t => mid t /\ LEs s t).
Proof.
  intros H b. destruct (H b) as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv Hp]. refine (conj Hv (conj Hp _)).
    unfold LEs, LogExt, irq_entry. exists nil. destruct (getMachine (mpbase s)) as [r p n m x l t]. reflexivity.
  - exact (sat_step_LE _ s _ Hs).
Qed.

Lemma runsTo_LEI s P : runsTo XSI s P -> runsTo XSI s (fun t => P t /\ LEs s t).
Proof.
  induction 1 as [s P HP | s P mid Hstep Hmid IH].
  - apply runsToDone. exact (conj HP (LogExt_refl _)).
  - apply (runsToStep _ _ _ (fun s' => mid s' /\ LEs s s')).
    + exact (XSI_LE s mid Hstep).
    + intros s' (Hm & Hr). eapply runsTo_weaken; [exact (IH s' Hm)|].
      intros t (Ht & Hr'). exact (conj Ht (LogExt_trans _ _ _ Hr Hr')).
Qed.

Lemma runsTo_existsI s P : runsTo XSI s P -> exists t, P t.
Proof.
  induction 1 as [s P HP | s P mid Hstep Hmid IH]; [exists s; exact HP|].
  destruct (sat_step_nv _ s _ (proj2 (Hstep true))) as (s' & Hs'). exact (IH s' Hs').
Qed.

Theorem sysinvQO_log s : SysInvQO s -> exists j, logOf s = outlog j.
Proof.
  intros H. destruct (runsTo_existsI s _ (runsTo_LEI s _ H)) as (t & (k & (_ & HQ)) & Hle).
  destruct HQ as (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & _ & Hlog & _).
  assert (Hle' : LogExt (logOf s) (outlog k)) by (rewrite <- Hlog; exact Hle).
  exact (outlog_suffix k _ Hle').
Qed.

(** * 4. Le prologue : l'hypothèse [H_prol_irqoff]

    Le premier envoi du producteur (trap de 0x2074) est précédé du prologue 0x2000..0x2074 exécuté avec MTIE = 1 (boot.s :
    [csrw mie, 0x80], puis [mret] en mode U : l'interruption y est prise quel que soit MIE) : une interruption peut donc y être
    prise.  Elle mène à un consommateur courant avec le producteur sauvé avant son premier envoi ; le multiplet initial
    (0, 0x3000, f, 0, f, 0x1C00) n'est pas dans [RL] (KUConProlQI.init_not_in_RL), donc [QInfoI] ne s'y applique pas.
    [H_prol_irqoff] est l'obligation exacte non démontrée : pour tout état [u] du chemin du prologue (conforme à l'état d'entrée,
    qui s'arrête sur le trap du premier envoi), l'état d'entrée de l'interruption vérifie [SysInvQO]. *)
Definition ProlIrqU (s u : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0, s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\
    Dyn imgP curp ctxs qs R m0 mc0 h0 /\ PC (Kset_of imgP curp ctxs qs) s u /\
    UT u (fun t => mpmode t = Machine /\ exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\
                                                       RiscvMachine.getPc mu = pcZ 0x2074) /\
    Unch img_mem xs_img2 u /\ NN u /\ AlPc u.

Definition H_prol_irqoff : Prop :=
  forall s u b, QInfoAX cs_img s -> ProlIrqU s u -> irq_taken b u ->
    r_mtvm (mpcsrs u) = 0 /\ SysInvQO (irq_entry u).


Section BootCtx.
  Theorem boot_ctx (P : Params) (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
    pr_lo P = 0x4000 -> pr_entry P = ZToReg 0x100 -> ZToReg 0x840 = ctx_of (pr_cbase P) (W2N curp) ->
    @hw_okM 32 h -> DynBoot P curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) -> CtxAll (pr_npn P) ctxs ->
    Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) = 0x60 -> CfgInj (pr_npn P) ctxs ->
    RiscvMachine.getLog mb = outlog 0 ->
    forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
                 (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
    exists m0 mc0 h0, s0 = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\
      Dyn P curp ctxs qs R m0 mc0 h0 /\ PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
      CtxAll (pr_npn P) ctxs /\ AbsRun P (cs_of curp ctxs qs) (cs_of curp ctxs qs) /\
      RiscvMachine.getPc m0 = pcZ 0x2000 /\ RiscvMachine.getLog m0 = outlog 0.
  Proof.
    intros Hlo Hentry Hctx Hok DB Hhi Hctxall Hc0 Hcfg Hl0 s0 Hs0.
    destruct Hs0 as (Hok1 & m & mc & Hs & Hpc & Hnp' & Hr & Hm & Hx & Hlg).
    destruct m as [r0 p0 n0 m0 x0 l0 t0].
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs] in Hpc, Hnp', Hr, Hm, Hx.
    subst r0 m0 x0.
    destruct (boot_first h) as (Hscr & Htt & _ & Hmode & _ & _).
    assert (Hmode' : decodePrivMode (h_mpp (hboot h)) = User) by exact Hmode.
    rewrite Hmode' in Hs.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbn [pr_lo pr_entry pr_cbase] in Hlo, Hentry, Hctx.
    cbv [DynBoot] in DB.
    destruct DB as (Hl1 & Hl2 & Hcur & Hinv & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0).
    exists (RiscvMachine.mkRiscvMachine (boot_regs (RiscvMachine.getRegs mb) h) p0 n0
                                 (RiscvMachine.getMem mb) (RiscvMachine.getXAddrs mb) l0 t0), mc, (hfirst h).
    split; [exact Hs|].
    refine (conj _ (conj _ (conj Hhi (conj _ (conj Hctxall (conj (AbsRun_refl _ _) (conj _ _))))))).
    - cbv [Dyn].
      refine (conj Hl1 (conj Hl2 (conj Hcur (conj Hinv (conj (conj Hok1 (eq_refl : h_mprv (hfirst h) = 0)) (conj _ (conj _ (conj Hksp (conj HF0 (conj Hsub0
                (conj _ (conj Hvalid0 (conj _ _))))))))))))).
      + rewrite Hentry. exact (eq_sym Htt).
      + rewrite Hscr. exact Hctx.
      + exact (ri_boot_regs _ _ Hregs0).
      + rewrite Hlo. exact (boot_first_pmp (width := 32) h).
      + refine (conj (CtxAll_CtxCfg _ _ Hctxall) (conj (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))) (conj _ _))).
        * rewrite Hc0. reflexivity.
        * rewrite Hlo. lia.
    - left. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
    - change (n0 = Zmod.add p0 (bits.of_Z 32 4)). rewrite Hpc, Hnp'. reflexivity.
    - cbn [RiscvMachine.getPc]. rewrite Hpc. reflexivity.
    - cbn [RiscvMachine.getLog]. cbn [RiscvMachine.getLog] in Hlg. rewrite Hlg. exact Hl0.
  Qed.
End BootCtx.

Section StepQAO.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).

    Theorem prolA_QO (HP : H_prol_irqoff) : forall s, QInfoAX cs_img s -> Unch img_mem xs_img2 s -> ArmedS s -> HiNone s ->
    SysInvQO s.
  Proof.
    intros s HQ HU Harm Hhn. unfold SysInvQO. pose proof HQ as HQo.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct HQ as (curp & ctxs & qs & R & m0 & mc0 & h0 & n & cp & hv & pp & Hs & HD & Hpmp & Hhi & Hnpc & Hctx & Habs & Hlog & Hc
                    & Hn & Hpc & Hrg & HR & Hhv & HQ).
    subst hv.
    pose proof (Harm curp ctxs qs R m0 mc0 h0 Hs HD) as (HArm & _).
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
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUTr _ _ _).
    - intros t ((HTA & _) & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      destruct HPt as ((_ & Hmu) & HRel).
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp (CtxAll_CtxAllI _ 0%nat _ Hctx) HPC HTS HTA) as HRT.
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      assert (Hl0 : logOf t' = outlog 0) by (rewrite Hl; unfold phase_log; match goal with |- context [if ?c then _ else _] => replace c with false by first [exact Hnot | exact (eq_sym Hnot)] end; exact Hlog).
      pose proof (phiso_of imgP s0 t t' (fun x Hown => proj2 HRel x Hown) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)) as HPI.
      pose proof (Good2L_of_CycPostI _ cs_img 0%nat curp ctxs qs _ _ ltac:(rewrite img_npn; lia) ltac:(rewrite img_npn; lia) Hc Habs HC) as HG.
      exists 0%nat. refine (conj (qqiF_of _ t' (or_introl (conj HG (conj HUt' Hoff))) (hinone_phase s0 t' Hhn HPI)) _).
      exact (GoodOQIbase_QInfoI _ _ (case_QPSAX 0%nat curp ctxs qs R m0 mc0 h0 t t' 0x2030 0 cp false pp HD Hc HR HQ Hps
               ltac:(rewrite Hpx; vm_compute; reflexivity) Hmu Hl0 HNW)).
    - intros u' b HUu Hpc' Hun Hnn' Hal' Ht.
      assert (HUm : UT u' (fun t => mpmode t = Machine /\ (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ 0x2074))).
      { unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|].
        intros t (Hp & _).
        destruct Hp as (Hta & mu & mcu & HTS & Hpcu & _).
        refine (conj (TrapAny_mode _ _ _ Hta) _). exists mu, mcu. refine (conj HTS _). rewrite <- Hps. exact Hpcu. }
      destruct (HP _ u' b HQo (ex_intro _ curp (ex_intro _ ctxs (ex_intro _ qs (ex_intro _ R (ex_intro _ m0 (ex_intro _ mc0 (ex_intro _ h0
                 (conj eq_refl (conj HD (conj Hpc' (conj HUm (conj Hun (conj Hnn' Hal'))))))))))))) Ht) as (Hv & HS).
      exact (conj Hv HS).
  Qed.
End StepQAO.

Theorem boot_sysinvQO (HP : H_prol_irqoff) (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (boot_regs regs h) img_mem xs_img2 nil (hboot h) s0 -> SysInvQO s0.
Proof.
  intros Hok Hregs s0 Hs0. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  assert (HU : Unch img_mem xs_img2 s0).
  { destruct Hs0 as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. rewrite Hm, Hx. split; [intros x Hx'; exact Hx' | intros x _; reflexivity]. }
  assert (HG : Good2LAr (cs_of (Wd 0) ctxs_img qs_img) imgP s0).
  { refine (boot_good2LAr imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl _ Hok DB Hhi _ _ ctxs_img_cfginj s0 Hs0).
    - vm_compute. reflexivity.
    - exact ctxs_img_all.
    - exact ctxs_img_cfg0. }
  assert (E1 : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  assert (E4 : RiscvMachine.getLog (mach_img2 regs) = outlog 0) by (vm_compute; reflexivity).
  destruct (boot_ctx imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl E1 Hok DB Hhi ctxs_img_all ctxs_img_cfg0
              ctxs_img_cfginj E4 s0 Hs0)
    as (m0 & mc0 & h0 & Hs & HD & Hp & Hu & Hn & Hc & Ha & Hpc & Hl).
  assert (HQ : QInfoAX cs_img s0).
  { rewrite Hs. exact (QInfoAX_entry cs_img (Wd 0) ctxs_img qs_img R_img m0 mc0 h0 HD Hp Hu Hn Hc Ha Hl eq_refl eq_refl eq_refl Hpc). }
  exact (prolA_QO HP s0 HQ HU (Good2LAr_ArmedS _ _ HG) (hinone_StRet _ _ _ _ _ Hs0)).
Qed.

(** Du reset : [MieR] est la seule hypothèse sur les CSR hors [hw_okM] (le reset de Kami la vérifie). *)
Theorem sysinvQO_reset (HP : H_prol_irqoff) (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> MieR (of_hw h) Machine -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> SysInvQO s.
Proof.
  intros Hok Hmie Hregs s Hs.
  assert (HRT : RTs (St (Wd 0) regs img_mem xs_img2 nil h) SysInvQO).
  { apply (boot_RT (Hw := eq_refl) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub
             ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    intros s0 Hs0. apply RT_done. exact (boot_sysinvQO HP h regs Hok Hregs s0 Hs0). }
  assert (HU : Unch img_mem xs_img2 s).
  { destruct Hs as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. rewrite Hm, Hx. split; [intros x Hx'; exact Hx' | intros x _; reflexivity]. }
  assert (HM : MieInv s).
  { destruct Hs as (_ & m & mc & -> & _). exact Hmie. }
  refine (RT_XSI s SysInvQO QOfin (HRT s Hs) HU HM _).
  intros t Ht _ _. exact Ht.
Qed.


Definition HInvQO (s : MPrivMachine) : Prop := exists s0, XLeM s0 s /\ SysInvQO s0.

Theorem hinvQO_step (s : MPrivMachine) : HInvQO s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvQO.
Proof.
  intros (s0 & Hl & HS) b.
  pose proof (sysinvQO_step s0 HS b) as H0.
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.



Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 12 15 img_vec).

Theorem hinvQO_reset (HP : H_prol_irqoff) : HInvQO kreset.
Proof.
  exists s_shadow. split.
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - refine (sysinvQO_reset HP h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) mie_reset regs_init_kami s_shadow _).
    split; [ exact (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) | ].
    eexists _, _. split; [ reflexivity | ].
    cbn [getMachine withXAddrs m_reset RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs RiscvMachine.getLog].
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj riscvMemInit_img (conj eq_refl eq_refl))))).
Qed.


Lemma hinvQO_log s : HInvQO s -> exists j, RiscvMachine.getLog (getMachine (mpbase s)) = outlog j.
Proof.
  intros (s0 & (Hx & _) & HS). destruct (sysinvQO_log s0 HS) as (j & Hj). exists j.
  unfold logOf in Hj. destruct Hx as [Hb _].
  first [ (rewrite Hb in Hj; destruct (getMachine (mpbase s)); exact Hj)
        | (assert (Hj' : @getLog 32 localsL32 mem32 Words32Naive (@mpbase 32 Words32Naive mem32 localsL32 s0) = outlog j) by (exact Hj);
           rewrite Hb in Hj'; destruct (getMachine (mpbase s)); exact Hj') ].
Qed.

(** ** Le théorème : la sortie du processeur pipeliné depuis la mise sous tension, interruptions comprises.
    Même énoncé que [KHwOut.hw_output], sans [IrqOff] ; seule hypothèse ajoutée : [H_prol_irqoff] (prologue). *)
Theorem hw_system_Q_out (HP : H_prol_irqoff) :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 12 15 Hi1Q Hi2Q img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine) (j : nat),
      KamiLabelSeqR t t' /\ HInvQO s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))) /\
      RiscvMachine.getLog (getMachine (mpbase s)) = outlog j.
Proof.
  intros t mFinal Hb.
  destruct (p4mm_priv_sound 12 15 Hi1Q Hi2Q Hm1Q Hm2Q Hm3Q img_vec KCompile.localsL32_ok KCompile.mem32_ok
              HInvQO (hinvQO_reset HP) (fun s Hs b => hinvQO_step s Hs b) t mFinal Hb) as (t' & s & Ht & Hs & Hr).
  destruct (hinvQO_log s Hs) as (j & Hj).
  exists t', s, j. exact (conj Ht (conj Hs (conj Hr Hj))).
Qed.

Print Assumptions hw_system_Q_out.
Print Assumptions sysinvQO_step.
Print Assumptions good2L_pre_offQIF.
Print Assumptions boot_ctx.
Print Assumptions prolA_QO.
