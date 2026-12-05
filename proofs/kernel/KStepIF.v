(** * Interruptions, phase 2, (a) : le lien abstrait [Good2L] dans l'invariant avec interruptions.

    [QQL] est [QQ] de [KStepID] avec, dans chaque état de début de phase, le lien abstrait [AbsRun imgP cs (cs_of curp ctxs qs)]
    vers l'état abstrait [cs] (fixe) : [GoodOffCL] (première branche) porte [Good2L imgP cs], [GoodIOL] (branche d'interruption)
    porte le même lien en dernier conjoint de [GoodIBnL]/[GoodIBrL].  Les quatre théorèmes de phase de [KStepID]
    ([good2_pre_off], [goodIB_res_pre], [goodIBn_pre], [good2_pre_armed]) sont recopiés avec ce conjoint (le lien est composé par
    [AbsRun_trans] avec celui que fournissent [KSafeGO] ([Good2L]), [CycPostI] et [IrqPostG]). *)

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

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).


Section DefsL.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).

  Definition GoodIBnL (P : Params) (cs : CS) (s : MPrivMachine) : Prop :=
    exists p0 curp ctxs qs R m0 mc0 h0 u cs0 hu,
      IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu /\ W2N curp <> p0 /\
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) /\
      PmpPc (RiscvMachine.getPc m0) h0 /\ AbsRun P cs (cs_of curp ctxs qs).

  Definition GoodIBrL (P : Params) (cs : CS) (s : MPrivMachine) : Prop :=
    exists p0 curp ctxs qs R m0 mc0 h0 u cs0 hu,
      IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu /\ W2N curp = p0 /\ ResumeRelB u s /\ AbsRun P cs (cs_of curp ctxs qs).

  Definition GoodIOL (cs : CS) (s : MPrivMachine) : Prop :=
    (GoodIBnL imgP cs s \/ GoodIBrL imgP cs s) /\ Unch img_mem xs_img2 s /\ IrqOffI s.
Definition GoodOffCL (cs : CS) (s : MPrivMachine) : Prop := Good2L imgP cs s /\ Unch img_mem xs_img2 s /\ IrqOffI s.

Definition QQL (cs : CS) (s : MPrivMachine) : Prop := GoodOffCL cs s \/ GoodIOL cs s.

  Definition Good2LAr (cs : CS) (P : Params) (s : MPrivMachine) : Prop :=
    exists curp ctxs qs R m0 mc0 h0,
      s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn P curp ctxs qs R m0 mc0 h0 /\
      PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) /\
      CtxAll (pr_npn P) ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
      ArmedHW h0 /\ CfgInj (pr_npn P) ctxs /\ AbsRun P cs (cs_of curp ctxs qs).


End DefsL.

Section LemsL.
Context {UC : UCon}.

Lemma AbsRun_refl (P : Params) cs : AbsRun P cs cs.
Proof. exists []. apply CRnil. Qed.

Lemma Good2L_comp P c0 c1 s : Good2L P c1 s -> AbsRun P c0 c1 -> Good2L P c0 s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & H1 & H2 & H3 & H4 & H5 & H6 & Hab) Hr.
  exists curp, ctxs, qs, R, m0, mc0, h0.
  exact (conj Hs (conj HD (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (AbsRun_trans _ _ _ _ Hr Hab))))))))).
Qed.

Lemma Good2L_of_CycPostI (P : Params) cs p0 curp ctxs qs tm sf :
  (1 < pr_npn P)%nat -> (p0 < pr_npn P)%nat -> W2N curp = p0 -> AbsRun P cs (cs_of curp ctxs qs) -> CycPostI P p0 curp ctxs qs tm sf -> Good2L P cs sf.
Proof.
  intros Hn Hp0 Hc Hab (curp' & ctxs' & qs' & R' & m & mc & h2 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & _ & HCall & HPc & _ & HAb & Hcur' & _).
  assert (Hne : W2N curp' <> p0).
  { rewrite Hcur', Hc. intros E.
    destruct (Nat.lt_ge_cases (p0 + 1) (pr_npn P)) as [Hl | Hge].
    - rewrite Nat.mod_small in E by exact Hl. lia.
    - assert (Hq : (p0 + 1)%nat = pr_npn P) by lia. rewrite Hq in E. rewrite Nat.mod_same in E by lia. lia. }
  exists curp', ctxs', qs', R', m, mc, h2.
  exact (conj Hs (conj HD (conj Hpmp (conj Hhi (conj Hnpc (conj (Hust Hne) (conj (HCall Hc) (conj (HPc Hne) (AbsRun_trans _ _ _ _ Hab HAb))))))))).
Qed.

End LemsL.

Section StepIF.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).


  Lemma goodIBnL_after_cycle cs p0 curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0 (t sf u : MPrivMachine) cs0 hu :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) ->
    (p0 < pr_npn imgP)%nat -> CfgInj (pr_npn imgP) ctxs -> PendingB p0 ctxs m0 u cs0 hu -> W2N curp <> p0 ->
    CsrKeep (of_hw hu) (of_hw h0) -> r_meie (of_hw h0) = 0 ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI imgP p0 curp ctxs qs (Mm t) sf ->
    CsrKeepN (of_hw h0) (mpcsrs sf) -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp sf ->
    AbsRun imgP cs (cs_of curp ctxs qs) -> GoodIBnL imgP cs sf \/ GoodIBrL imgP cs sf.
  Proof.
    intros HS2 HD Hhi Hp0 Hcfg Hpend Hne HCK0 Hmeie0 HT HC HCKN HX2 Hab0.
    pose proof HC as HC0.
    destruct HC as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hsf & HD' & Hpmp' & Hhi' & Hnpc' & Hust' & Hctx' & HCall
                    & HPc' & Hslots & Habs & Hcur' & Hpc' & Hregs' & Hf1 & Hf2 & HW0).
    subst sf.
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    pose proof (Hslots Hne) as Hsl.
    assert (HPend' : PendingB p0 ctxs' m u cs0 hu).
    { refine (conj Hu (conj Hcsu (conj HUTu (conj Hsm (conj _ (conj _ (conj Hnpcu (conj Hxa (conj _ (conj _ _)))))))))).
      - rewrite (Hsl 32%nat ltac:(lia)). exact Hpcu.
      - intros r Hr. rewrite (Hregu r Hr). rewrite <- (Hsl (Z.to_nat r) (save_regs_lt r Hr)). reflexivity.
      - exact (pendingB_mem_step p0 curp ctxs qs R m0 mc0 h0 t _ u hu cs0 HS2 HD Hhi Hcfg Hp0 Hne Hpmpu HT HC0 Hcsu Hsm HM).
      - pose proof (Hsl 0%nat ltac:(lia)) as E. rewrite Nat.add_0_r in E. rewrite E. exact Hpmpu.
      - refine (eq_trans Hx2u _). exact (eq_sym (Hsl 2%nat ltac:(lia))). }
    cbn [mpcsrs] in HCKN.
    assert (HCK' : CsrKeep (of_hw hu) (of_hw h2)) by exact (CsrKeep_cycle _ _ _ HCK0 Hmeie0 HCKN).
    assert (Hmeie' : r_meie (of_hw h2) = 0) by exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HCKN)))))).
    assert (HIB : IBBody imgP (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User) p0 curp' ctxs' qs' R' m mc h2 u cs0 hu).
    { refine (conj eq_refl (conj HD' (conj Hpmp' (conj Hhi' (conj Hnpc' (conj Hp0 (conj Hctx' (conj _ (conj HPend' (conj HCK' Hmeie')))))))))).
      exact (CfgInj_W0Same _ ctxs ctxs' HW0 Hcfg). }
    destruct (Nat.eq_dec (W2N curp') p0) as [Heq | Hne'].
    - right. exists p0, curp', ctxs', qs', R', m, mc, h2, u, cs0, hu.
      exact (conj HIB (conj Heq (conj (resumeB_of_cycle imgP p0 curp curp' ctxs' qs' R' m mc h2 u cs0 hu HD' Hp0 Heq Hcur' HPend' HCK' Hpc' Hnpc' Hregs' HX2) (AbsRun_trans _ _ _ _ Hab0 Habs)))).
    - left. exists p0, curp', ctxs', qs', R', m, mc, h2, u, cs0, hu.
      exact (conj HIB (conj Hne' (conj (Hust' Hne') (conj (HPc' Hne') (AbsRun_trans _ _ _ _ Hab0 Habs))))).
  Qed.

  Theorem good2L_pre_off (P : Params) (cs : CS) : Stat2 P -> KSafeGO P ->
    forall s, Good2L P cs s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (PreM ((fun s' => Good2L P cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s'))).
  Proof.
    intros HS2 HKS s Hg HU HO.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpcc & Habs).
    subst s.
    pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof HD as HD0. pose proof HS2 as HS2c.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => mpmode t = Machine /\
                  TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t)).
    { refine (UTs_weak _ _ _ (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu) _ s0 _).
      - intros t Ht. exact (conj (TrapAny_mode _ _ _ (proj1 Ht)) (proj1 Ht)).
      - refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
        refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    pose proof (prot_of_range (Hw := eq_refl) (of_hw h0) lo _ Hwr (Hklt curp ctxs qs Hl1 Hl2 Hinv)) as Hprot.
    refine (UT_XSI_TAU _ img_mem xs_img2 s0 h0 _ _ eq_refl eq_refl Hprot HU HUT _ _).
    - intros sl t HPC HTS HTA HUt.
      pose proof (HKS curp ctxs qs R m0 mc0 h0 sl _ t HD0 Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & _ & Hoff) HUt' _.
      apply runsToNonDet.runsToDone. exact (conj (Good2L_comp _ _ _ _ Hg Habs) (conj HUt' Hoff)).
    - intros u b Hpc Hun Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.

  Theorem goodIBL_res_pre (P : Params) (cs : CS) : Stat2 P -> KSafeGOI P -> (1 < pr_npn P)%nat ->
    forall s, GoodIBrL P cs s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (PreM ((fun s' => Good2L P cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s'))).
  Proof.
    intros HS2 HKS Hn s Hg HU HO.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hcurp & Hres & Habs).
    destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & Hp0 & Hctx & Hcfg & Hpend & HCKb & Hmeie).
    subst s.
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    destruct Hres as (_ & Herase & Hrg & Hpcr & Hnpcr).
    cbn [mpbase mpcsrs mpmode getMachine] in Herase, Hrg, Hpcr, Hnpcr.
    pose proof Herase as Her. rewrite Hcsu in Her.
    set (r := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hxsub : C.XSubP (RiscvMachine.getXAddrs (getMachine (mpbase u))) (RiscvMachine.getXAddrs (getMachine (mpbase r)))).
    { intros a Hpa _. exact (UEnv_xprog _ _ _ _ (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) a Hpa). }
    assert (HXA : C.XAccProg (mpcsrs u) (RiscvMachine.getXAddrs (getMachine (mpbase u)))).
    { intros x Hacc Hx.
      assert (Hsm' : pmpsame cs0 (mpcsrs u)).
      { destruct Hsm as (A1 & A2 & A3 & A4 & A5).
        exact (conj (eq_sym A1) (conj (eq_sym A2) (conj (eq_sym A3) (conj (eq_sym A4) (eq_sym A5))))). }
      exact (Hxa x Hx (Acc_pmpsame _ _ x Hsm' Hacc)). }
    pose proof (ut_resumeC cs0 u r (PuB hu u) HUTu Hu eq_refl Herase Hsm Hrg Hpcr Hnpcr Hxsub HXA HM) as HUT.
    assert (Hnn : NN r) by exact Hnpc.
    assert (Hal : AlPc r).
    { unfold AlPc. cbn [mpbase getMachine r]. rewrite <- Hpcr. rewrite Hpcu. apply al_land4. }
    pose proof HD as HD0. pose proof HS2 as HS2c.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her' & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    pose proof (prot_of_range (Hw := eq_refl) (of_hw h0) lo _ Hwr (Hklt curp ctxs qs Hl1 Hl2 Hinv)) as Hprot.
    refine (UT_XSI_TAUQ _ img_mem xs_img2 r h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
    - intros t (t1' & (t1 & (Hm1 & HTA1) & HMR) & HRel) Hbc Hun.
      pose proof (TrapAnyG_resume _ curp ctxs qs R m0 mc0 h0 hu _ t1 t1' t _ _ cs0 _
                    HS2c HD0 Hhi (proj1 Hok0) HTA1 HMR HRel Her Hbc) as (Hmode & d & Hd & HTA2).
      refine (conj Hmode _).
      assert (Hd' : phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog (getMachine (mpbase u)))
                    = (d ++ RiscvMachine.getLog (getMachine (mpbase u)))%list).
      { rewrite <- Hpcr. exact (eq_trans (phase_log_agree _ _ _ _ (eq_sym (Hrg 11))) Hd). }
      rewrite (phase_log_app (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog (getMachine (mpbase u)))) in Hd'.
      pose proof (app_inv_tail _ _ _ Hd') as Hdd.
      rewrite (phase_log_app (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)).
      rewrite Hdd. exact HTA2.
    - intros sl t HPC HTS HTA _ HUt.
      pose proof (HKS p0 curp ctxs qs R m0 mc0 h0 sl _ t Hp0 HD0 Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & _ & Hoff & _ & _) HUt' _.
      apply runsToNonDet.runsToDone.
      exact (conj (Good2L_of_CycPostI _ cs p0 curp ctxs qs _ _ Hn Hp0 Hcurp Habs Hg) (conj HUt' Hoff)).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.

  Theorem goodIBnL_pre (cs : CS) : Stat2 imgP -> KSafeGOI imgP ->
    forall s, GoodIBnL imgP cs s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (PreM ((fun s' => (GoodIBnL imgP cs s' \/ GoodIBrL imgP cs s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s'))).
  Proof.
    intros HS2 HKS s Hg HU HO.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hne & Hust & Hpcc & Habs).
    destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & Hp0 & Hctx & Hcfg & Hpend & HCKb & Hmeie).
    subst s.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                  TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
    - intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (HKS p0 curp ctxs qs R m0 mc0 h0 sl _ t Hp0 HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (HC & _ & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      exact (conj (goodIBnL_after_cycle cs p0 curp ctxs qs R m0 mc0 h0 t t' u cs0 hu HS2 HD Hhi Hp0 Hcfg Hpend Hne HCKb Hmeie (proj2 HPt) HC HCKN HX2 Habs)
                  (conj HUt' Hoff)).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.

  Theorem good2L_pre_armed (cs : CS) : Stat2 imgP -> KSafeGO imgP -> KSafeGI imgP ->
    forall s, Good2L imgP cs s -> Unch img_mem xs_img2 s -> ArmedS s ->
      runsTo XSI s (PreM (QQL cs)).
  Proof.
    intros HS2 HKO HKI s Hg HU Harm.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & Habs).
    pose proof (Harm curp ctxs qs R m0 mc0 h0 Hs HD) as (HArm & Hcfg).
    destruct HArm as (Hc0 & Hmeie0 & Hmtvm0).
    subst s.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    pose proof (Dyn_pmpdyn imgP curp ctxs qs R m0 mc0 h0 HD) as (Hcurlt & HPmpC).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    set (lg := phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)).
    assert (HUT : UT s0 (fun t => TrapAny lg h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (HPP : forall t, (TrapAny lg h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t) ->
                    mpmode t = Machine /\ exists lg', TrapAny lg' h0 t).
    { intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) (ex_intro (fun lg0 => TrapAny lg0 h0 t) lg HTA)). }
    pose proof (node_pmppc_A _ h0 s0 HPP Hok Hpmp eq_refl eq_refl Hal HUT) as HPc0.
    refine (UT_XSI_TAULQ _ img_mem xs_img2 s0 h0 lg _ _ eq_refl eq_refl Hprot HU Hnn Hal
              (nommio_P0 h0 Hpmp Hc0) (NoLoSt_of_hw h0 Hpmp) HUT _ _ _).
    - intros t (HTA & _) _ _. exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (HKO curp ctxs qs R m0 mc0 h0 sl _ t HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & _ & Hoff) HUt' _.
      apply runsToNonDet.runsToDone. left. exact (conj (Good2L_comp _ _ _ _ Hg Habs) (conj HUt' Hoff)).
    - intros u b HUu Hpc Hun Hnn' Hal' Hl Hlo Ht.
      pose proof Hpc as (Hbc & Hcs & Hmd).
      assert (Hcs' : mpcsrs u = of_hw h0) by exact Hcs.
      assert (HPcu : PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h0).
      { refine (node_pmppc_A _ h0 u HPP Hok Hpmp Hcs' Hmd Hal' HUu). }
      assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (QQL cs)).
      {
        refine (irq_obligation (Kset_of imgP curp ctxs qs) s0 (IrqPostG imgP curp ctxs qs u) _ u Hmtvm0 Hpc Hun eq_refl
                  (HKI curp ctxs qs R m0 mc0 h0 u HD Hpmp Hctx Hhi Hpc Hal' HPcu) _).
        intros t HPost HUt HI. apply runsToNonDet.runsToDone. right.
          destruct HPost as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hsf & HD' & Hpmp2 & Hhi2 & Hnpc2 & Hust2 & Hctxi & HPc2 & HAbs & Hcur'
                          & Hpcu & Hregu & Hx2u & Hlog & Hoff & Hfr & Hdom & HW0 & HCKN).
          subst t.
          assert (Hn : (1 < pr_npn imgP)%nat) by (vm_compute; repeat constructor).
          assert (Hne : W2N curp' <> W2N curp).
          { rewrite Hcur'. intros E.
            destruct (Nat.lt_ge_cases (W2N curp + 1) (pr_npn imgP)) as [Hl' | Hge].
            - rewrite Nat.mod_small in E by exact Hl'. lia.
            - assert (Hq : (W2N curp + 1)%nat = pr_npn imgP) by lia. rewrite Hq in E. rewrite Nat.mod_same in E by lia. lia. }
          assert (HCKN' : CsrKeepN (of_hw h0) (of_hw h2)).
          { change (CsrKeepN (mpcsrs u) (of_hw h2)) in HCKN. rewrite Hcs' in HCKN. exact HCKN. }
          pose proof (CsrKeep_cycle _ _ _ (CsrKeep_refl _) Hmeie0 HCKN') as HCK.
          pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HCKN')))))) as Hmeie2.
          assert (HUT0 : UT u (fun t0 => mpmode t0 = Machine /\ TrapAny lg h0 t0)).
          { unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|]. intros t0 (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA). }
          pose proof (UT_PuB_node h0 s0 u Hc0 HPc0 HPcu Hl HUT0) as HUTpb.
          assert (Hsm : pmpsame (mpcsrs u) (of_hw h0)).
          { rewrite Hcs'. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))). }
          assert (HXa : forall a, In a (RiscvMachine.getXAddrs (getMachine (mpbase u))) -> Acc (of_hw h0) a -> XProg a).
          { intros a Hin Hacc. exact (xa_acc_prog h0 a Hpmp (proj1 Hun a Hin) Hacc). }
          pose proof (irq_acc_mem_lo curp ctxs qs R m0 mc0 h0 curp' ctxs' qs' R' m mc h2 u HS2 HD Hhi Hpmp HD' Hhi2 Hfr Hdom Hlo) as HM.
          assert (HPmpC' : PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs' (bits.of_Z 32 0)))) h0).
          { rewrite (HW0 (W2N curp) Hcurlt). exact HPmpC. }
          refine (conj _ (conj HUt Hoff)). left.
          exists (W2N curp), curp', ctxs', qs', R', m, mc, h2, u, (of_hw h0), h0.
          refine (conj _ (conj Hne (conj (Hust2 Hne) (conj HPc2 (AbsRun_trans _ _ _ _ Habs HAbs))))).
          refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                    (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
          refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
      }
      destruct HIO as [Hv Hr]. refine (conj Hv _).
      apply runsToNonDet.runsToDone. exact (conj eq_refl Hr).
  Qed.
  Theorem good2L_pre_armedAr (cs : CS) : Stat2 imgP -> KSafeGO imgP -> KSafeGI imgP ->
    forall s, Good2LAr cs imgP s -> Unch img_mem xs_img2 s ->
      runsTo XSI s (PreM (QQL cs)).
  Proof.
    intros HS2 HKO HKI s Hg HU.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & HArm & Hcfg & Habs).
    destruct HArm as (Hc0 & Hmeie0 & Hmtvm0).
    subst s.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    pose proof (Dyn_pmpdyn imgP curp ctxs qs R m0 mc0 h0 HD) as (Hcurlt & HPmpC).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    set (lg := phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)).
    assert (HUT : UT s0 (fun t => TrapAny lg h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (HPP : forall t, (TrapAny lg h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t) ->
                    mpmode t = Machine /\ exists lg', TrapAny lg' h0 t).
    { intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) (ex_intro (fun lg0 => TrapAny lg0 h0 t) lg HTA)). }
    pose proof (node_pmppc_A _ h0 s0 HPP Hok Hpmp eq_refl eq_refl Hal HUT) as HPc0.
    refine (UT_XSI_TAULQ _ img_mem xs_img2 s0 h0 lg _ _ eq_refl eq_refl Hprot HU Hnn Hal
              (nommio_P0 h0 Hpmp Hc0) (NoLoSt_of_hw h0 Hpmp) HUT _ _ _).
    - intros t (HTA & _) _ _. exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (HKO curp ctxs qs R m0 mc0 h0 sl _ t HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & _ & Hoff) HUt' _.
      apply runsToNonDet.runsToDone. left. exact (conj (Good2L_comp _ _ _ _ Hg Habs) (conj HUt' Hoff)).
    - intros u b HUu Hpc Hun Hnn' Hal' Hl Hlo Ht.
      pose proof Hpc as (Hbc & Hcs & Hmd).
      assert (Hcs' : mpcsrs u = of_hw h0) by exact Hcs.
      assert (HPcu : PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h0).
      { refine (node_pmppc_A _ h0 u HPP Hok Hpmp Hcs' Hmd Hal' HUu). }
      assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (QQL cs)).
      {
        refine (irq_obligation (Kset_of imgP curp ctxs qs) s0 (IrqPostG imgP curp ctxs qs u) _ u Hmtvm0 Hpc Hun eq_refl
                  (HKI curp ctxs qs R m0 mc0 h0 u HD Hpmp Hctx Hhi Hpc Hal' HPcu) _).
        intros t HPost HUt HI. apply runsToNonDet.runsToDone. right.
          destruct HPost as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hsf & HD' & Hpmp2 & Hhi2 & Hnpc2 & Hust2 & Hctxi & HPc2 & HAbs & Hcur'
                          & Hpcu & Hregu & Hx2u & Hlog & Hoff & Hfr & Hdom & HW0 & HCKN).
          subst t.
          assert (Hn : (1 < pr_npn imgP)%nat) by (vm_compute; repeat constructor).
          assert (Hne : W2N curp' <> W2N curp).
          { rewrite Hcur'. intros E.
            destruct (Nat.lt_ge_cases (W2N curp + 1) (pr_npn imgP)) as [Hl' | Hge].
            - rewrite Nat.mod_small in E by exact Hl'. lia.
            - assert (Hq : (W2N curp + 1)%nat = pr_npn imgP) by lia. rewrite Hq in E. rewrite Nat.mod_same in E by lia. lia. }
          assert (HCKN' : CsrKeepN (of_hw h0) (of_hw h2)).
          { change (CsrKeepN (mpcsrs u) (of_hw h2)) in HCKN. rewrite Hcs' in HCKN. exact HCKN. }
          pose proof (CsrKeep_cycle _ _ _ (CsrKeep_refl _) Hmeie0 HCKN') as HCK.
          pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HCKN')))))) as Hmeie2.
          assert (HUT0 : UT u (fun t0 => mpmode t0 = Machine /\ TrapAny lg h0 t0)).
          { unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|]. intros t0 (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA). }
          pose proof (UT_PuB_node h0 s0 u Hc0 HPc0 HPcu Hl HUT0) as HUTpb.
          assert (Hsm : pmpsame (mpcsrs u) (of_hw h0)).
          { rewrite Hcs'. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))). }
          assert (HXa : forall a, In a (RiscvMachine.getXAddrs (getMachine (mpbase u))) -> Acc (of_hw h0) a -> XProg a).
          { intros a Hin Hacc. exact (xa_acc_prog h0 a Hpmp (proj1 Hun a Hin) Hacc). }
          pose proof (irq_acc_mem_lo curp ctxs qs R m0 mc0 h0 curp' ctxs' qs' R' m mc h2 u HS2 HD Hhi Hpmp HD' Hhi2 Hfr Hdom Hlo) as HM.
          assert (HPmpC' : PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs' (bits.of_Z 32 0)))) h0).
          { rewrite (HW0 (W2N curp) Hcurlt). exact HPmpC. }
          refine (conj _ (conj HUt Hoff)). left.
          exists (W2N curp), curp', ctxs', qs', R', m, mc, h2, u, (of_hw h0), h0.
          refine (conj _ (conj Hne (conj (Hust2 Hne) (conj HPc2 (AbsRun_trans _ _ _ _ Habs HAbs))))).
          refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                    (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
          refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
      }
      destruct HIO as [Hv Hr]. refine (conj Hv _).
      apply runsToNonDet.runsToDone. exact (conj eq_refl Hr).
  Qed.


  Theorem boot_good2LAr (P : Params) (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
    pr_lo P = 0x4000 -> pr_entry P = ZToReg 0x100 -> ZToReg 0x840 = ctx_of (pr_cbase P) (W2N curp) ->
    @hw_okM 32 h -> DynBoot P curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) -> CtxAll (pr_npn P) ctxs ->
    Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) = 0x60 -> CfgInj (pr_npn P) ctxs ->
    forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
                 (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 -> Good2LAr (cs_of curp ctxs qs) P s0.
  Proof.
    intros Hlo Hentry Hctx Hok DB Hhi Hctxall Hc0 Hcfg s0 Hs0.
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
    exists curp, ctxs, qs, R, (RiscvMachine.mkRiscvMachine (boot_regs (RiscvMachine.getRegs mb) h) p0 n0
                                 (RiscvMachine.getMem mb) (RiscvMachine.getXAddrs mb) l0 t0), mc, (hfirst h).
    split; [exact Hs|].
    refine (conj _ (conj _ (conj Hhi (conj _ (conj _ (conj Hctxall (conj _ (conj _ (conj Hcfg (AbsRun_refl _ _)))))))))).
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
    - cbn [RiscvMachine.getPc]. rewrite Hpc. exact (ust_init _ _).
    - unfold PmpPc. cbn [RiscvMachine.getPc]. rewrite Hpc. refine (conj (fun Hl => _) (conj (fun _ => _) (fun Hge => _))).
      + exfalso. vm_compute in Hl. discriminate Hl.
      + reflexivity.
      + exfalso. cbv in Hge. exact (Hge eq_refl).
    - exact (armed_hfirst h).
  Qed.
End StepIF.

Lemma GoodIOL_GoodIO cs s : GoodIOL cs s -> GoodIO s.
Proof.
  intros ([Hg | Hg] & HU & HO); (split; [ | exact (conj HU HO)]).
  - left. destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hb & Hne & Hu & Hp & _).
    exists p0, curp, ctxs, qs, R, m0, mc0, h0, u, cs0, hu. exact (conj Hb (conj Hne (conj Hu Hp))).
  - right. destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hb & Hc & Hr & _).
    exists p0, curp, ctxs, qs, R, m0, mc0, h0, u, cs0, hu. exact (conj Hb (conj Hc Hr)).
Qed.

Lemma QQL_QQ cs s : QQL cs s -> QQ s.
Proof.
  intros [(Hg & HU & HO) | H].
  - left. exact (conj (Good2L_Good2 _ _ _ Hg) (conj HU HO)).
  - right. exact (GoodIOL_GoodIO _ _ H).
Qed.

Lemma QQL_user cs s : QQL cs s -> mpmode s = User.
Proof. intros H. exact (QQ_user s (QQL_QQ _ _ H)). Qed.

(** L'état abstrait du premier état utilisateur (copie de [KHwL.cs_img]). *)
Definition cs_img : CS := cs_of (Wd 0) ctxs_img qs_img.

Definition SysInvQL (s : MPrivMachine) : Prop := runsTo XSI s (QQL cs_img).

Lemma phase_preL cs s : QQL cs s -> runsTo XSI s (PreM (QQL cs)).
Proof.
  intros [(Hg & HU & HO) | ([Hg | Hg] & HU & HO)].
  - eapply pre_weaken; [ | exact (good2L_pre_off Hled_img imgP cs (stat2_img E_pcode_ex) ksafeGO_img s Hg HU HO)].
    intros t H. left. exact H.
  - eapply pre_weaken; [ | exact (goodIBnL_pre Hled_img cs (stat2_img E_pcode_ex) ksafeGOI_img s Hg HU HO)].
    intros t H. right. exact H.
  - assert (Hn : (1 < pr_npn imgP)%nat) by (vm_compute; repeat constructor).
    eapply pre_weaken; [ | exact (goodIBL_res_pre imgP cs (stat2_img E_pcode_ex) ksafeGOI_img Hn s Hg HU HO)].
    intros t H. left. exact H.
Qed.

Lemma phase_pre_armedL s : Good2L imgP cs_img s -> Unch img_mem xs_img2 s -> ArmedS s -> runsTo XSI s (PreM (QQL cs_img)).
Proof.
  intros Hg HU Ha.
  exact (good2L_pre_armed Hled_img cs_img (stat2_img E_pcode_ex) ksafeGO_img ksafeGI_img s Hg HU Ha).
Qed.

(** Le premier état utilisateur, interruptions armées, vérifie l'invariant. *)
Theorem sysinvQL_armed s : Good2L imgP cs_img s -> Unch img_mem xs_img2 s -> ArmedS s -> SysInvQL s.
Proof. intros Hg HU Ha. exact (pre_done _ _ (phase_pre_armedL s Hg HU Ha)). Qed.

Theorem sysinvQL_step s : SysInvQL s -> XSI s SysInvQL.
Proof.
  intros H. destruct H as [Hq | mid Hs Hmid].
  - pose proof (phase_preL _ s Hq) as HP. pose proof (QQL_user _ s Hq) as Hm.
    destruct HP as [HP | mid Hs Hmid].
    + exfalso. destruct HP as [Hm' _]. rewrite Hm in Hm'. discriminate Hm'.
    + refine (XSI_weaken s mid _ Hs _). intros t Ht. exact (pre_done _ _ (Hmid t Ht)).
  - exact (XSI_weaken s mid _ Hs Hmid).
Qed.

Print Assumptions sysinvQL_armed.
Print Assumptions sysinvQL_step.

Lemma sysinvQL_armedAr s : Good2LAr cs_img imgP s -> Unch img_mem xs_img2 s -> SysInvQL s.
Proof.
  intros Hg HU.
  exact (pre_done _ _ (good2L_pre_armedAr Hled_img cs_img (stat2_img E_pcode_ex) ksafeGO_img ksafeGI_img s Hg HU)).
Qed.

(** L'état d'arrivée de [boot.s] (après le [mret]) vérifie l'invariant. *)
Theorem boot_sysinvQL (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (boot_regs regs h) img_mem xs_img2 nil (hboot h) s0 -> SysInvQL s0.
Proof.
  intros Hok Hregs s0 Hs0. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  assert (HU : Unch img_mem xs_img2 s0).
  { destruct Hs0 as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. rewrite Hm, Hx. split; [intros x Hx'; exact Hx' | intros x _; reflexivity]. }
  refine (sysinvQL_armedAr s0 _ HU).
  refine (boot_good2LAr imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl _ Hok DB Hhi _ _ ctxs_img_cfginj s0 Hs0).
  - vm_compute. reflexivity.
  - exact ctxs_img_all.
  - exact ctxs_img_cfg0.
Qed.

(** Du reset : [MieR] est la seule hypothèse sur les CSR hors [hw_okM] (le reset de Kami la vérifie). *)
Theorem sysinvQL_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> MieR (of_hw h) Machine -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> SysInvQL s.
Proof.
  intros Hok Hmie Hregs s Hs.
  assert (HRT : RTs (St (Wd 0) regs img_mem xs_img2 nil h) SysInvQL).
  { apply (boot_RT (Hw := eq_refl) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub
             ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    intros s0 Hs0. apply RT_done. exact (boot_sysinvQL h regs Hok Hregs s0 Hs0). }
  assert (HU : Unch img_mem xs_img2 s).
  { destruct Hs as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. rewrite Hm, Hx. split; [intros x Hx'; exact Hx' | intros x _; reflexivity]. }
  assert (HM : MieInv s).
  { destruct Hs as (_ & m & mc & -> & _). exact Hmie. }
  refine (RT_XSI s SysInvQL (QQL cs_img) (HRT s Hs) HU HM _).
  intros t Ht _ _. exact Ht.
Qed.


Definition HInvQL (s : MPrivMachine) : Prop := exists s0, XLeM s0 s /\ SysInvQL s0.

Theorem hinvQL_step (s : MPrivMachine) : HInvQL s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvQL.
Proof.
  intros (s0 & Hl & HS) b.
  pose proof (sysinvQL_step s0 HS b) as H0.
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.



Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 12 15 img_vec).

Theorem hinvQL_reset : HInvQL kreset.
Proof.
  exists s_shadow. split.
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - refine (sysinvQL_reset h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) mie_reset regs_init_kami s_shadow _).
    split; [ exact (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) | ].
    eexists _, _. split; [ reflexivity | ].
    cbn [getMachine withXAddrs m_reset RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs RiscvMachine.getLog].
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj riscvMemInit_img (conj eq_refl eq_refl))))).
Qed.

(** ** Le théorème : le processeur pipeliné, depuis la mise sous tension, avec interruptions armées *)
Theorem hw_system_Q_abs :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 12 15 Hi1Q Hi2Q img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvQL s /\ KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb.
  exact (p4mm_priv_sound 12 15 Hi1Q Hi2Q Hm1Q Hm2Q Hm3Q img_vec KCompile.localsL32_ok KCompile.mem32_ok
           HInvQL hinvQL_reset (fun s Hs b => hinvQL_step s Hs b) t mFinal Hb).
Qed.
Print Assumptions sysinvQL_reset.
Print Assumptions hinvQL_step.
Print Assumptions hinvQL_reset.
Print Assumptions hw_system_Q_abs.
