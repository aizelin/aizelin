(** * Interruptions, phase 2, (c2) point (2b) : l'invariant [QQLF] = [QQL] avec [h_pmpcfg0 hu = cfgP0] dans chaque noeud.

    [QQLF cs s] : comme [QQL], avec le conjoint [h_pmpcfg0 hu = cfgP0] (le noeud interrompu a ete pris en phase du
    producteur) en dernier de [GoodIBnLF]/[GoodIBrLF].  Etabli aux deux sites armes ([Hc0]), conserve par
    [goodIBnL_preIF] ; [QQLF -> QQL] ([QQLF_QQL]) et [QQLF -> QQO] ([QQLF_QQO], par [nomid_of_P0cfg]). *)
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
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).
Require Import KStepIG KStepIGO2 KStepIGO.

Section DefsLF.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).

  Definition GoodIBnLF (P : Params) (cs : CS) (s : MPrivMachine) : Prop :=
    exists p0 curp ctxs qs R m0 mc0 h0 u cs0 hu,
      IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu /\ W2N curp <> p0 /\
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) /\
      PmpPc (RiscvMachine.getPc m0) h0 /\ AbsRun P cs (cs_of curp ctxs qs) /\ h_pmpcfg0 hu = cfgP0.

  Definition GoodIBrLF (P : Params) (cs : CS) (s : MPrivMachine) : Prop :=
    exists p0 curp ctxs qs R m0 mc0 h0 u cs0 hu,
      IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu /\ W2N curp = p0 /\ ResumeRelB u s /\ AbsRun P cs (cs_of curp ctxs qs) /\ h_pmpcfg0 hu = cfgP0.

  Definition GoodIOLF (cs : CS) (s : MPrivMachine) : Prop :=
    (GoodIBnLF imgP cs s \/ GoodIBrLF imgP cs s) /\ Unch img_mem xs_img2 s /\ IrqOffI s.

  Definition QQLF (cs : CS) (s : MPrivMachine) : Prop := GoodOffCL cs s \/ GoodIOLF cs s.

  Lemma GoodIBrLF_GoodIBrL P cs s : GoodIBrLF P cs s -> GoodIBrL P cs s.
  Proof.
    intros (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & H1 & H2 & H3 & H4 & _).
    exists p0, curp, ctxs, qs, R, m0, mc0, h0, u, cs0, hu. exact (conj H1 (conj H2 (conj H3 H4))).
  Qed.

  Lemma GoodIBnLF_GoodIBnL P cs s : GoodIBnLF P cs s -> GoodIBnL P cs s.
  Proof.
    intros (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & H1 & H2 & H3 & H4 & H5 & _).
    exists p0, curp, ctxs, qs, R, m0, mc0, h0, u, cs0, hu. exact (conj H1 (conj H2 (conj H3 (conj H4 H5)))).
  Qed.

  Lemma QQLF_QQL cs s : QQLF cs s -> QQL cs s.
  Proof.
    intros [H | (Hb & HU & HO)]; [exact (or_introl H)|].
    refine (or_intror (conj _ (conj HU HO))).
    destruct Hb as [Hb | Hb]; [left; exact (GoodIBnLF_GoodIBnL _ _ _ Hb) | right; exact (GoodIBrLF_GoodIBrL _ _ _ Hb)].
  Qed.

  Lemma QQLF_QQO cs s : QQLF cs s -> QQO cs s.
  Proof.
    intros [H | (Hb & HU & HO)]; [exact (or_introl H)|].
    refine (or_intror (conj _ (conj HU HO))).
    destruct Hb as [Hb | Hb].
    - destruct Hb as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & HB & Hd & Hp & Hpc & Hab & Hf).
      left. exists p0, curp, ctxs, qs, R, m0, mc0, h0, u, cs0, hu.
      exact (conj (ibbodyO_of_B _ _ _ _ _ _ _ _ _ _ _ _ _ HB (nomid_of_P0cfg _ _ _ _ _ _ _ _ _ _ _ _ _ HB Hf)) (conj Hd (conj Hp (conj Hpc Hab)))).
    - destruct Hb as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & HB & Hd & Hres & Hab & Hf).
      right. exists p0, curp, ctxs, qs, R, m0, mc0, h0, u, cs0, hu.
      exact (conj (ibbodyO_of_B _ _ _ _ _ _ _ _ _ _ _ _ _ HB (nomid_of_P0cfg _ _ _ _ _ _ _ _ _ _ _ _ _ HB Hf)) (conj Hd (conj Hres Hab))).
  Qed.
End DefsLF.

Section StepIGF.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Lemma goodIBnL_after_cycleF cs p0 curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0 (t sf u : MPrivMachine) cs0 hu :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) ->
    (p0 < pr_npn imgP)%nat -> CfgInj (pr_npn imgP) ctxs -> PendingB p0 ctxs m0 u cs0 hu -> W2N curp <> p0 ->
    CsrKeep (of_hw hu) (of_hw h0) -> r_meie (of_hw h0) = 0 ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI imgP p0 curp ctxs qs (Mm t) sf ->
    CsrKeepN (of_hw h0) (mpcsrs sf) -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp sf ->
    h_pmpcfg0 hu = cfgP0 -> AbsRun imgP cs (cs_of curp ctxs qs) -> GoodIBnLF imgP cs sf \/ GoodIBrLF imgP cs sf.
  Proof.
    intros HS2 HD Hhi Hp0 Hcfg Hpend Hne HCK0 Hmeie0 HT HC HCKN HX2 Hf Hab0.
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
      exact (conj HIB (conj Heq (conj (resumeB_of_cycle imgP p0 curp curp' ctxs' qs' R' m mc h2 u cs0 hu HD' Hp0 Heq Hcur' HPend' HCK' Hpc' Hnpc' Hregs' HX2) (conj (AbsRun_trans _ _ _ _ Hab0 Habs) Hf)))).
    - left. exists p0, curp', ctxs', qs', R', m, mc, h2, u, cs0, hu.
      exact (conj HIB (conj Hne' (conj (Hust' Hne') (conj (HPc' Hne') (conj (AbsRun_trans _ _ _ _ Hab0 Habs) Hf))))).
  Qed.

  Theorem goodIBnL_preIF (cs : CS) : Stat2 imgP -> KSafeGOI imgP ->
    forall s, GoodIBnLF imgP cs s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (PreM ((fun s' => ((GoodIBnLF imgP cs s' \/ GoodIBrLF imgP cs s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s'))).
  Proof.
    intros HS2 HKS s Hg HU HO.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hne & Hust & Hpcc & Habs & Hf).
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
      exact (conj (conj (goodIBnL_after_cycleF cs p0 curp ctxs qs R m0 mc0 h0 t t' u cs0 hu HS2 HD Hhi Hp0 Hcfg Hpend Hne HCKb Hmeie (proj2 HPt) HC HCKN HX2 Hf Habs)
                  (conj HUt' Hoff)) (phiso_trapram imgP s0 t t' h0 eq_refl (proj2 HPt) (highsame_cycpost imgP p0 curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC))).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.

  Theorem good2L_pre_armedIF (cs : CS) : Stat2 imgP -> KSafeHO imgP -> KSafeGI imgP ->
    forall s, Good2L imgP cs s -> Unch img_mem xs_img2 s -> ArmedS s -> HiNone s ->
      runsTo XSI s (PreM (fun s' => QQLF cs s' /\ PhaseIso imgP s s')).
  Proof.
    intros HS2 HKO HKI s Hg HU Harm Hhn.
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
    refine (UT_XSI_TAULHQ _ img_mem xs_img2 s0 h0 lg _ _ eq_refl eq_refl Hprot HU Hnn Hal
              (nommio_P0 h0 Hpmp Hc0) (StConf_of_hw h0 Hpmp) Hhn HUT _ _ _).
    - intros t (HTA & _) _ _. exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (HKO curp ctxs qs R m0 mc0 h0 sl _ t HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & Hoff & Hhs) HUt' _.
      apply runsToNonDet.runsToDone.
      exact (conj (or_introl (conj (Good2L_comp _ _ _ _ Hg Habs) (conj HUt' Hoff)))
                  (phiso_trapram _ s0 t t' h0 eq_refl (proj2 HPt) Hhs)).
    - intros u b HUu Hpc Hun Hnn' Hal' Hl Hlo HMH HHN Ht.
      pose proof Hpc as (Hbc & Hcs & Hmd).
      assert (Hcs' : mpcsrs u = of_hw h0) by exact Hcs.
      assert (HPcu : PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h0).
      { refine (node_pmppc_A _ h0 u HPP Hok Hpmp Hcs' Hmd Hal' HUu). }
      assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (fun s' => QQLF cs s' /\ PhaseIso imgP s0 s')).
      {
        refine (irq_obligation (Kset_of imgP curp ctxs qs) s0 (IrqPostG imgP curp ctxs qs u) _ u Hmtvm0 Hpc Hun eq_refl
                  (HKI curp ctxs qs R m0 mc0 h0 u HD Hpmp Hctx Hhi Hpc Hal' HPcu) _).
        intros t HPost HUt HI. apply runsToNonDet.runsToDone.
          assert (HPI : PhaseIso imgP s0 t)
            by exact (phiso_of imgP s0 u t (fun x Hown => proj2 HMH x Hown) (highsame_irqpost imgP curp ctxs qs R m0 mc0 h0 u t HS2 HD HPost)).
          refine (conj _ HPI). right.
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
          refine (conj _ (conj Hne (conj (Hust2 Hne) (conj HPc2 (conj (AbsRun_trans _ _ _ _ Habs HAbs) Hc0))))).
          refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                    (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
          refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
      }
      destruct HIO as [Hv Hr]. refine (conj Hv _).
      apply runsToNonDet.runsToDone. exact (conj eq_refl Hr).
  Qed.

  Theorem good2L_pre_armedArIF (cs : CS) : Stat2 imgP -> KSafeHO imgP -> KSafeGI imgP ->
    forall s, Good2LAr cs imgP s -> Unch img_mem xs_img2 s -> HiNone s ->
      runsTo XSI s (PreM (fun s' => QQLF cs s' /\ PhaseIso imgP s s')).
  Proof.
    intros HS2 HKO HKI s Hg HU Hhn.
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
    refine (UT_XSI_TAULHQ _ img_mem xs_img2 s0 h0 lg _ _ eq_refl eq_refl Hprot HU Hnn Hal
              (nommio_P0 h0 Hpmp Hc0) (StConf_of_hw h0 Hpmp) Hhn HUT _ _ _).
    - intros t (HTA & _) _ _. exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (HKO curp ctxs qs R m0 mc0 h0 sl _ t HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & Hoff & Hhs) HUt' _.
      apply runsToNonDet.runsToDone.
      exact (conj (or_introl (conj (Good2L_comp _ _ _ _ Hg Habs) (conj HUt' Hoff)))
                  (phiso_trapram _ s0 t t' h0 eq_refl (proj2 HPt) Hhs)).
    - intros u b HUu Hpc Hun Hnn' Hal' Hl Hlo HMH HHN Ht.
      pose proof Hpc as (Hbc & Hcs & Hmd).
      assert (Hcs' : mpcsrs u = of_hw h0) by exact Hcs.
      assert (HPcu : PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h0).
      { refine (node_pmppc_A _ h0 u HPP Hok Hpmp Hcs' Hmd Hal' HUu). }
      assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (fun s' => QQLF cs s' /\ PhaseIso imgP s0 s')).
      {
        refine (irq_obligation (Kset_of imgP curp ctxs qs) s0 (IrqPostG imgP curp ctxs qs u) _ u Hmtvm0 Hpc Hun eq_refl
                  (HKI curp ctxs qs R m0 mc0 h0 u HD Hpmp Hctx Hhi Hpc Hal' HPcu) _).
        intros t HPost HUt HI. apply runsToNonDet.runsToDone.
          assert (HPI : PhaseIso imgP s0 t)
            by exact (phiso_of imgP s0 u t (fun x Hown => proj2 HMH x Hown) (highsame_irqpost imgP curp ctxs qs R m0 mc0 h0 u t HS2 HD HPost)).
          refine (conj _ HPI). right.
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
          refine (conj _ (conj Hne (conj (Hust2 Hne) (conj HPc2 (conj (AbsRun_trans _ _ _ _ Habs HAbs) Hc0))))).
          refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                    (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
          refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
      }
      destruct HIO as [Hv Hr]. refine (conj Hv _).
      apply runsToNonDet.runsToDone. exact (conj eq_refl Hr).
  Qed.

End StepIGF.

Lemma phase_isoLF cs s : QQLF cs s -> HiNone s -> runsTo XSI s (PreM (fun s' => QQLF cs s' /\ PhaseIso imgP s s')).
Proof.
  intros [(Hg & HU & HO) | ([Hg | Hg] & HU & HO)] Hh.
  - eapply pre_weaken; [ | exact (good2L_pre_offI Hled_img imgP cs (stat2_img E_pcode_ex) ksafeHO_img s Hg HU HO)].
    intros t (H & HP). exact (conj (or_introl H) HP).
  - eapply pre_weaken; [ | exact (goodIBnL_preIF Hled_img cs (stat2_img E_pcode_ex) ksafeGOI_img s Hg HU HO)].
    intros t (H & HP). exact (conj (or_intror H) HP).
  - assert (Hn : (1 < pr_npn imgP)%nat) by (vm_compute; repeat constructor).
    eapply pre_weaken; [ | exact (goodIBL_res_preI imgP cs (stat2_img E_pcode_ex) ksafeGOI_img Hn s (GoodIBrLF_GoodIBrL _ _ _ Hg) HU HO Hh)].
    intros t (H & HP). exact (conj (or_introl H) HP).
Qed.

Definition IsoNextQF (cs : CS) (s : MPrivMachine) : Prop :=
  runsTo XSI s (PreM (fun s' => QQLF cs s' /\ PhaseIso imgP s s')).

(** Un état [QQLF] sans octet de RAM au-dessus de 0x8000, dont toute phase respecte [PhaseIso]. *)
Definition QQIF (cs : CS) (s : MPrivMachine) : Prop := QQLF cs s /\ HiNone s /\ IsoNextQF cs s.

Lemma qqiF_of cs s : QQLF cs s -> HiNone s -> QQIF cs s.
Proof. intros Hq Hh. exact (conj Hq (conj Hh (phase_isoLF cs s Hq Hh))). Qed.

Definition SysInvQIF (s : MPrivMachine) : Prop := runsTo XSI s (QQIF cs_img).

Lemma phase_qqiF s : HiNone s -> runsTo XSI s (PreM (fun s' => QQLF cs_img s' /\ PhaseIso imgP s s')) ->
  runsTo XSI s (PreM (QQIF cs_img)).
Proof.
  intros Hh H. eapply pre_weaken; [ | exact H].
  intros t (H1 & H2). exact (qqiF_of _ t H1 (hinone_phase s t Hh H2)).
Qed.

Theorem sysinvQIF_step s : SysInvQIF s -> XSI s SysInvQIF.
Proof.
  intros H. destruct H as [Hq | mid Hs Hmid].
  - destruct Hq as (Hq & Hh & HI). pose proof (QQL_user _ s (QQLF_QQL _ s Hq)) as Hm.
    destruct HI as [HP | mid Hs Hmid].
    + exfalso. destruct HP as [Hm' _]. rewrite Hm in Hm'. discriminate Hm'.
    + refine (XSI_weaken s mid _ Hs _). intros t Ht.
      apply pre_done. eapply pre_weaken; [ | exact (Hmid t Ht)].
      intros s' (H1 & H2). exact (qqiF_of _ s' H1 (hinone_phase s s' Hh H2)).
  - exact (XSI_weaken s mid _ Hs Hmid).
Qed.

Lemma sysinvQIF_armedAr s : Good2LAr cs_img imgP s -> Unch img_mem xs_img2 s -> HiNone s -> SysInvQIF s.
Proof.
  intros Hg HU Hh.
  apply pre_done. apply phase_qqiF; [exact Hh|].
  exact (good2L_pre_armedArIF Hled_img cs_img (stat2_img E_pcode_ex) ksafeHO_img ksafeGI_img s Hg HU Hh).
Qed.

Theorem boot_sysinvQIF (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (boot_regs regs h) img_mem xs_img2 nil (hboot h) s0 -> SysInvQIF s0.
Proof.
  intros Hok Hregs s0 Hs0. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  assert (HU : Unch img_mem xs_img2 s0).
  { destruct Hs0 as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. rewrite Hm, Hx. split; [intros x Hx'; exact Hx' | intros x _; reflexivity]. }
  refine (sysinvQIF_armedAr s0 _ HU (hinone_StRet _ _ _ _ _ Hs0)).
  refine (boot_good2LAr imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl _ Hok DB Hhi _ _ ctxs_img_cfginj s0 Hs0).
  - vm_compute. reflexivity.
  - exact ctxs_img_all.
  - exact ctxs_img_cfg0.
Qed.

(** Du reset : [MieR] est la seule hypothèse sur les CSR hors [hw_okM] (le reset de Kami la vérifie). *)
Theorem sysinvQIF_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> MieR (of_hw h) Machine -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> SysInvQIF s.
Proof.
  intros Hok Hmie Hregs s Hs.
  assert (HRT : RTs (St (Wd 0) regs img_mem xs_img2 nil h) SysInvQIF).
  { apply (boot_RT (Hw := eq_refl) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub
             ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    intros s0 Hs0. apply RT_done. exact (boot_sysinvQIF h regs Hok Hregs s0 Hs0). }
  assert (HU : Unch img_mem xs_img2 s).
  { destruct Hs as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. rewrite Hm, Hx. split; [intros x Hx'; exact Hx' | intros x _; reflexivity]. }
  assert (HM : MieInv s).
  { destruct Hs as (_ & m & mc & -> & _). exact Hmie. }
  refine (RT_XSI s SysInvQIF (QQIF cs_img) (HRT s Hs) HU HM _).
  intros t Ht _ _. exact Ht.
Qed.


Definition HInvQIF (s : MPrivMachine) : Prop := exists s0, XLeM s0 s /\ SysInvQIF s0.

Theorem hinvQIF_step (s : MPrivMachine) : HInvQIF s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvQIF.
Proof.
  intros (s0 & Hl & HS) b.
  pose proof (sysinvQIF_step s0 HS b) as H0.
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.



Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

Theorem hinvQIF_reset : HInvQIF kreset.
Proof.
  exists s_shadow. split.
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - refine (sysinvQIF_reset h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) mie_reset regs_init_kami s_shadow _).
    split; [ exact (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) | ].
    eexists _, _. split; [ reflexivity | ].
    cbn [getMachine withXAddrs m_reset RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs RiscvMachine.getLog].
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj riscvMemInit_img (conj eq_refl eq_refl))))).
Qed.

(** ** Le théorème : le processeur pipeliné, depuis la mise sous tension, avec interruptions armées *)
Theorem hw_system_Q_isoF :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 14 16 Hi1Q Hi2Q img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvQIF s /\ KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb.
  exact (p4mm_priv_sound 14 16 Hi1Q Hi2Q Hm1Q Hm2Q Hm3Q img_vec KCompile.localsL32_ok KCompile.mem32_ok
           HInvQIF hinvQIF_reset (fun s Hs b => hinvQIF_step s Hs b) t mFinal Hb).
Qed.


Print Assumptions hw_system_Q_isoF.
