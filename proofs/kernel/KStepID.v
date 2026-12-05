(** * Interruptions, phase 2, (d) : l'invariant système avec interruptions [SysInvQ] et son pas.

    Un [runsTo XSI s Q] dont [s in Q] est déjà « fini » : il ne fournit aucun premier pas, or l'invariant matériel en
    exige un depuis tout état de début de phase.  On coupe donc chaque phase en sa partie utilisateur, qui s'arrête en
    mode M ([PreM Q t] : [t] est en mode M et mène à [Q]), et sa partie noyau.  [good2_pre_off], [goodIB_res_pre],
    [goodIBn_pre] et [good2_pre_armed] sont les [good2_step_off], [goodIB_res_step_off], [goodIBn_step_off] et
    [good2_step_armed] avec cette postcondition (mêmes preuves : le but de chaque continuation est enveloppé par
    [runsToDone]).  [SysInvQ s] : toute exécution depuis [s] atteint un état de début de phase [QQ] (interruptions
    désarmées, [Unch]) ; [sysinvQ_step] et [hinvQ_step] en sont le pas permissif et le pas du processeur. *)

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
Require Import KStepIB KStepIC KSiteExtImg KHwInv.
Require Import processor.KernelXLe.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Definition PreM (Q : MPrivMachine -> Prop) (t : MPrivMachine) : Prop := mpmode t = Machine /\ runsTo XSI t Q.

Section StepID.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem good2_pre_off (P : Params) : Stat2 P -> KSafeGO P ->
    forall s, Good2 P s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (PreM ((fun s' => Good2 P s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s'))).
  Proof.
    intros HS2 HKS s Hg HU HO.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpcc).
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
      apply runsToNonDet.runsToDone. exact (conj (Good2L_Good2 _ _ t' Hg) (conj HUt' Hoff)).
    - intros u b Hpc Hun Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.

  Theorem goodIB_res_pre (P : Params) : Stat2 P -> KSafeGOI P -> (1 < pr_npn P)%nat ->
    forall s, GoodIBr P s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (PreM ((fun s' => Good2 P s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s'))).
  Proof.
    intros HS2 HKS Hn s Hg HU HO.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hcurp & Hres).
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
      exact (conj (Good2_of_CycPostI _ p0 curp ctxs qs _ _ Hn Hp0 Hcurp Hg) (conj HUt' Hoff)).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.

  Theorem goodIBn_pre : Stat2 imgP -> KSafeGOI imgP ->
    forall s, GoodIBn imgP s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (PreM ((fun s' => (GoodIBn imgP s' \/ GoodIBr imgP s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s'))).
  Proof.
    intros HS2 HKS s Hg HU HO.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hne & Hust & Hpcc).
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
      exact (conj (goodIBn_after_cycle p0 curp ctxs qs R m0 mc0 h0 t t' u cs0 hu HS2 HD Hhi Hp0 Hcfg Hpend Hne HCKb Hmeie (proj2 HPt) HC HCKN HX2)
                  (conj HUt' Hoff)).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.

  Theorem good2_pre_armed : Stat2 imgP -> KSafeGO imgP -> KSafeGI imgP ->
    forall s, Good2 imgP s -> Unch img_mem xs_img2 s -> ArmedS s ->
      runsTo XSI s (PreM ((fun s' => GoodOffC s' \/ GoodIO s'))).
  Proof.
    intros HS2 HKO HKI s Hg HU Harm.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc).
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
      apply runsToNonDet.runsToDone. left. exact (conj (Good2L_Good2 _ _ t' Hg) (conj HUt' Hoff)).
    - intros u b HUu Hpc Hun Hnn' Hal' Hl Hlo Ht.
      pose proof Hpc as (Hbc & Hcs & Hmd).
      assert (Hcs' : mpcsrs u = of_hw h0) by exact Hcs.
      assert (HPcu : PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h0).
      { refine (node_pmppc_A _ h0 u HPP Hok Hpmp Hcs' Hmd Hal' HUu). }
      assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (fun s' => GoodOffC s' \/ GoodIO s')).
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
          refine (conj _ (conj Hne (conj (Hust2 Hne) HPc2))).
          refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                    (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
          refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
      }
      destruct HIO as [Hv Hr]. refine (conj Hv _).
      apply runsToNonDet.runsToDone. exact (conj eq_refl Hr).
  Qed.
End StepID.

Definition QQ (s : MPrivMachine) : Prop := GoodOffC s \/ GoodIO s.

Definition SysInvQ (s : MPrivMachine) : Prop := runsTo XSI s QQ.

Lemma QQ_user s : QQ s -> mpmode s = User.
Proof.
  intros [(Hg & _) | (Hg & _)].
  - exact (Good2_user s Hg).
  - destruct Hg as [Hg | Hg].
    + destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & _).
      destruct Hbody as (Hs & _). rewrite Hs. reflexivity.
    + destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & _).
      destruct Hbody as (Hs & _). rewrite Hs. reflexivity.
Qed.

Lemma pre_weaken (Q Q' : MPrivMachine -> Prop) s :
  (forall t, Q t -> Q' t) -> runsTo XSI s (PreM Q) -> runsTo XSI s (PreM Q').
Proof.
  intros Hw H. eapply runsToNonDet.runsTo_weaken; [exact H|].
  intros t (Hm & Hr). split; [exact Hm|]. eapply runsToNonDet.runsTo_weaken; [exact Hr|]. exact Hw.
Qed.

Lemma phase_pre s : QQ s -> runsTo XSI s (PreM QQ).
Proof.
  intros [(Hg & HU & HO) | (Hg & HU & HO)].
  - eapply pre_weaken; [ | exact (good2_pre_off Hled_img imgP (stat2_img E_pcode_ex) ksafeGO_img s Hg HU HO)].
    intros t H. left. exact H.
  - destruct Hg as [Hg | Hg].
    + eapply pre_weaken; [ | exact (goodIBn_pre Hled_img (stat2_img E_pcode_ex) ksafeGOI_img s Hg HU HO)].
      intros t H. right. exact H.
    + assert (Hn : (1 < pr_npn imgP)%nat) by (vm_compute; repeat constructor).
      eapply pre_weaken; [ | exact (goodIB_res_pre imgP (stat2_img E_pcode_ex) ksafeGOI_img Hn s Hg HU HO)].
      intros t H. left. exact H.
Qed.

Lemma phase_pre_armed s : Good2 imgP s -> Unch img_mem xs_img2 s -> ArmedS s -> runsTo XSI s (PreM QQ).
Proof.
  intros Hg HU Ha.
  eapply pre_weaken; [ | exact (good2_pre_armed Hled_img (stat2_img E_pcode_ex) ksafeGO_img ksafeGI_img s Hg HU Ha)].
  intros t H. exact H.
Qed.

Lemma XSI_weaken s (mid P : MPrivMachine -> Prop) :
  XSI s mid -> (forall t, mid t -> P t) -> XSI s P.
Proof.
  intros H Hw b. destruct (H b) as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv Hp]. exact (conj Hv (Hw _ Hp)).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t Ht; exact (Hw _ Ht) | intros t Ht; exact (Hw _ Ht) ].
Qed.

Lemma pre_done s Q : runsTo XSI s (PreM Q) -> runsTo XSI s Q.
Proof.
  intros H. eapply runsToNonDet.runsTo_trans; [exact H|]. intros t (_ & Hr). exact Hr.
Qed.

(** Le premier état utilisateur, interruptions armées, vérifie l'invariant. *)
Theorem sysinvQ_armed s : Good2 imgP s -> Unch img_mem xs_img2 s -> ArmedS s -> SysInvQ s.
Proof. intros Hg HU Ha. exact (pre_done _ _ (phase_pre_armed s Hg HU Ha)). Qed.

(** L'invariant est conservé par tout pas permissif. *)
Theorem sysinvQ_step s : SysInvQ s -> XSI s SysInvQ.
Proof.
  intros H. destruct H as [Hq | mid Hs Hmid].
  - pose proof (phase_pre s Hq) as HP. pose proof (QQ_user s Hq) as Hm.
    destruct HP as [HP | mid Hs Hmid].
    + exfalso. destruct HP as [Hm' _]. rewrite Hm in Hm'. discriminate Hm'.
    + refine (XSI_weaken s mid _ Hs _). intros t Ht. exact (pre_done _ _ (Hmid t Ht)).
  - exact (XSI_weaken s mid _ Hs Hmid).
Qed.

Definition HInvQ (s : MPrivMachine) : Prop := exists s0, XLeM s0 s /\ SysInvQ s0.

Theorem hinvQ_step (s : MPrivMachine) : HInvQ s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvQ.
Proof.
  intros (s0 & Hl & HS) b.
  pose proof (sysinvQ_step s0 HS b) as H0.
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.

Print Assumptions sysinvQ_armed.
Print Assumptions sysinvQ_step.
Print Assumptions hinvQ_step.
