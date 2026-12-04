(** * Interruptions, phase 2, lot L2 : la reprise de [p0] dans le pas permissif, interruptions désarmées.

    [goodIB_res_step_off] : d'un état de reprise de [p0] ([GoodIBr]), de mémoire image [img_mem] et d'adresses
    exécutables [xs_img2] ([Unch]), interruptions désarmées ([IrqOffI]), toute exécution du pas permissif [XSI]
    atteint un bon état [Good2] de même nature.  La phase reprise s'arrête sur un trap : [ut_resumeC] transporte la
    phase restante de l'état interrompu [u] à l'état repris [r], [UT_XSI_TAUQ] la conduit jusqu'au trap en convertissant
    l'arrivée par [TrapAnyG_resume] (l'écart de journal [d] est [phase_log pc regs []], par [phase_log_app]) ; le noyau,
    sûr avec [CtxAllI] ([KSafeGOI]), ramène à un bon état ([Good2_of_CycPostI], avec au moins deux processus). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KChain6 KChain8 KChain9 KImageStat KImageEx KImageHex KImageHex2 KReset KFinalC KSafeImg
  KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive KUCon KUConImg KSafeO KStepIA.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr
  processor.KernelUSys processor.KernelUSysR processor.KernelUT processor.KernelProt processor.KernelTrip processor.KernelUProd processor.KernelUCons processor.KernelProgs.
Require Import processor.KernelUserNI.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Map.Interface.
Require Import KStepI KGood2I KSafeGOI KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB KNodeInv KUserAl KNodeInvA KXProg KSiteExt KExitCsr KFrameL4c.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Section StepIB.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).

  Theorem goodIB_res_step_off (P : Params) : Stat2 P -> KSafeGOI P -> (1 < pr_npn P)%nat ->
    forall s, GoodIBr P s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (fun s' => Good2 P s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s').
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
End StepIB.

Print Assumptions goodIB_res_step_off.
