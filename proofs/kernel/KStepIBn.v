(** * Interruptions, phase 2, lot L4 : le pas d'un état [GoodIBn] (processus courant [<> p0]), interruptions désarmées.

    [goodIBn_step_off] : d'un état [GoodIBn imgP] (le processus courant n'est pas [p0], qui reste interrompu en [u]),
    de mémoire image [img_mem] et d'adresses exécutables [xs_img2] ([Unch]), interruptions désarmées ([IrqOffI]), toute
    exécution du pas permissif [XSI] atteint un état de même nature : [GoodIBn imgP] (le processus suivant n'est pas
    [p0]) ou [GoodIBr imgP] (le cycle du noyau ramène [p0] : corps établi et [ResumeRelB] par [KResumeB.resumeB_of_cycle]).

    Preuve : la phase utilisateur est [user_ut] (arrivée [TrapAny /\ TrapRam]) conduite jusqu'au trap par
    [UT_XSI_TAUP] (aucune interruption ne peut être prise, [IrqOffI_not_taken]) ; le noyau, sûr avec [CtxAllI]
    ([KSafeGOI]), rend [CycPostI] ; [goodIBn_after_cycle] en tire le nouveau corps : [CfgInj] par [W0Same], les
    emplacements de [p0] conservés, la clause mémoire de [PendingB] par [pendingB_mem_step] (KFrameL4c), les clauses
    sur [u] ne dépendant ni du contexte ni de la mémoire courante. *)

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

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Les registres sauvegardés tiennent dans un contexte de 36 emplacements. *)
Lemma save_regs_lt r : In r save_regs -> (Z.to_nat r < 36)%nat.
Proof.
  unfold save_regs. simpl. intros H.
  repeat match goal with
    | H : _ \/ _ |- _ => destruct H as [<- | H]
    | H : False |- _ => destruct H
  end; vm_compute; lia.
Qed.

(** L'ensemble des octets du noyau et des programmes est protégé des rangements de la PMP de [h0]. *)
Lemma prot_Dyn (P : Params) curp ctxs qs R m0 mc0 h0 :
  Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> HprotC (Kset_of P curp ctxs qs) (of_hw h0).
Proof.
  intros HS2 HD.
  destruct HS2 as (HS & Hlo & HR00).
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
  destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                  & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
  destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
  exact (prot_of_range (Hw := eq_refl) (of_hw h0) lo _ Hwr (Hklt curp ctxs qs Hl1 Hl2 Hinv)).
Qed.

Lemma Dyn_hwok (P : Params) curp ctxs qs R m0 mc0 h0 : Dyn P curp ctxs qs R m0 mc0 h0 -> @hw_ok 32 h0.
Proof.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Dyn]. intros (_ & _ & _ & _ & H & _). exact (proj1 H).
Qed.

Section StepIBn.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** L'état d'arrivée du cycle du noyau est [GoodIBn] (processus suivant [<> p0]) ou [GoodIBr] (il ramène [p0]). *)
  Lemma goodIBn_after_cycle p0 curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0 (t sf u : MPrivMachine) cs0 hu :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) ->
    (p0 < pr_npn imgP)%nat -> CfgInj (pr_npn imgP) ctxs -> PendingB p0 ctxs m0 u cs0 hu -> W2N curp <> p0 ->
    CsrKeep (of_hw hu) (of_hw h0) -> r_meie (of_hw h0) = 0 ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI imgP p0 curp ctxs qs (Mm t) sf ->
    CsrKeepN (of_hw h0) (mpcsrs sf) -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp sf ->
    GoodIBn imgP sf \/ GoodIBr imgP sf.
  Proof.
    intros HS2 HD Hhi Hp0 Hcfg Hpend Hne HCK0 Hmeie0 HT HC HCKN HX2.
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
      exact (conj HIB (conj Heq (resumeB_of_cycle imgP p0 curp curp' ctxs' qs' R' m mc h2 u cs0 hu HD' Hp0 Heq Hcur' HPend' HCK' Hpc' Hnpc' Hregs' HX2))).
    - left. exists p0, curp', ctxs', qs', R', m, mc, h2, u, cs0, hu.
      exact (conj HIB (conj Hne' (conj (Hust' Hne') (HPc' Hne')))).
  Qed.

  Theorem goodIBn_step_off : Stat2 imgP -> KSafeGOI imgP ->
    forall s, GoodIBn imgP s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (fun s' => (GoodIBn imgP s' \/ GoodIBr imgP s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s').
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
End StepIBn.

Print Assumptions goodIBn_step_off.
