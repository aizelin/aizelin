(** * Interruptions, phase 2, (c1) étape 3 : l'isolation mémoire de chaque phase, interruptions comprises.

    [PhaseIso imgP s s'] ([KIsoMem]) : [s'] ne diffère de [s] au-dessus de [pr_lo] que dans la pile du processus de [s].
    - [QQI cs s] : [QQL cs s], [HiNone s] ([KMemHi]) et [IsoNextQ] (toute exécution depuis [s] atteint un état [QQL cs]
      avec [PhaseIso]) ;
    - [phase_isoL] : les cinq théorèmes de phase de [KStepIF], avec [PhaseIso] en plus ;
    - [sysinvQI_step], [sysinvQI_reset], [HInvQI], [hinvQI_step], [hinvQI_reset], [hw_system_Q_iso]. *)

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
Require Import KOwnHi KStepIF KIsoMem KMemHi KHiNone KFrameL4 KSafeO KSafeGI KSafeGOI KNodeInvL KStepIAA KUserPC KIrqPhase KStepID.

Require Import KStepIGH KNodeInv KNodeInvA KUserAl KLogU KMemU KXsProg KHwInvI KStepIA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB.
Require Import processor.KernelUserNI processor.KernelUSysR.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).


Section GenI.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapSite := (@site UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).
  Local Notation mem32 := (@Interface.map.rep (bits 32) Init.Byte.byte KCompile.mem32).

  Lemma frames_highsame (P : Params) curp ctxs qs R m mc h (tm mf : mem32) :
    Stat2 P -> Dyn P curp ctxs qs R m mc h ->
    (forall x, ~ KFoot P curp ctxs qs x -> map.get tm x <> None -> map.get mf x = map.get tm x) ->
    (forall x : word,
       (forall curp2 ctxs2 qs2, length ctxs2 = (36 * pr_npn P)%nat -> length qs2 = pr_nen P ->
          (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) -> ~ KFoot P curp2 ctxs2 qs2 x) ->
       map.get mf x <> None -> map.get tm x <> None) ->
    forall x : word, pr_lo P <= Zmod.unsigned x -> map.get mf x = map.get tm x.
  Proof.
    intros HS2 HD H1 H2.
    refine (highsame_of_frame (pr_lo P) mf tm _ _).
    - intros x Hx Hn. apply H1; [|exact Hn]. intros HK.
      pose proof (kfoot_lt P curp ctxs qs R m mc h x HS2 HD HK). lia.
    - intros x Hx Hn. apply (H2 x); [|exact Hn].
      intros c2 x2 q2 Hl1 Hl2 Hq. exact (kfoot_hi_not P HS2 c2 x2 q2 x Hl1 Hl2 Hq Hx).
  Qed.

  Lemma highsame_cycpost (P : Params) p0 curp ctxs qs R m0 mc0 h0 (t sf : MPrivMachine) :
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> CycPostI P p0 curp ctxs qs (Mm t) sf -> HighSame P t sf.
  Proof.
    intros HS2 HD HC.
    destruct HC as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfr & Hdom & _).
    subst sf. unfold HighSame. cbn [mpbase getMachine].
    exact (frames_highsame P curp ctxs qs R m0 mc0 h0 (Mm t) (RiscvMachine.getMem m) HS2 HD Hfr Hdom).
  Qed.

  Lemma highsame_irqpost (P : Params) curp ctxs qs R m0 mc0 h0 (sl sf : MPrivMachine) :
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> IrqPostG P curp ctxs qs sl sf -> HighSame P sl sf.
  Proof.
    intros HS2 HD HC.
    destruct HC as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfr & Hdom & _).
    subst sf. unfold HighSame. cbn [mpbase getMachine].
    exact (frames_highsame P curp ctxs qs R m0 mc0 h0 (Mm sl) (RiscvMachine.getMem m) HS2 HD Hfr Hdom).
  Qed.

  Lemma phiso_of (P : Params) (s0 t s' : MPrivMachine) :
    (forall x : word, ~ OwnStH (r_pmpcfg0 (mpcsrs s0)) x -> map.get (Mm t) x = map.get (Mm s0) x) ->
    HighSame P t s' -> PhaseIso P s0 s'.
  Proof. intros H1 H2 x Hx Hown. exact (eq_trans (H2 x Hx) (H1 x Hown)). Qed.

  Lemma phiso_trapram (P : Params) (s0 t s' : MPrivMachine) h0 :
    mpcsrs s0 = of_hw h0 -> TrapRam h0 (Mm s0) (RiscvMachine.getXAddrs (getMachine (mpbase s0))) t ->
    HighSame P t s' -> PhaseIso P s0 s'.
  Proof.
    intros Hc HT Hh. refine (phiso_of P s0 t s' _ Hh). intros x Hown.
    destruct (trapram_mem_xa h0 _ _ t HT) as (_ & _ & H3 & _ & _). apply H3. rewrite Hc in Hown. exact (notOwnStH _ _ Hown).
  Qed.

  Lemma hinone_phase (s s' : MPrivMachine) : HiNone s -> PhaseIso imgP s s' -> HiNone s'.
  Proof.
    intros Hn Hp x Hx.
    assert (Hlo : pr_lo imgP <= Zmod.unsigned x) by (cbn [pr_lo imgP]; lia).
    assert (Hown : ~ OwnStH (r_pmpcfg0 (mpcsrs s)) x) by (intros [[(_ & A & B) | (_ & A & B)] | [A B]]; unfold HiRam in *; lia).
    exact (eq_trans (Hp x Hlo Hown) (Hn x Hx)).
  Qed.

  (** Une phase utilisateur sous une PMP à fenêtres confinées : l'état d'arrivée a la mémoire de départ hors de la pile. *)
  Lemma UT_rel K s0 P :
    mpmode s0 = User -> HprotC K (mpcsrs s0) -> StConf (mpcsrs s0) -> HiNone s0 -> UT s0 P ->
    UT s0 (fun t => P t /\ Rel (r_pmpcfg0 (mpcsrs s0)) (getMachine (mpbase s0)) (getMachine (mpbase t))).
  Proof.
    intros Hm HK Hnl Hh0 H0.
    assert (G : forall s, PC K s0 s -> Rel (r_pmpcfg0 (mpcsrs s0)) (getMachine (mpbase s0)) (getMachine (mpbase s)) ->
                HiNone s -> UT s P ->
                UT s (fun t => P t /\ Rel (r_pmpcfg0 (mpcsrs s0)) (getMachine (mpbase s0)) (getMachine (mpbase t)))).
    { intros s Hpc Hr Hh HUT. clear H0. revert Hpc Hr Hh. unfold UT in *.
      induction HUT as [s P HP | s P mid Hs Hmid IH]; intros Hpc Hr Hh.
      - apply runsToNonDet.runsToDone. exact (conj HP Hr).
      - refine (runsToNonDet.runsToStep UStep s _
                  (fun t => mid t /\ ((PC K s0 t /\ Rel (r_pmpcfg0 (mpcsrs s0)) (getMachine (mpbase s0)) (getMachine (mpbase t)) /\ HiNone t)
                                  \/ (mpmode t = Machine /\ Rel (r_pmpcfg0 (mpcsrs s0)) (getMachine (mpbase s0)) (getMachine (mpbase t))))) _ _).
        + destruct Hs as [Hu Hsat]. split; [exact Hu|].
          pose proof Hpc as (_ & Hcs & Hmd).
          assert (Hps : pmpsame (mpcsrs s) (mpcsrs s0)) by (rewrite Hcs; exact (pmpsame_refl _)).
          pose proof (run1_hi (mpcsrs s0) s (fun _ => mid) mid Hnl Hu Hps Hh Hsat) as H1.
          pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) s
                        (fun _ t => mid t /\ HiRel (mpcsrs s0) s t)
                        (fun t => mid t /\ Rel (r_pmpcfg0 (mpcsrs s0)) (getMachine (mpbase s)) (getMachine (mpbase t)))
                        HK (conj Hu Hcs) H1) as H2.
          eapply sat_weaken; [ | | exact H2 ].
          * intros r t ((Ht & (_ & Hrl & _)) & Hp). split; [exact Ht | left].
            exact (conj (PC_trans K _ _ _ Hpc Hp) (conj (Rel_trans _ _ _ _ Hr Hrl) (HiNone_dom _ _ (proj1 Hrl) Hh))).
          * intros t ((Ht & Hrl) & Hm' & _). split; [exact Ht | right; exact (conj Hm' (Rel_trans _ _ _ _ Hr Hrl))].
        + intros t (Ht & [(Hp & Hr' & Hh') | (Hmt & Hr')]).
          * exact (IH t Ht Hp Hr' Hh').
          * apply runsToNonDet.runsToDone. exact (conj (UT_machine t P Hmt (Hmid t Ht)) Hr').
    }
    exact (G s0 (PC_refl K s0) (Rel_refl _ _) Hh0 H0).
  Qed.

  Theorem UT_XSI_TAULHQ K mem0 xa0 s0 h0 lg (P : MPrivMachine -> Prop) Q :
    mpmode s0 = User -> mpcsrs s0 = of_hw h0 -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 ->
    NoMMIO (of_hw h0) -> StConf (of_hw h0) -> HiNone s0 ->
    UT s0 P ->
    (forall t, P t -> BC K (getMachine (mpbase s0)) (getMachine (mpbase t)) -> Unch mem0 xa0 t ->
       mpmode t = Machine /\ TrapAny lg h0 t) ->
    (forall sl t, PC K s0 sl -> TrapState h0 sl t -> TrapAny lg h0 t -> P t -> Unch mem0 xa0 t -> runsTo XSI t Q) ->
    (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u -> LogSame s0 u -> MemLo s0 u ->
       MemHi s0 u -> HiNone u -> irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
    runsTo XSI s0 Q.
  Proof.
    intros Hm Hcs HK HU0 HN0 HA0 Hnm Hnl Hh0 HUT HP Hc Hi.
    pose proof (UT_BCU K mem0 xa0 s0 _ Hm HK HU0 HUT) as HUT'.
    refine (UT_XSI_PCNALH K mem0 xa0 s0 _ Q Hm HK HU0 HN0 HA0 (eq_ind_r NoMMIO Hnm Hcs) (eq_ind_r StConf Hnl Hcs) Hh0 HUT' _ _).
    - intros t (Ht & Hbc & Hun). destruct (HP t Ht Hbc Hun) as (_ & HT).
      destruct (TrapAnyG_PC K lg h0 s0 t Hcs Hm HT Hbc) as (sl & Hpc & HTS & HT').
      exact (Hc sl t Hpc HTS HT' Ht Hun).
    - intros u b HUu Hpc Hun Hnn Hal Hl Hlo Hhi Hhn Ht.
      refine (Hi u b _ Hpc Hun Hnn Hal Hl Hlo Hhi Hhn Ht).
      unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|].
      intros t (Ht0 & _). exact Ht0.
  Qed.

End GenI.

Section StepIG.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).


  Theorem good2L_pre_offI (P : Params) (cs : CS) : Stat2 P -> KSafeHO P ->
    forall s, Good2L P cs s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (PreM ((fun s' => (Good2L P cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso P s s'))).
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
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu s0 _).
      refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hu) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    pose proof (prot_of_range (Hw := eq_refl) (of_hw h0) lo _ Hwr (Hklt curp ctxs qs Hl1 Hl2 Hinv)) as Hprot.
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
    - intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (HKS curp ctxs qs R m0 mc0 h0 sl _ t HD0 Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & Hoff & Hhs) HUt' _.
      apply runsToNonDet.runsToDone.
      exact (conj (conj (Good2L_comp _ _ _ _ Hg Habs) (conj HUt' Hoff)) (phiso_trapram _ s0 t t' h0 eq_refl (proj2 HPt) Hhs)).
    - intros u b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.

  Theorem goodIBL_res_preI (P : Params) (cs : CS) : Stat2 P -> KSafeGOI P -> (1 < pr_npn P)%nat ->
    forall s, GoodIBrL P cs s -> Unch img_mem xs_img2 s -> IrqOffI s -> HiNone s ->
      runsTo XSI s (PreM ((fun s' => (Good2L P cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso P s s'))).
  Proof.
    intros HS2 HKS Hn s Hg HU HO Hhn.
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
    pose proof (UT_rel _ r _ eq_refl Hprot (StConf_of_hw h0 Hpmp) Hhn HUT) as HUTr.
    refine (UT_XSI_TAUQ _ img_mem xs_img2 r h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUTr _ _ _).
    - intros t ((t1' & (t1 & (Hm1 & HTA1) & HMR) & HRel) & HRl) Hbc Hun.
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
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (HKS p0 curp ctxs qs R m0 mc0 h0 sl _ t Hp0 HD0 Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & _ & Hoff & _ & _) HUt' _.
      apply runsToNonDet.runsToDone.
      exact (conj (conj (Good2L_of_CycPostI _ cs p0 curp ctxs qs _ _ Hn Hp0 Hcurp Habs Hg) (conj HUt' Hoff))
                  (phiso_of _ _ t _ (fun x Hown => proj2 (proj2 HPt) x Hown) (highsame_cycpost _ p0 curp ctxs qs R m0 mc0 h0 t _ HS2c HD0 Hg))).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.

  Theorem goodIBnL_preI (cs : CS) : Stat2 imgP -> KSafeGOI imgP ->
    forall s, GoodIBnL imgP cs s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (PreM ((fun s' => ((GoodIBnL imgP cs s' \/ GoodIBrL imgP cs s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s'))).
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
      exact (conj (conj (goodIBnL_after_cycle cs p0 curp ctxs qs R m0 mc0 h0 t t' u cs0 hu HS2 HD Hhi Hp0 Hcfg Hpend Hne HCKb Hmeie (proj2 HPt) HC HCKN HX2 Habs)
                  (conj HUt' Hoff)) (phiso_trapram imgP s0 t t' h0 eq_refl (proj2 HPt) (highsame_cycpost imgP p0 curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC))).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.

  Theorem good2L_pre_armedI (cs : CS) : Stat2 imgP -> KSafeHO imgP -> KSafeGI imgP ->
    forall s, Good2L imgP cs s -> Unch img_mem xs_img2 s -> ArmedS s -> HiNone s ->
      runsTo XSI s (PreM (fun s' => QQL cs s' /\ PhaseIso imgP s s')).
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
      assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (fun s' => QQL cs s' /\ PhaseIso imgP s0 s')).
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
          refine (conj _ (conj Hne (conj (Hust2 Hne) (conj HPc2 (AbsRun_trans _ _ _ _ Habs HAbs))))).
          refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                    (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
          refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
      }
      destruct HIO as [Hv Hr]. refine (conj Hv _).
      apply runsToNonDet.runsToDone. exact (conj eq_refl Hr).
  Qed.

  Theorem good2L_pre_armedArI (cs : CS) : Stat2 imgP -> KSafeHO imgP -> KSafeGI imgP ->
    forall s, Good2LAr cs imgP s -> Unch img_mem xs_img2 s -> HiNone s ->
      runsTo XSI s (PreM (fun s' => QQL cs s' /\ PhaseIso imgP s s')).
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
      assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (fun s' => QQL cs s' /\ PhaseIso imgP s0 s')).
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
          refine (conj _ (conj Hne (conj (Hust2 Hne) (conj HPc2 (AbsRun_trans _ _ _ _ Habs HAbs))))).
          refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                    (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
          refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
      }
      destruct HIO as [Hv Hr]. refine (conj Hv _).
      apply runsToNonDet.runsToDone. exact (conj eq_refl Hr).
  Qed.

End StepIG.

Lemma phase_isoL cs s : QQL cs s -> HiNone s -> runsTo XSI s (PreM (fun s' => QQL cs s' /\ PhaseIso imgP s s')).
Proof.
  intros [(Hg & HU & HO) | ([Hg | Hg] & HU & HO)] Hh.
  - eapply pre_weaken; [ | exact (good2L_pre_offI Hled_img imgP cs (stat2_img E_pcode_ex) ksafeHO_img s Hg HU HO)].
    intros t (H & HP). exact (conj (or_introl H) HP).
  - eapply pre_weaken; [ | exact (goodIBnL_preI Hled_img cs (stat2_img E_pcode_ex) ksafeGOI_img s Hg HU HO)].
    intros t (H & HP). exact (conj (or_intror H) HP).
  - assert (Hn : (1 < pr_npn imgP)%nat) by (vm_compute; repeat constructor).
    eapply pre_weaken; [ | exact (goodIBL_res_preI imgP cs (stat2_img E_pcode_ex) ksafeGOI_img Hn s Hg HU HO Hh)].
    intros t (H & HP). exact (conj (or_introl H) HP).
Qed.

Definition IsoNextQ (cs : CS) (s : MPrivMachine) : Prop :=
  runsTo XSI s (PreM (fun s' => QQL cs s' /\ PhaseIso imgP s s')).

(** Un état [QQL] sans octet de RAM à partir de 0x10000, dont toute phase respecte [PhaseIso]. *)
Definition QQI (cs : CS) (s : MPrivMachine) : Prop := QQL cs s /\ HiNone s /\ IsoNextQ cs s.

Lemma qqi_of cs s : QQL cs s -> HiNone s -> QQI cs s.
Proof. intros Hq Hh. exact (conj Hq (conj Hh (phase_isoL cs s Hq Hh))). Qed.

Definition SysInvQI (s : MPrivMachine) : Prop := runsTo XSI s (QQI cs_img).

Lemma phase_qqi s : HiNone s -> runsTo XSI s (PreM (fun s' => QQL cs_img s' /\ PhaseIso imgP s s')) ->
  runsTo XSI s (PreM (QQI cs_img)).
Proof.
  intros Hh H. eapply pre_weaken; [ | exact H].
  intros t (H1 & H2). exact (qqi_of _ t H1 (hinone_phase s t Hh H2)).
Qed.

Theorem sysinvQI_step s : SysInvQI s -> XSI s SysInvQI.
Proof.
  intros H. destruct H as [Hq | mid Hs Hmid].
  - destruct Hq as (Hq & Hh & HI). pose proof (QQL_user _ s Hq) as Hm.
    destruct HI as [HP | mid Hs Hmid].
    + exfalso. destruct HP as [Hm' _]. rewrite Hm in Hm'. discriminate Hm'.
    + refine (XSI_weaken s mid _ Hs _). intros t Ht.
      apply pre_done. eapply pre_weaken; [ | exact (Hmid t Ht)].
      intros s' (H1 & H2). exact (qqi_of _ s' H1 (hinone_phase s s' Hh H2)).
  - exact (XSI_weaken s mid _ Hs Hmid).
Qed.

Lemma sysinvQI_armedAr s : Good2LAr cs_img imgP s -> Unch img_mem xs_img2 s -> HiNone s -> SysInvQI s.
Proof.
  intros Hg HU Hh.
  apply pre_done. apply phase_qqi; [exact Hh|].
  exact (good2L_pre_armedArI Hled_img cs_img (stat2_img E_pcode_ex) ksafeHO_img ksafeGI_img s Hg HU Hh).
Qed.

Theorem boot_sysinvQI (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (boot_regs regs h) img_mem xs_img2 nil (hboot h) s0 -> SysInvQI s0.
Proof.
  intros Hok Hregs s0 Hs0. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  assert (HU : Unch img_mem xs_img2 s0).
  { destruct Hs0 as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. rewrite Hm, Hx. split; [intros x Hx'; exact Hx' | intros x _; reflexivity]. }
  refine (sysinvQI_armedAr s0 _ HU (hinone_StRet _ _ _ _ _ Hs0)).
  refine (boot_good2LAr imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl _ Hok DB Hhi _ _ ctxs_img_cfginj s0 Hs0).
  - vm_compute. reflexivity.
  - exact ctxs_img_all.
  - exact ctxs_img_cfg0.
Qed.

(** Du reset : [MieR] est la seule hypothèse sur les CSR hors [hw_okM] (le reset de Kami la vérifie). *)
Theorem sysinvQI_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> MieR (of_hw h) Machine -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> SysInvQI s.
Proof.
  intros Hok Hmie Hregs s Hs.
  assert (HRT : RTs (St (Wd 0) regs img_mem xs_img2 nil h) SysInvQI).
  { apply (boot_RT (Hw := eq_refl) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub
             ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    intros s0 Hs0. apply RT_done. exact (boot_sysinvQI h regs Hok Hregs s0 Hs0). }
  assert (HU : Unch img_mem xs_img2 s).
  { destruct Hs as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. rewrite Hm, Hx. split; [intros x Hx'; exact Hx' | intros x _; reflexivity]. }
  assert (HM : MieInv s).
  { destruct Hs as (_ & m & mc & -> & _). exact Hmie. }
  refine (RT_XSI s SysInvQI (QQI cs_img) (HRT s Hs) HU HM _).
  intros t Ht _ _. exact Ht.
Qed.


Definition HInvQI (s : MPrivMachine) : Prop := exists s0, XLeM s0 s /\ SysInvQI s0.

Theorem hinvQI_step (s : MPrivMachine) : HInvQI s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvQI.
Proof.
  intros (s0 & Hl & HS) b.
  pose proof (sysinvQI_step s0 HS b) as H0.
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.



Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

Theorem hinvQI_reset : HInvQI kreset.
Proof.
  exists s_shadow. split.
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - refine (sysinvQI_reset h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) mie_reset regs_init_kami s_shadow _).
    split; [ exact (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) | ].
    eexists _, _. split; [ reflexivity | ].
    cbn [getMachine withXAddrs m_reset RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs RiscvMachine.getLog].
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj riscvMemInit_img (conj eq_refl eq_refl))))).
Qed.

(** ** Le théorème : le processeur pipeliné, depuis la mise sous tension, avec interruptions armées *)
Theorem hw_system_Q_iso :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 14 16 Hi1Q Hi2Q img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvQI s /\ KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb.
  exact (p4mm_priv_sound 14 16 Hi1Q Hi2Q Hm1Q Hm2Q Hm3Q img_vec KCompile.localsL32_ok KCompile.mem32_ok
           HInvQI hinvQI_reset (fun s Hs b => hinvQI_step s Hs b) t mFinal Hb).
Qed.


Print Assumptions hw_system_Q_iso.
