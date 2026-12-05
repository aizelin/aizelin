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
Require Import KStepIF KIsoMem KMemHi KHiNone KFrameL4 KSafeO KSafeGI KSafeGOI KNodeInvL KStepIAA KUserPC KIrqPhase KStepID.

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

  Lemma highsame_cycpost p0 curp ctxs qs R m0 mc0 h0 (t sf : MPrivMachine) :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> CycPostI imgP p0 curp ctxs qs (Mm t) sf -> HighSame imgP t sf.
  Proof.
    intros HS2 HD HC.
    destruct HC as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfr & Hdom & _).
    subst sf. unfold HighSame. cbn [mpbase getMachine].
    exact (frames_highsame imgP curp ctxs qs R m0 mc0 h0 (Mm t) (RiscvMachine.getMem m) HS2 HD Hfr Hdom).
  Qed.

  Lemma highsame_irqpost curp ctxs qs R m0 mc0 h0 (sl sf : MPrivMachine) :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> IrqPostG imgP curp ctxs qs sl sf -> HighSame imgP sl sf.
  Proof.
    intros HS2 HD HC.
    destruct HC as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfr & Hdom & _).
    subst sf. unfold HighSame. cbn [mpbase getMachine].
    exact (frames_highsame imgP curp ctxs qs R m0 mc0 h0 (Mm sl) (RiscvMachine.getMem m) HS2 HD Hfr Hdom).
  Qed.

  Lemma phiso_of (s0 t s' : MPrivMachine) :
    (forall x : word, ~ OwnSt (r_pmpcfg0 (mpcsrs s0)) x -> map.get (Mm t) x = map.get (Mm s0) x) ->
    HighSame imgP t s' -> PhaseIso imgP s0 s'.
  Proof. intros H1 H2 x Hx Hown. exact (eq_trans (H2 x Hx) (H1 x Hown)). Qed.

  Lemma hinone_phase (s s' : MPrivMachine) : HiNone s -> PhaseIso imgP s s' -> HiNone s'.
  Proof.
    intros Hn Hp x Hx.
    assert (Hlo : pr_lo imgP <= Zmod.unsigned x) by (cbn [pr_lo imgP]; lia).
    assert (Hown : ~ OwnSt (r_pmpcfg0 (mpcsrs s)) x) by (intros [(_ & A & B) | (_ & A & B)]; lia).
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
