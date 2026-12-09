(** * Lot B du portage KHw : lien abstrait et non-interférence sur l'invariant avec interruptions.

    [KHwL.hw_system_abs] et [KHwNI.hw_system_ni] reposaient sur [HInv] (interruptions désactivées, [IrqOff], faux depuis
    l'armement de [mie]).  Ici :
    - [hw_system_abs_Q] : [HInvQI] (de [KStepIG]) implique [HInvQL] (le lien abstrait vers [cs_img] : [QQI] contient [QQL],
      dont chaque branche porte [AbsRun imgP cs_img _]) ; le théorème de [p4mm] depuis le reset donne les deux ;
    - [UTI], [uti_ni] : la phase utilisateur à travers les interruptions.  [UTI g P] est [UT] avec le pas permissif [XSI]
      (pour toute valeur du fil du minuteur, une interruption prise en mode U mène à [irq_entry]) : toute exécution depuis
      [g], interrompue ou non, atteint [P].  [uti_ni] généralise [KernelUserNI.ut_ni] : la corrélation [MRel] est conservée par
      [irq_entry] (l'entrée n'écrit que les CSR et le pc, ne lit ni mémoire ni registre) ;
    - [NIPhaseQ], [GoodNQ], [SysInvNQ], [HInvNQ], [hw_system_ni_Q] : comme [KHwNI], avec [QQI cs_img] au lieu de [GoodI].
    La mémoire de l'autre processus n'influe ni sur l'exécution utilisateur ni sur l'état à l'entrée d'une interruption
    (mêmes registres, pc, journal, CSR) pour toute ligne [b] du minuteur : le [b] est le même des deux côtés, l'instant de
    l'interruption est donc le même (le timer n'est pas lu depuis la mémoire). *)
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

Require Import KStepIG.
Require Import riscv.Platform.RiscvMachine.

Local Notation word := (bits 32).
Local Notation M := (free action result).
Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

(** ** Le lien abstrait *)

Lemma sysinvQI_QL s : SysInvQI s -> SysInvQL s.
Proof.
  intros H. eapply runsToNonDet.runsTo_weaken; [ exact H | ].
  intros t Ht. exact (proj1 Ht).
Qed.

Lemma hinvQI_QL s : HInvQI s -> HInvQL s.
Proof.
  intros (s0 & Hl & HS). exists s0. exact (conj Hl (sysinvQI_QL s0 HS)).
Qed.

(** Non-vacuité : l'état de reset réel satisfait l'invariant (règle [init_not_in_RL]). *)
Example hinvQI_nonvac : HInvQI kreset /\ HInvQL kreset.
Proof. exact (conj hinvQI_reset (hinvQI_QL _ hinvQI_reset)). Qed.

Theorem hw_system_abs_Q :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 14 16 Hi1Q Hi2Q img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvQI s /\ HInvQL s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb. destruct (hw_system_Q_iso t mFinal Hb) as (t' & s & H1 & H2 & H3).
  exists t', s. exact (conj H1 (conj H2 (conj (hinvQI_QL s H2) H3))).
Qed.

(** ** La phase utilisateur à travers les interruptions *)

Definition UIStep (s : MPrivMachine) (mid : MPrivMachine -> Prop) : Prop :=
  mpmode s = User /\ XSI s mid.

Definition UTI (s : MPrivMachine) (P : MPrivMachine -> Prop) : Prop :=
  runsToNonDet.runsTo UIStep s P.

Lemma irq_entry_mrel cs0 s1 s2 : MRel cs0 s1 s2 -> MRel cs0 (irq_entry s1) (irq_entry s2).
Proof.
  intros (A1 & A2 & A3 & A4 & A5).
  destruct s1 as [[b1 mc1] c1 md1], s2 as [[b2 mc2] c2 md2].
  destruct b1 as [r1 p1 n1 m1 x1 l1 t1], b2 as [r2 p2 n2 m2 x2 l2 t2].
  cbn in A1, A2, A3, A4, A5. subst c2 md2 mc2.
  destruct A5 as (E1 & E2 & E3 & E4 & E5 & E6 & E7). subst.
  unfold irq_entry, MRel. cbn.
  refine (conj eq_refl (conj eq_refl (conj _ (conj eq_refl _)))).
  - destruct A3 as (B1 & B2 & B3 & B4 & B5). cbv [pmpsame irq_final]. cbn. exact (conj B1 (conj B2 (conj B3 (conj B4 B5)))).
  - cbv [BEq]. cbn. repeat split; try reflexivity. exact E7.
Qed.

Lemma uti_ni cs0 s1 P : UTI s1 P -> forall s2, MRel cs0 s1 s2 ->
  UTI s2 (fun t2 => exists t1, P t1 /\ MRel cs0 t1 t2).
Proof.
  unfold UTI. induction 1 as [s1 P HP | s1 P mid Hs Hmid IH]; intros s2 HR.
  - apply runsToNonDet.runsToDone. exists s1. exact (conj HP HR).
  - refine (runsToNonDet.runsToStep UIStep s2 _ (fun t2 => exists t1, mid t1 /\ MRel cs0 t1 t2) _ _).
    + destruct Hs as [Hu Hx]. split.
      * rewrite <- (proj1 (proj2 HR)). exact Hu.
      * intros b. destruct (Hx b) as [Hirq Hsat]. split.
        -- intros Ht.
           assert (Ht1 : irq_taken b s1).
           { unfold irq_taken in *. rewrite (proj1 HR), (proj1 (proj2 HR)). exact Ht. }
           destruct (Hirq Ht1) as [Hv Hm]. split.
           ++ rewrite <- (proj1 HR). exact Hv.
           ++ exists (irq_entry s1). exact (conj Hm (irq_entry_mrel cs0 s1 s2 HR)).
        -- unfold sat_step in Hsat |- *.
           pose proof (sat_ni (Hw := eq_refl) cs0 _ _ (OK_run1 (Hw := eq_refl)) s1 s2 _ _ Hu HR Hsat) as H1.
           eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
           ++ intros v s' (t1 & Hm & HR1 & _). exists t1. exact (conj Hm HR1).
           ++ intros s' (t1 & Hm & HR1). exists t1. exact (conj Hm HR1).
    + intros s2' (t1 & Hm1 & HR1). exact (IH t1 Hm1 s2' HR1).
Qed.

Definition NIPhaseQ (g : MPrivMachine) : Prop :=
  exists h : HW, mpcsrs g = of_hw h /\ PmpAny h /\
    forall (m2 : @Interface.map.rep word Init.Byte.byte KCompile.mem32) (P : MPrivMachine -> Prop),
      (forall x : word, InReg (h_pmpcfg0 h) (Zmod.unsigned x) ->
         map.get (RiscvMachine.getMem (getMachine (mpbase g))) x = map.get m2 x) ->
      UTI g P -> UTI (memswap g m2) (fun t2 => exists t1, P t1 /\ MRel (of_hw h) t1 t2).

Lemma niQ_of g h : mpcsrs g = of_hw h -> PmpAny h -> NIPhaseQ g.
Proof.
  intros Hc HP. exists h. refine (conj Hc (conj HP _)). intros m2 P Hm Hut.
  refine (uti_ni (of_hw h) g P Hut (memswap g m2) _).
  destruct g as [[b mc] c md]. cbn in *. subst c.
  cbv [MRel memswap]. cbn. refine (conj eq_refl (conj eq_refl (conj (pmpsame_refl _) (conj eq_refl _)))).
  destruct b as [r p n m x l t]. cbn in *. repeat split; try reflexivity. intros y Hy. apply Hm. exact (Acc_InReg (Hw := eq_refl) h y HP Hy).
Qed.

Lemma qql_csr cs s : QQL cs s -> exists h, mpcsrs s = of_hw h /\ PmpAny h.
Proof.
  intros [(Hg & _) | ([Hg | Hg] & _)].
  - destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & _). subst s. exists h0. exact (conj eq_refl Hpmp).
  - destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & (Hs & HD & Hpmp & _) & _). subst s. exists h0. exact (conj eq_refl Hpmp).
  - destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & (Hs & HD & Hpmp & _) & _). subst s. exists h0. exact (conj eq_refl Hpmp).
Qed.

Definition GoodNQ (g : MPrivMachine) : Prop := QQI cs_img g /\ NIPhaseQ g.

Lemma goodNQ_of g : QQI cs_img g -> GoodNQ g.
Proof.
  intros H. refine (conj H _). destruct (qql_csr _ _ (proj1 H)) as (h & Hc & HP). exact (niQ_of g h Hc HP).
Qed.

Definition SysInvNQ (s : MPrivMachine) : Prop := runsTo XSI s GoodNQ.

Lemma sysinvNQ_of s : SysInvQI s -> SysInvNQ s.
Proof.
  intros H. eapply runsToNonDet.runsTo_weaken; [ exact H | ]. intros t Ht. exact (goodNQ_of t Ht).
Qed.

Definition HInvNQ (s : MPrivMachine) : Prop := exists s0, XLeM s0 s /\ SysInvNQ s0.

Example hinvNQ_nonvac : HInvNQ kreset.
Proof.
  destruct hinvQI_reset as (s0 & Hl & HS). exists s0. exact (conj Hl (sysinvNQ_of s0 HS)).
Qed.

Theorem hw_system_ni_Q :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 14 16 Hi1Q Hi2Q img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvNQ s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb. destruct (hw_system_Q_iso t mFinal Hb) as (t' & s & H1 & H2 & H3).
  exists t', s. refine (conj H1 (conj _ H3)).
  destruct H2 as (s0 & Hl & HS). exists s0. exact (conj Hl (sysinvNQ_of s0 HS)).
Qed.

Print Assumptions hw_system_abs_Q.
Print Assumptions hw_system_ni_Q.
