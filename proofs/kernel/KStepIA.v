(** * Interruptions, phase 2, lot L2 : briques du pas de phase dans le pas permissif (cas sans interruption).

    - [IrqOffI s] : [mtie = msie = 0] (interruptions désactivées) ; alors [irq_taken] est faux ([IrqOffI_not_taken]).
    - [MieInv_trap] : l'état d'arrivée d'un trap synchrone vérifie [MieInv] ([trap_hw_i] : [MIE] = 0, [MPP] = U).
    - [ExitP_off] : le bon état qui sort du noyau ([ExitP], donc [mret_hw] d'un état passé par [hclr], le
      [csrw mie, zero] du tremplin) vérifie [IrqOffI] : le noyau désarme les interruptions au premier trap.
    - [UT_BCU] : [UT_BC] avec en plus [Unch] à l'état d'arrivée ([sat_unch] sur [run1_upc]).
    - [UT_XSI_TAU] : [KIrqDrive.UT_XSI_TA] pour un [UCon] quelconque ([TrapAnyG]), avec [Unch] à l'arrivée. *)

Require Import Coq.Lists.List.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive.
Require Import KChain6 KChain8 KUCon.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr
  processor.KernelUSys processor.KernelTramp processor.KernelTrip processor.KernelRoundtrip processor.KernelPmpSnip.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Import ListNotations.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Interruptions désarmées : ni [mtie] ni [msie]. *)
Definition IrqOffI (s : MPrivMachine) : Prop := r_mtie (mpcsrs s) = 0 /\ r_msie (mpcsrs s) = 0.

Lemma IrqOffI_not_taken b s : IrqOffI s -> ~ irq_taken b s.
Proof.
  intros (H1 & H2) Ht. unfold irq_taken, irq_takenR in Ht. destruct Ht as (Hp & _).
  unfold irq_pend in Hp. rewrite H1, H2 in Hp. cbn in Hp. discriminate Hp.
Qed.

(** L'état d'arrivée d'un trap synchrone : [MIE] = 0 et [MPP] = U. *)
Lemma MieInv_trap h sl t : TrapState h sl t -> MieInv t.
Proof.
  intros (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _).
  rewrite Ht. cbv [MieInv MieR of_hw trap_hw_i encodePrivMode]. cbn [mpcsrs mpmode r_mie r_mpp r_mpie].
  intros _. split; [reflexivity | intros H; discriminate H].
Qed.

(** Le tremplin désarme les interruptions. *)
Lemma h_mtie_hclr (h : HW) : h_mtie (hclr h) = 0. Proof. reflexivity. Qed.
Lemma h_msie_hclr (h : HW) : h_msie (hclr h) = 0. Proof. reflexivity. Qed.

Lemma off_hh (h : HW) x y z w :
  h_mtie (hs_pmp (hs_mscratch (hs_mepc (hs_mscratch (hclr h) x) y) z) w) = 0 /\
  h_msie (hs_pmp (hs_mscratch (hs_mepc (hs_mscratch (hclr h) x) y) z) w) = 0.
Proof. split; reflexivity. Qed.

Lemma ExitFinalA_off ex ctx (h : HW) b' sf : ExitFinalA ex ctx (hclr h) b' sf -> IrqOffI sf.
Proof.
  intros (rr & hh & z1 & z2 & z3 & HSt & _ & _ & _ & _ & Hhh & _).
  destruct HSt as (_ & ms & mcs & Hs & _). subst sf.
  pose proof (off_hh h (Zmod.unsigned ctx) (Z.land z1 (-4)) (Zmod.unsigned ctx) (cfg_of_snip z3)) as Hoff.
  rewrite <- Hhh in Hoff. exact Hoff.
Qed.

Lemma ExitP_off P curp h' b' sf : ExitP P curp h' b' sf -> IrqOffI sf.
Proof.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [ExitP]. exact (ExitFinalA_off _ _ _ _ _).
Qed.

(** Une phase utilisateur ne modifie pas [K] et conserve [Unch] : [UT_BC] avec [Unch]. *)
Theorem UT_BCU K mem0 xa0 s0 P :
  mpmode s0 = User -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 ->
  UT s0 P -> UT s0 (fun t => P t /\ BC K (getMachine (mpbase s0)) (getMachine (mpbase t)) /\ Unch mem0 xa0 t).
Proof.
  intros Hm HK HU0 H0.
  assert (G : forall s, PC K s0 s -> Unch mem0 xa0 s -> UT s P ->
                UT s (fun t => P t /\ BC K (getMachine (mpbase s0)) (getMachine (mpbase t)) /\ Unch mem0 xa0 t)).
  { intros s Hpc Hun HUT. clear H0 HU0. revert Hpc Hun. unfold UT in *.
    induction HUT as [s P HP | s P mid Hs Hmid IH]; intros Hpc Hun.
    - apply runsToNonDet.runsToDone. exact (conj HP (conj (proj1 Hpc) Hun)).
    - refine (runsToNonDet.runsToStep UStep s _ (fun t => mid t /\ ((PC K s0 t /\ Unch mem0 xa0 t) \/
                (mpmode t = Machine /\ BC K (getMachine (mpbase s0)) (getMachine (mpbase t)) /\ Unch mem0 xa0 t))) _ _).
      + destruct Hs as [Hu Hsat]. split; [exact Hu|].
        pose proof Hpc as (_ & Hcs & Hmd).
        pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) s (fun _ => mid) mid HK (conj Hu Hcs) Hsat) as H2.
        pose proof (sat_unch (Hw := eq_refl) mem0 xa0 (run1 RV32IM : M unit) s _ _ Hun H2) as H3.
        eapply sat_weaken; [ | | exact H3 ].
        * intros r t ((Ht & Hp) & Hu'). split; [exact Ht | left; exact (conj (PC_trans K _ _ _ Hpc Hp) Hu')].
        * intros t ((Ht & Hm' & Hb) & Hu'). split; [exact Ht | right; exact (conj Hm' (conj (BC_trans K _ _ _ (proj1 Hpc) Hb) Hu'))].
      + intros t (Ht & [(Hp & Hu') | (Hmt & Hb & Hu')]).
        * exact (IH t Ht Hp Hu').
        * apply runsToNonDet.runsToDone. exact (conj (UT_machine t P Hmt (Hmid t Ht)) (conj Hb Hu')).
  }
  exact (G s0 (PC_refl K s0) HU0 H0).
Qed.

Section StepIA.
  Context {UC : UCon}.
  Local Notation TrapAny := (TrapAnyG (@site UC)).

  (** [KIrqDrive.TrapAny_PC] pour [TrapAnyG]. *)
  Lemma TrapAnyG_PC K lg h0 s0 t :
    mpcsrs s0 = of_hw h0 -> mpmode s0 = User ->
    TrapAny lg h0 t -> BC K (getMachine (mpbase s0)) (getMachine (mpbase t)) ->
    exists sl, PC K s0 sl /\ TrapState h0 sl t /\ TrapAny lg h0 t.
  Proof.
    intros Hcs Hmd HT Hbc. refine (let HT0 := HT in _).
    destruct HT as (m & mc & HTS & Hrest).
    exists (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User).
    refine (conj _ (conj HTS HT0)).
    unfold PC. split; [|cbn [mpcsrs mpmode]; split; [symmetry; exact Hcs | symmetry; exact Hmd]].
    destruct HTS as (cause & info & mach' & mc' & Ha1 & Ha2 & Ha3 & Ha4 & Ha5 & Ht & Ha6 & Ha7 & Hr & Hm & Hx & Ha8).
    cbn [mpbase getMachine getMetrics RiscvMachine.getRegs RiscvMachine.getMem RiscvMachine.getXAddrs] in Hr, Hm, Hx.
    assert (Hb : getMachine (mpbase t) = mach') by (rewrite Ht; reflexivity).
    rewrite Hb in Hbc. cbn [mpbase getMachine].
    exact (BC_fields K _ _ _ Hbc (eq_sym Hr) (eq_sym Hm) (eq_sym Hx)).
  Qed.

  Theorem UT_XSI_TAU K mem0 xa0 s0 h0 lg Q :
    mpmode s0 = User -> mpcsrs s0 = of_hw h0 -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 ->
    UT s0 (fun t => mpmode t = Machine /\ TrapAny lg h0 t) ->
    (forall sl t, PC K s0 sl -> TrapState h0 sl t -> TrapAny lg h0 t -> Unch mem0 xa0 t -> runsTo XSI t Q) ->
    (forall u b, PC K s0 u -> Unch mem0 xa0 u -> irq_taken b u ->
       r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
    runsTo XSI s0 Q.
  Proof.
    intros Hm Hcs HK HU0 HUT Hc Hi.
    pose proof (UT_BCU K mem0 xa0 s0 _ Hm HK HU0 HUT) as HUT'.
    refine (UT_XSI_PC K mem0 xa0 s0 _ Q Hm HK HU0 HUT' _ Hi).
    intros t (Ht & Hbc & Hun). destruct Ht as (_ & HT).
    destruct (TrapAnyG_PC K lg h0 s0 t Hcs Hm HT Hbc) as (sl & Hpc & HTS & HT').
    exact (Hc sl t Hpc HTS HT' Hun).
  Qed.
End StepIA.
