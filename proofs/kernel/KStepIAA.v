(** * Interruptions, phase 2, étape (3c) : [UT_XSI_TAUA].

    [KStepIA.UT_XSI_TAU] reconstruit avec [KNodeInvA.UT_XSI_PCNA] : à l obligation d interruption, chaque nœud [u] de
    la dérivation [UT s0 P] porte [UT u P] (le reste de la phase utilisateur, nécessaire à la reprise), [PC K s0 u],
    [Unch], [NN u] (nextPc = pc + 4) et [AlPc u] (pc aligné).  Hypothèses de départ : [NN s0] et [AlPc s0]. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive.
Require Import KChain6 KChain8 KUCon KStepIA KNodeInv KUserAl KNodeInvA.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr processor.KernelUnch
  processor.KernelUProd processor.KernelUSys processor.Transfer.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Section StepIAA.
  Context {UC : UCon}.
  Local Notation TrapAny := (TrapAnyG (@site UC)).

  Theorem UT_XSI_TAUA K mem0 xa0 s0 h0 lg Q :
    mpmode s0 = User -> mpcsrs s0 = of_hw h0 -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 ->
    UT s0 (fun t => mpmode t = Machine /\ TrapAny lg h0 t) ->
    (forall sl t, PC K s0 sl -> TrapState h0 sl t -> TrapAny lg h0 t -> Unch mem0 xa0 t -> runsTo XSI t Q) ->
    (forall u b, UT u (fun t => mpmode t = Machine /\ TrapAny lg h0 t) -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u ->
       irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
    runsTo XSI s0 Q.
  Proof.
    intros Hm Hcs HK HU0 HN0 HA0 HUT Hc Hi.
    pose proof (UT_BCU K mem0 xa0 s0 _ Hm HK HU0 HUT) as HUT'.
    refine (UT_XSI_PCNA K mem0 xa0 s0 _ Q Hm HK HU0 HN0 HA0 HUT' _ _).
    - intros t (Ht & Hbc & Hun). destruct Ht as (_ & HT).
      destruct (TrapAnyG_PC K lg h0 s0 t Hcs Hm HT Hbc) as (sl & Hpc & HTS & HT').
      exact (Hc sl t Hpc HTS HT' Hun).
    - intros u b HUu Hpc Hun Hnn Hal Ht.
      refine (Hi u b _ Hpc Hun Hnn Hal Ht).
      unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|].
      intros t (Ht0 & _). exact Ht0.
  Qed.

  (** Variante avec un prédicat d arrivée quelconque [P] (par exemple [TrapRam], pour l isolation mémoire de la
      phase) : le prédicat est rendu à la continuation du trap, et [UT u P] à l obligation d interruption. *)
  Theorem UT_XSI_TAUP K mem0 xa0 s0 h0 lg (P : MPrivMachine -> Prop) Q :
    mpmode s0 = User -> mpcsrs s0 = of_hw h0 -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 ->
    UT s0 P -> (forall t, P t -> mpmode t = Machine /\ TrapAny lg h0 t) ->
    (forall sl t, PC K s0 sl -> TrapState h0 sl t -> TrapAny lg h0 t -> P t -> Unch mem0 xa0 t -> runsTo XSI t Q) ->
    (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u ->
       irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
    runsTo XSI s0 Q.
  Proof.
    intros Hm Hcs HK HU0 HN0 HA0 HUT HP Hc Hi.
    pose proof (UT_BCU K mem0 xa0 s0 _ Hm HK HU0 HUT) as HUT'.
    refine (UT_XSI_PCNA K mem0 xa0 s0 _ Q Hm HK HU0 HN0 HA0 HUT' _ _).
    - intros t (Ht & Hbc & Hun). destruct (HP t Ht) as (_ & HT).
      destruct (TrapAnyG_PC K lg h0 s0 t Hcs Hm HT Hbc) as (sl & Hpc & HTS & HT').
      exact (Hc sl t Hpc HTS HT' Ht Hun).
    - intros u b HUu Hpc Hun Hnn Hal Ht.
      refine (Hi u b _ Hpc Hun Hnn Hal Ht).
      unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|].
      intros t (Ht0 & _). exact Ht0.
  Qed.

  (** Variante où la conversion de l arrivée [P t] en état de trap peut utiliser la conformité [BC K] et [Unch] de
      l état d arrêt : sert à la reprise d un processus interrompu, dont l arrivée est relationnelle ([ut_resumeB]) et
      dont l environnement ([UEnv]) se reconstruit depuis l état de départ et [BC]. *)
  Theorem UT_XSI_TAUQ K mem0 xa0 s0 h0 lg (P : MPrivMachine -> Prop) Q :
    mpmode s0 = User -> mpcsrs s0 = of_hw h0 -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 ->
    UT s0 P ->
    (forall t, P t -> BC K (getMachine (mpbase s0)) (getMachine (mpbase t)) -> Unch mem0 xa0 t ->
       mpmode t = Machine /\ TrapAny lg h0 t) ->
    (forall sl t, PC K s0 sl -> TrapState h0 sl t -> TrapAny lg h0 t -> P t -> Unch mem0 xa0 t -> runsTo XSI t Q) ->
    (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u ->
       irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
    runsTo XSI s0 Q.
  Proof.
    intros Hm Hcs HK HU0 HN0 HA0 HUT HP Hc Hi.
    pose proof (UT_BCU K mem0 xa0 s0 _ Hm HK HU0 HUT) as HUT'.
    refine (UT_XSI_PCNA K mem0 xa0 s0 _ Q Hm HK HU0 HN0 HA0 HUT' _ _).
    - intros t (Ht & Hbc & Hun). destruct (HP t Ht Hbc Hun) as (_ & HT).
      destruct (TrapAnyG_PC K lg h0 s0 t Hcs Hm HT Hbc) as (sl & Hpc & HTS & HT').
      exact (Hc sl t Hpc HTS HT' Ht Hun).
    - intros u b HUu Hpc Hun Hnn Hal Ht.
      refine (Hi u b _ Hpc Hun Hnn Hal Ht).
      unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|].
      intros t (Ht0 & _). exact Ht0.
  Qed.
End StepIAA.

Print Assumptions UT_XSI_TAUA.
Print Assumptions UT_XSI_TAUP.
Print Assumptions UT_XSI_TAUQ.
