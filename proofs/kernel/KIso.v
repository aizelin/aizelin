(** * J5.5 : isolation de bout en bout au niveau du noyau concret.

    Modèle d'exécution concret : l'état du noyau est (contextes, files, processus courant).  Deux
    sortes de pas :
    - [CUser] : le processus courant calcule en mode utilisateur ; seul son bloc de contexte change
      (hypothèse de modélisation, que garantissent [trap_entry]/[trap_exit] et la PMP) ;
    - [CTrap] : le noyau traite une trap ; la postcondition est celle de [kernel_trap_ok] /
      [kernel_roundtrip] : raffinement de [AbsKernel.step] sur l'action décodée.
    On montre que toute exécution concrète est simulée par l'exécution abstraite, puis on déduit
    de [AbsKernel.noninterference] l'isolation sur les contextes et les files concrets. *)

Require Import AbsKernel.
From Stdlib Require Import List ZArith Lia Relations.
Import ListNotations.
Require Import Kernel KTrapIrq.
Require Import coqutil.Map.Interface.
From Stdlib Require Import Zmod.Bits.
From Stdlib Require Import Zmod.ZmodBase.

Section Iso.
  Local Notation word := (bits 32).
  Variables (npn nen capn : nat) (doms srcs dsts : list word).
  Let d0 : word := bits.of_Z 32 0.
  Let dom : nat -> nat := fun p => W2N (nth p doms d0).
  Let src : nat -> nat := fun e => W2N (nth e srcs d0).
  Let dst : nat -> nat := fun e => W2N (nth e dsts d0).
  Local Notation stp := (AbsKernel.step dom src dst capn).

  Record CS := mkCS { cctxs : list word; cqs : list (list word * list word); ccur : nat }.

  Definition wf (s : CS) : Prop :=
    length (cctxs s) = (36 * npn)%nat /\ length (cqs s) = nen /\ (ccur s < npn)%nat /\ (0 < npn)%nat.

  Inductive CStep : CS -> Action (V := word) -> CS -> Prop :=
  | CUser s ctxs' :
      length ctxs' = length (cctxs s) ->
      (forall i, (i < 36 * ccur s)%nat \/ (36 * ccur s + 36 <= i)%nat -> nth i ctxs' d0 = nth i (cctxs s) d0) ->
      CStep s (Act (ccur s) (Compute (fun _ => nth (36 * ccur s + 11) ctxs' d0))) (mkCS ctxs' (cqs s) (ccur s))
  | CTrap s ctxs' qs' :
      length ctxs' = length (cctxs s) -> length qs' = length (cqs s) ->
      agree_abs npn nen (absOf ctxs' qs') (stp (absOf (cctxs s) (cqs s)) (decode_k (cctxs s) (ccur s) nen)) ->
      CStep s (decode_k (cctxs s) (ccur s) nen) (mkCS ctxs' qs' ((ccur s + 1) mod npn)).

  Inductive CRun : CS -> list (Action (V := word)) -> CS -> Prop :=
  | CRnil s : CRun s [] s
  | CRcons s a t as_ u : CStep s a t -> CRun t as_ u -> CRun s (a :: as_) u.

  Lemma sim_step s a t :
    wf s -> CStep s a t -> wf t /\ valid_act npn nen a /\ agree_abs npn nen (absOf (cctxs t) (cqs t)) (stp (absOf (cctxs s) (cqs s)) a).
  Proof.
    intros (W1 & W2 & W3 & W4) H. destruct H as [s ctxs' Hl Hout | s ctxs' qs' Hl Hq Hag].
    - cbn [cctxs cqs ccur] in *.
      refine (conj (conj _ (conj _ (conj _ _))) (conj _ (conj _ _))); cbn [cctxs cqs ccur]; try lia.
      + cbn [valid_act]. exact W3.
      + intros p Hp. cbn [absOf locals AbsKernel.step]. unfold AbsKernel.upd. cbn [locals].
        destruct (Nat.eqb_spec p (ccur s)).
        * subst p. reflexivity.
        * apply Hout. lia.
      + intros e He. cbn [absOf mbox AbsKernel.step]. reflexivity.
    - cbn [cctxs cqs ccur] in *.
      refine (conj (conj _ (conj _ (conj _ _))) (conj _ _)); cbn [cctxs cqs ccur]; try lia.
      + apply Nat.mod_upper_bound. lia.
      + apply decode_k_valid. exact W3.
      + exact Hag.
  Qed.

  Lemma run_congr as_ : forall S1 S2,
    agree_abs npn nen S1 S2 -> Forall (valid_act npn nen) as_ ->
    agree_abs npn nen (run dom src dst capn S1 as_) (run dom src dst capn S2 as_).
  Proof.
    induction as_ as [|a r IH]; intros S1 S2 H Hv; [exact H|].
    inversion Hv as [|? ? Ha Hr]; subst. cbn [run]. apply IH; [|exact Hr].
    apply step_congr; assumption.
  Qed.

  Lemma sim_run s as_ t :
    wf s -> CRun s as_ t ->
    wf t /\ Forall (valid_act npn nen) as_ /\
    agree_abs npn nen (absOf (cctxs t) (cqs t)) (run dom src dst capn (absOf (cctxs s) (cqs s)) as_).
  Proof.
    intros Hw H. induction H as [s|s a t as_ u Hs Hr IH].
    - refine (conj Hw (conj (Forall_nil _) _)). split; intros; reflexivity.
    - destruct (sim_step s a t Hw Hs) as (Hwt & Hva & Hag).
      destruct (IH Hwt) as (Hwu & Hv & Hagu).
      refine (conj Hwu (conj (Forall_cons _ Hva Hv) _)). cbn [run].
      eapply agree_trans; [exact Hagu|].
      apply run_congr; assumption.
  Qed.

  (** Isolation de bout en bout : deux exécutions concrètes dont les actions ne diffèrent que par des
      domaines qui n'atteignent pas [d], et dont les états initiaux s'accordent sur ce qui atteint
      [d], donnent les mêmes états locaux (mot a1) et les mêmes files d'arrivée pour [d]. *)
  Theorem isolation_concrete d sA sB asA asB tA tB :
    wf sA -> wf sB -> CRun sA asA tA -> CRun sB asB tB ->
    Related dom src dst d asA asB ->
    eqv_reach dom src dst d (absOf (cctxs sA) (cqs sA)) (absOf (cctxs sB) (cqs sB)) ->
    (forall p, (p < npn)%nat -> dom p = d ->
       nth (36 * p + 11) (cctxs tA) d0 = nth (36 * p + 11) (cctxs tB) d0) /\
    (forall e, (e < nen)%nat -> dst e = d ->
       fst (nth e (cqs tA) ([], [])) = fst (nth e (cqs tB) ([], []))).
  Proof.
    intros WA WB RA RB Hrel Heqv. unfold d0.
    destruct (sim_run _ _ _ WA RA) as (WA' & _ & AgA).
    destruct (sim_run _ _ _ WB RB) as (WB' & _ & AgB).
    pose proof (noninterference dom src dst capn d asA asB _ _ Hrel Heqv) as NI.
    destruct (NI d (rt_refl _ _ d)) as [NL NM].
    destruct AgA as [LA MA], AgB as [LB MB].
    split.
    - intros p Hp Hd. pose proof (LA p Hp) as E1. pose proof (LB p Hp) as E2.
      pose proof (NL p Hd) as E3. cbn [absOf locals] in E1, E2. congruence.
    - intros e He Hd. pose proof (MA e He) as E1. pose proof (MB e He) as E2.
      pose proof (NM e Hd) as E3. cbn [absOf mbox] in E1, E2. congruence.
  Qed.
End Iso.
