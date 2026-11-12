(** * T14 (lot 1) : pas comptés et borne en cycles.

    [runsToN step n s P] : toute exécution depuis [s] atteint [P] en au plus [n] pas (le « toute exécution atteint »
    de [runsToNonDet.runsTo], avec un compte).  [runsToN_runsTo] l'oublie ; les lemmes de monotonie, d'affaiblissement
    et de transitivité (comptes additionnés) sont ceux dont les lots suivants ont besoin.

    [gap_deadline] : si une suite de retraits [ret : nat -> Prop] a au moins un retrait dans toute fenêtre de neuf
    cycles (la propriété [GAP_N = 8] de verif/formal/top_gap_props.v, résultat de SymbiYosys), alors le [k]-ième
    retrait depuis le cycle [c] a lieu avant [c + 9 k].  Aucun axiome.  Le pont « un retrait du Verilog = un pas de la
    spécification » reste hors de ce fichier (docs/t14-borne-cycles.md §3). *)

Require Import Coq.Arith.Arith Coq.micromega.Lia.
Require Import riscv.Utility.runsToNonDet.

Section Counted.
  Context {State : Type}.
  Variable step : State -> (State -> Prop) -> Prop.

  Inductive runsToN : nat -> State -> (State -> Prop) -> Prop :=
    | rtnDone : forall n s P, P s -> runsToN n s P
    | rtnStep : forall n s P mid, step s mid ->
        (forall s', mid s' -> runsToN n s' P) -> runsToN (S n) s P.

  Lemma runsToN_mono n m s P : n <= m -> runsToN n s P -> runsToN m s P.
  Proof.
    intros Hnm H. revert m Hnm. induction H as [n s P HP | n s P mid Hs Hmid IH]; intros m Hnm.
    - exact (rtnDone _ _ _ HP).
    - destruct m as [|m]; [lia|].
      exact (rtnStep m s P mid Hs (fun s' H' => IH s' H' m ltac:(lia))).
  Qed.

  Lemma runsToN_weaken n s P Q : runsToN n s P -> (forall t, P t -> Q t) -> runsToN n s Q.
  Proof.
    intros H HPQ. induction H as [n s P HP | n s P mid Hs Hmid IH].
    - exact (rtnDone _ _ _ (HPQ _ HP)).
    - exact (rtnStep n s Q mid Hs (fun s' h => IH s' h HPQ)).
  Qed.

  Lemma runsToN_trans n m s P Q :
    runsToN n s P -> (forall t, P t -> runsToN m t Q) -> runsToN (n + m) s Q.
  Proof.
    intros H HPQ. induction H as [n s P HP | n s P mid Hs Hmid IH].
    - exact (runsToN_mono m (n + m) s Q ltac:(lia) (HPQ _ HP)).
    - exact (rtnStep (n + m) s Q mid Hs (fun s' h => IH s' h HPQ)).
  Qed.

  Lemma runsToN_runsTo n s P : runsToN n s P -> runsToNonDet.runsTo step s P.
  Proof.
    intros H. induction H as [n s P HP | n s P mid Hs Hmid IH].
    - exact (runsToDone _ _ _ HP).
    - exact (runsToStep _ _ _ _ Hs IH).
  Qed.
End Counted.

(** Délai en cycles : [Retire c k d] dit que le [k]-ième retrait depuis le cycle [c] a lieu au cycle [d]. *)
Section Gap.
  Variable ret : nat -> Prop.

  Inductive Retire : nat -> nat -> nat -> Prop :=
    | RetZero : forall c, Retire c 0 c
    | RetNext : forall c j k d, c <= j -> ret j -> Retire (S j) k d -> Retire c (S k) d.

  Hypothesis gap : forall i, exists j, i <= j /\ j <= i + 8 /\ ret j.

  Theorem gap_deadline : forall k c, exists d, Retire c k d /\ d <= c + 9 * k.
  Proof.
    induction k as [|k IH]; intros c.
    - exists c. split; [constructor|lia].
    - destruct (gap c) as (j & Hj1 & Hj2 & Hj3).
      destruct (IH (S j)) as (d & Hd1 & Hd2).
      exists d. split; [exact (RetNext c j k d Hj1 Hj3 Hd1)|lia].
  Qed.
End Gap.

Print Assumptions gap_deadline.
Print Assumptions runsToN_trans.
