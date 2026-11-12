(** * Pas comptés : [runsToN step n s P] — toute exécution depuis [s] atteint [P] en au plus [n] pas.
    Monotonie, affaiblissement, transitivité (comptes additionnés), oubli vers [runsTo].  Aucun axiome. *)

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

(** Du compte à partir d'une métrique : si chaque pas de [step] peut se restreindre à des issues qui ajoutent
    exactement 1 à [mu] (hypothèse [Hinc] : [mid] n'est qu'un majorant des issues, il peut contenir d'autres états)
    et a une issue, et si toute fin [P] vérifie [mu <= b], alors [runsTo step s P] donne [mu s <= b] et
    [runsToN (b - mu s)] (le compteur d'instructions de la machine joue le rôle de [mu]). *)
Section FromMetric.
  Context {State : Type}.
  Variable step : State -> (State -> Prop) -> Prop.
  Variable mu : State -> nat.
  Hypothesis Hinc : forall s mid, step s mid -> step s (fun s' => mid s' /\ mu s' = S (mu s)).
  Hypothesis Hne : forall s mid, step s mid -> exists s', mid s'.

  Theorem runsToN_of_metric (b : nat) (P : State -> Prop) :
    (forall t, P t -> mu t <= b) ->
    forall s, runsToNonDet.runsTo step s P -> mu s <= b /\ runsToN step (b - mu s) s P.
  Proof.
    intros HP s H. induction H as [s P' HP' | s P' mid Hs Hmid IH].
    - split; [exact (HP _ HP')|]. exact (rtnDone _ _ _ _ HP').
    - pose proof (Hinc _ _ Hs) as Hs'.
      destruct (Hne _ _ Hs') as (s0 & Hs0 & E0). destruct (IH _ Hs0 HP) as (B0 & _).
      assert (Hb : mu s <= b) by lia.
      refine (conj Hb _).
      assert (Hk : b - mu s = S (b - mu s0)) by lia.
      rewrite Hk.
      refine (rtnStep _ _ _ _ _ Hs' _). intros s' (Hm' & E1).
      destruct (IH _ Hm' HP) as (B1 & R1).
      replace (b - mu s0) with (b - mu s') by lia. exact R1.
  Qed.
End FromMetric.

(** Version corrigée de [runsToN_of_metric].  Dans [FromMetric], [Hinc] quantifie sur tout [mid] et est donc
    fausse pour [mid := True] ; la version utilisable demande que le pas puisse être RAFFINÉ : si [step s mid]
    alors [step s mid'] où [mid'] ajoute « la métrique augmente de 1 » et l'invariant [inv] ; et que tout pas
    ait une issue.  Le compte [b - mu s] est alors celui de [runsToN]. *)
Section FromMetricInv.
  Context {State : Type}.
  Variable step : State -> (State -> Prop) -> Prop.
  Variable mu : State -> nat.
  Variable inv : State -> Prop.
  Hypothesis Hinc : forall s mid, inv s -> step s mid ->
    step s (fun s' => mid s' /\ mu s' = S (mu s) /\ inv s').
  Hypothesis Hne : forall s mid, inv s -> step s mid -> exists s', mid s'.

  Theorem runsToN_of_metric_inv (b : nat) (P : State -> Prop) :
    (forall t, P t -> mu t <= b) ->
    forall s, inv s -> runsToNonDet.runsTo step s P -> mu s <= b /\ runsToN step (b - mu s) s P.
  Proof.
    intros HP s Hi H. revert Hi. induction H as [s P' HP' | s P' mid Hs Hmid IH]; intros Hi.
    - split; [exact (HP _ HP')|]. exact (rtnDone _ _ _ _ HP').
    - pose proof (Hinc _ _ Hi Hs) as Hs2.
      destruct (Hne _ _ Hi Hs2) as (s0 & (Hm0 & E0 & I0)).
      destruct (IH _ Hm0 HP I0) as [B0 _].
      assert (Hb : mu s <= b) by lia.
      refine (conj Hb _).
      assert (Hk : b - mu s = S (b - mu s0)) by lia.
      rewrite Hk.
      refine (rtnStep _ _ _ _ _ Hs2 _). intros s' (Hm' & E1 & I1).
      destruct (IH _ Hm' HP I1) as (B1 & R1).
      replace (b - mu s0) with (b - mu s') by lia. exact R1.
  Qed.
End FromMetricInv.
