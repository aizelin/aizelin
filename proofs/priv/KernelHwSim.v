(** * T14 lot 5.1 : simulation par cycles d'une exécution matérielle et borne en cycles.

    Interface formelle du dernier maillon de T14 (docs/t14-borne-cycles.md §7) : une exécution matérielle est vue par sa
    projection sur la machine de spécification, indexée par les cycles d'horloge.  [HwSim step exec ret] : [ret c] dit
    qu'un pas de la spécification est fait au cycle [c] ; alors l'état de la spécification passe d'un état [exec c] à une
    issue de [step] ([IsOutcome] : l'état suivant appartient à tout majorant [mid] des issues), sinon il ne change pas.

    [cycles_bound] : si toute fenêtre de 9 cycles contient un pas ([Hgap], c'est la propriété SymbiYosys) et si toute
    exécution de la spécification depuis [exec c] atteint [P] en au plus [n] pas ([runsToN]), alors [P] tient à un cycle
    [d <= c + 9 n].  Aucun axiome : [ret] est un booléen
    (la propriété matérielle l'est aussi), le premier pas de la fenêtre se trouve par récurrence sur sa largeur. *)

Require Import Coq.Arith.Arith Coq.micromega.Lia.
Require Import processor.KernelCount.

Section HwSim.
  Context {State : Type}.
  Variable step : State -> (State -> Prop) -> Prop.

  Definition IsOutcome (s s' : State) : Prop := forall mid, step s mid -> mid s'.

  Record HwSim (exec : nat -> State) (ret : nat -> bool) : Prop := {
    sim_step : forall c, ret c = true -> IsOutcome (exec c) (exec (S c));
    sim_stutter : forall c, ret c = false -> exec (S c) = exec c }.

  (** Dans une fenêtre de [w + 1] cycles qui contient un pas, le premier pas arrive à un cycle [j] avec un état inchangé jusque-là. *)
  Lemma first_step (exec : nat -> State) (ret : nat -> bool) (Hs : HwSim exec ret) :
    forall w c, (exists j, c <= j /\ j <= c + w /\ ret j = true) ->
      exists j, c <= j /\ j <= c + w /\ ret j = true /\ exec j = exec c.
  Proof.
    induction w as [|w IH]; intros c (j & H1 & H2 & H3).
    - exists c. assert (j = c) by lia. subst j. repeat split; auto.
    - destruct (ret c) eqn:Hc.
      + exists c. repeat split; auto; lia.
      + assert (Hj : exists j0, S c <= j0 /\ j0 <= S c + w /\ ret j0 = true).
        { exists j. assert (j <> c) by (intro E; subst; congruence). repeat split; lia || auto. }
        destruct (IH (S c) Hj) as (j1 & A & B & C & D).
        exists j1. repeat split; try lia; auto.
        rewrite D. exact (sim_stutter _ _ Hs c Hc).
  Qed.

  Lemma cycles_bound_aux (exec : nat -> State) (ret : nat -> bool) (P : State -> Prop) :
    HwSim exec ret ->
    (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j = true) ->
    forall n s, runsToN step n s P -> forall c, exec c = s -> exists d, c <= d /\ d <= c + 9 * n /\ P (exec d).
  Proof.
    intros Hs Hgap n s Hr. induction Hr as [n s P0 HP | n s P0 mid Hstep Hmid IH]; intros c Hc.
    - exists c. subst s. repeat split; auto; lia.
    - destruct (first_step exec ret Hs 8 c (Hgap c)) as (j & A & B & C & D).
      pose proof (sim_step _ _ Hs j C) as Hout. unfold IsOutcome in Hout.
      rewrite D, Hc in Hout. pose proof (Hout mid Hstep) as Hm.
      destruct (IH _ Hm (S j) eq_refl) as (d & E & F & G).
      exists d. repeat split; try lia. exact G.
  Qed.

  Theorem cycles_bound (exec : nat -> State) (ret : nat -> bool) (P : State -> Prop) :
    HwSim exec ret ->
    (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j = true) ->
    forall n c, runsToN step n (exec c) P -> exists d, c <= d /\ d <= c + 9 * n /\ P (exec d).
  Proof. intros Hs Hgap n c Hr. exact (cycles_bound_aux exec ret P Hs Hgap n _ Hr c eq_refl). Qed.
End HwSim.
