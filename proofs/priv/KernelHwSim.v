(** * T14 lot 5.1 : simulation par cycles d'une exécution matérielle et borne en cycles.

    Interface formelle du dernier maillon de T14 (docs/t14-borne-cycles.md §4) : une exécution matérielle est vue par sa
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

  (** ** Forme relationnelle (celle que fournit la correction de T-priv)

      La relation [R c s] dit que l'état de la spécification [s] représente le matériel au cycle [c] ; la spécification est
      « démonique » : à un pas de la spécification correspond, pour tout majorant [mid] des issues, une issue de [mid]
      qui représente le matériel au cycle suivant (c'est la forme de [KamiPrivEnd.pkstep1_sound]).  À un cycle de
      retrait, la spécification fait un pas ; aux autres cycles elle bégaie ou avance. *)
  Definition HwSimR (R : nat -> State -> Prop) (ret : nat -> bool) : Prop :=
    forall c s, R c s ->
      (ret c = true -> forall mid, step s mid -> exists s', mid s' /\ R (S c) s') /\
      (ret c = false -> forall mid, step s mid -> R (S c) s \/ exists s', mid s' /\ R (S c) s').

  Lemma window_step (R : nat -> State -> Prop) (ret : nat -> bool) (Hs : HwSimR R ret) :
    forall w c s mid, R c s -> step s mid -> (exists j, c <= j /\ j <= c + w /\ ret j = true) ->
      exists c1 s1, c < c1 /\ c1 <= c + w + 1 /\ mid s1 /\ R c1 s1.
  Proof.
    induction w as [|w IH]; intros c s mid HR Hst (j & H1 & H2 & H3).
    - assert (j = c) by lia. subst j. destruct (proj1 (Hs c s HR) H3 mid Hst) as (s' & A & B).
      exists (S c), s'. repeat split; auto; lia.
    - destruct (ret c) eqn:Hc.
      + destruct (proj1 (Hs c s HR) Hc mid Hst) as (s' & A & B). exists (S c), s'. repeat split; auto; lia.
      + destruct (proj2 (Hs c s HR) Hc mid Hst) as [Hr | (s' & A & B)].
        * assert (Hj : exists j0, S c <= j0 /\ j0 <= S c + w /\ ret j0 = true).
          { exists j. assert (j <> c) by (intro E; subst; congruence). repeat split; lia || auto. }
          destruct (IH (S c) s mid Hr Hst Hj) as (c1 & s1 & A & B & C & D).
          exists c1, s1. repeat split; auto; lia.
        * exists (S c), s'. repeat split; auto; lia.
  Qed.

  Lemma cycles_bound_R_aux (R : nat -> State -> Prop) (ret : nat -> bool) (P : State -> Prop) :
    HwSimR R ret ->
    (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j = true) ->
    forall n s, runsToN step n s P -> forall c, R c s ->
      exists d s', c <= d /\ d <= c + 9 * n /\ R d s' /\ P s'.
  Proof.
    intros Hs Hgap n s Hr. induction Hr as [n s P0 HP | n s P0 mid Hstep Hmid IH]; intros c HR.
    - exists c, s. repeat split; auto; lia.
    - destruct (window_step R ret Hs 8 c s mid HR Hstep (Hgap c)) as (c1 & s1 & A & B & C & D).
      destruct (IH s1 C c1 D) as (d & s' & E & F & G & H).
      exists d, s'. repeat split; auto; lia.
  Qed.

  Theorem cycles_bound_R (R : nat -> State -> Prop) (ret : nat -> bool) (P : State -> Prop) :
    HwSimR R ret ->
    (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j = true) ->
    forall n c s, R c s -> runsToN step n s P ->
      exists d s', c <= d /\ d <= c + 9 * n /\ R d s' /\ P s'.
  Proof. intros Hs Hgap n c s HR Hr. exact (cycles_bound_R_aux R ret P Hs Hgap n s Hr c HR). Qed.
  (** ** Forme avec horloge : indices de pas de Kami et cycles

      Quand un cycle d'horloge est plusieurs pas de Kami (l'ordonnanceur de [bsc] exécute les règles d'un cycle l'une
      après l'autre), on indexe la simulation par les pas et on mesure le temps par [time] (croissante) : [time i] est le
      cycle auquel l'état avant le pas [i] est disponible.  [HG] : à partir de tout indice [i], un pas retirant [j >= i]
      laisse l'état suivant disponible au plus 9 cycles après celui de [i]. *)
  (** [ok i] : l'indice [i] est dans la partie de l'exécution où la propriété des 9 cycles vaut (après la fin du
      chargement) ; elle est stable par avancement ([Hok]). *)
  Theorem cycles_bound_T (R : nat -> State -> Prop) (ret : nat -> bool) (time : nat -> nat) (ok : nat -> Prop) (P : State -> Prop) :
    HwSimR R ret ->
    (forall i j, i <= j -> time i <= time j) ->
    (forall i j, i <= j -> ok i -> ok j) ->
    (forall i, ok i -> exists j, i <= j /\ ret j = true /\ time (S j) <= time i + 9) ->
    forall n i s, ok i -> R i s -> runsToN step n s P ->
      exists d s', i <= d /\ time d <= time i + 9 * n /\ R d s' /\ P s'.
  Proof.
    intros Hs Hmono Hok HG n i s Hoki HR Hr. revert i Hoki HR.
    induction Hr as [n s P0 HP | n s P0 mid Hstep Hmid IH]; intros i Hoki HR.
    - exists i, s. repeat split; auto; lia.
    - destruct (HG i Hoki) as (j & Hij & Hj & Ht).
      assert (Hjw : j <= i + (j - i)) by lia.
      destruct (window_step R ret Hs (j - i) i s mid HR Hstep (ex_intro _ j (conj Hij (conj Hjw Hj))))
        as (i1 & s1 & A & B & C & D).
      destruct (IH s1 C i1 (Hok i i1 ltac:(lia) Hoki) D) as (d & s' & E & F & G & H).
      pose proof (Hmono i1 (S j) ltac:(lia)) as M1.
      exists d, s'. repeat split; auto; lia.
  Qed.
End HwSim.
