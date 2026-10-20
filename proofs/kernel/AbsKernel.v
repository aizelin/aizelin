(** * J5.1 : spécification abstraite du micronoyau et théorème d'isolation.

    Modèle : des processus [p] appartenant à des domaines [dom p] ; des points d'entrée (endpoints)
    [e] avec un domaine émetteur [ep_src e] et un domaine récepteur [ep_dst e] (la configuration
    statique, qui définit la politique de flux) ; chaque processus a un état local ; chaque endpoint
    a une file de messages.  Trois opérations, faites par un processus [p] :
    - [Compute f] : son état local devient [f] de son état local (calcul utilisateur quelconque) ;
    - [Send e] : si [ep_src e = dom p], le message (son état local) est ajouté à la file de [e] ;
    - [Recv e] : si [ep_dst e = dom p] et la file n'est pas vide, il en retire la tête dans son état local.
    Le noyau fait tourner n'importe quelle suite d'actions (l'ordonnanceur est donc quelconque).

    Théorème ([noninterference]) : si deux suites d'actions ne diffèrent que par des actions de
    domaines qui ne peuvent pas atteindre [d] (par la clôture des flux), et si les états initiaux
    s'accordent sur ce que voient les domaines qui atteignent [d], alors ce que voit [d] à la fin est
    identique.  C'est la preuve classique par « unwinding ». *)

From Stdlib Require Import List Arith Relations Lia.
Import ListNotations.

Section AbsKernel.
  Context {V : Type}.
  Variables (dom : nat -> nat) (ep_src ep_dst : nat -> nat) (cap : nat).

  Record State := mkState { locals : nat -> V; mbox : nat -> list V }.

  Definition upd {A} (f : nat -> A) (k : nat) (v : A) : nat -> A :=
    fun x => if Nat.eqb x k then v else f x.

  Inductive Op := Compute (f : V -> V) | Send (e : nat) | Recv (e : nat).
  Inductive Action := Act (p : nat) (op : Op).

  Definition actor (a : Action) : nat := match a with Act p _ => p end.

  Definition step (s : State) (a : Action) : State :=
    match a with
    | Act p (Compute f) => mkState (upd (locals s) p (f (locals s p))) (mbox s)
    | Act p (Send e) =>
        if Nat.eqb (ep_src e) (dom p)
        then (if Nat.ltb (length (mbox s e)) cap
              then mkState (locals s) (upd (mbox s) e (mbox s e ++ [locals s p]))
              else s)
        else s
    | Act p (Recv e) =>
        if Nat.eqb (ep_dst e) (dom p)
        then match mbox s e with
             | m :: r => mkState (upd (locals s) p m) (upd (mbox s) e r)
             | [] => s
             end
        else s
    end.

  Fixpoint run (s : State) (as_ : list Action) : State :=
    match as_ with [] => s | a :: r => run (step s a) r end.

  (** La politique de flux. *)
  Definition flows (a b : nat) : Prop := exists e, ep_src e = a /\ ep_dst e = b.
  Definition reach : nat -> nat -> Prop := clos_refl_trans _ flows.

  (** Ce que voit le domaine [d] : les états locaux de ses processus et les files qui lui arrivent. *)
  Definition eqv (d : nat) (s1 s2 : State) : Prop :=
    (forall p, dom p = d -> locals s1 p = locals s2 p) /\
    (forall e, ep_dst e = d -> mbox s1 e = mbox s2 e).

  (** Accord sur tout ce qui peut influencer [d]. *)
  Definition eqv_reach (d : nat) (s1 s2 : State) : Prop :=
    forall e, reach e d -> eqv e s1 s2.

  (** Les suites d'actions, à l'oubli près des actions de domaines qui n'atteignent pas [d]. *)
  Inductive Related (d : nat) : list Action -> list Action -> Prop :=
  | Rel_nil : Related d [] []
  | Rel_both a1 a2 r1 r2 :
      reach (dom (actor a1)) d -> a1 = a2 -> Related d r1 r2 -> Related d (a1 :: r1) (a2 :: r2)
  | Rel_left a r1 r2 : ~ reach (dom (actor a)) d -> Related d r1 r2 -> Related d (a :: r1) r2
  | Rel_right a r1 r2 : ~ reach (dom (actor a)) d -> Related d r1 r2 -> Related d r1 (a :: r2).

  Lemma flows_reach a b d : flows a b -> reach b d -> reach a d.
  Proof. intros H1 H2. eapply rt_trans; [apply rt_step; exact H1 | exact H2]. Qed.

  (** Respect local : une action d'un domaine qui n'atteint pas [d] ne change rien de ce qui compte. *)
  Lemma local_respect d s a :
    ~ reach (dom (actor a)) d -> eqv_reach d s (step s a).
  Proof.
    intros Hn e He. destruct a as [p op]. cbn [actor] in Hn.
    assert (Hne: dom p <> e) by (intros E; apply Hn; rewrite E; exact He).
    destruct op as [f | x | x]; cbn [step].
    - split; [|intros; reflexivity]. intros q Hq. cbn [locals]. unfold upd.
      destruct (Nat.eqb_spec q p); [subst; congruence | reflexivity].
    - destruct (Nat.eqb_spec (ep_src x) (dom p)); [|split; intros; reflexivity].
      destruct (Nat.ltb (length (mbox s x)) cap); [|split; intros; reflexivity].
      split; [intros; reflexivity|]. intros y Hy. cbn [mbox]. unfold upd.
      destruct (Nat.eqb_spec y x); [|reflexivity]. subst y.
      exfalso. apply Hn. eapply flows_reach; [|exact He]. exists x. split; [exact e0 | exact Hy].
    - destruct (Nat.eqb_spec (ep_dst x) (dom p)); [|split; intros; reflexivity].
      destruct (mbox s x) as [|m r]; [split; intros; reflexivity|].
      split.
      + intros q Hq. cbn [locals]. unfold upd. destruct (Nat.eqb_spec q p); [subst; congruence | reflexivity].
      + intros y Hy. cbn [mbox]. unfold upd. destruct (Nat.eqb_spec y x); [|reflexivity]. subst y.
        exfalso. apply Hne. rewrite <-e0. exact Hy.
  Qed.

  (** Cohérence des pas : une action d'un domaine qui atteint [d] se comporte pareil dans deux états
      qui s'accordent. *)
  Lemma step_consistent d s1 s2 a :
    reach (dom (actor a)) d -> eqv_reach d s1 s2 -> eqv_reach d (step s1 a) (step s2 a).
  Proof.
    intros Hr Hq e He. destruct a as [p op]. cbn [actor] in Hr.
    pose proof (Hq _ Hr) as [Lp Mp].
    pose proof (Hq _ He) as [Le Me].
    assert (Hlp: locals s1 p = locals s2 p) by (apply Lp; reflexivity).
    destruct op as [f | x | x]; cbn [step].
    - split; [|intros; cbn; apply Me; assumption]. intros q Hq'. cbn [locals]. unfold upd.
      destruct (Nat.eqb_spec q p); [subst; rewrite Hlp; reflexivity | apply Le; exact Hq'].
    - destruct (Nat.eqb_spec (ep_src x) (dom p)); [|exact (Hq _ He)].
      destruct (Nat.ltb (length (mbox s1 x)) cap) eqn:C1; destruct (Nat.ltb (length (mbox s2 x)) cap) eqn:C2.
      + split; [intros; cbn; apply Le; assumption|].
        intros y Hy. cbn [mbox]. unfold upd. destruct (Nat.eqb_spec y x).
        * subst y. rewrite Me by exact Hy. rewrite Hlp. reflexivity.
        * apply Me. exact Hy.
      + assert (Hn: ep_dst x <> e) by (intros Hd; pose proof (Me x Hd) as E; rewrite E in C1; congruence).
        split; [intros q Hq'; cbn; apply Le; exact Hq'|].
        intros y Hy. cbn [mbox]. unfold upd. destruct (Nat.eqb_spec y x);
          [subst y; exfalso; exact (Hn Hy) | apply Me; exact Hy].
      + assert (Hn: ep_dst x <> e) by (intros Hd; pose proof (Me x Hd) as E; rewrite E in C1; congruence).
        split; [intros q Hq'; cbn; apply Le; exact Hq'|].
        intros y Hy. cbn [mbox]. unfold upd. destruct (Nat.eqb_spec y x);
          [subst y; exfalso; exact (Hn Hy) | apply Me; exact Hy].
      + exact (Hq _ He).
    - destruct (Nat.eqb_spec (ep_dst x) (dom p)); [|exact (Hq _ He)].
      assert (Hmx: mbox s1 x = mbox s2 x) by (apply Mp; exact e0).
      rewrite Hmx. destruct (mbox s2 x) as [|m r]; [exact (Hq _ He)|].
      split.
      + intros q Hq'. cbn [locals]. unfold upd. destruct (Nat.eqb_spec q p); [reflexivity | apply Le; exact Hq'].
      + intros y Hy. cbn [mbox]. unfold upd. destruct (Nat.eqb_spec y x).
        * reflexivity.
        * apply Me. exact Hy.
  Qed.

  Lemma eqv_sym e s1 s2 : eqv e s1 s2 -> eqv e s2 s1.
  Proof. intros [A B]. split; intros; symmetry; [apply A|apply B]; assumption. Qed.

  Lemma eqv_trans e s1 s2 s3 : eqv e s1 s2 -> eqv e s2 s3 -> eqv e s1 s3.
  Proof. intros [A B] [C D]. split; intros; [rewrite A, C|rewrite B, D]; auto. Qed.

  Theorem noninterference d as1 as2 s1 s2 :
    Related d as1 as2 -> eqv_reach d s1 s2 -> eqv_reach d (run s1 as1) (run s2 as2).
  Proof.
    intros H. revert s1 s2. induction H; intros s1 s2 Hq; cbn [run].
    - exact Hq.
    - subst a2. apply IHRelated. exact (step_consistent d s1 s2 a1 H Hq).
    - apply IHRelated. intros e He.
      exact (eqv_trans _ _ _ _ (eqv_sym _ _ _ (local_respect d s1 a H e He)) (Hq e He)).
    - apply IHRelated. intros e He.
      exact (eqv_trans _ _ _ _ (Hq e He) (local_respect d s2 a H e He)).
  Qed.
End AbsKernel.
