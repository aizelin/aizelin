(** T3, étape 3 (§5.10), palier 4c : la fusion des écritures d'un même registre natif ([merge_n_one],
    [merge_nwrites] de FidPrint.v). Même énoncé que [FidMerge.v], sans genres : une entrée par registre ; sa
    condition est vraie ssi celle d'une écriture de ce registre l'est ; sa validité et sa charge sont alors celles
    d'une écriture de ce registre dont la condition est vraie. *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidPrint.
Import ListNotations.
Local Open Scope list_scope.

Lemma mn_none c r b p (acc: list NEnt) :
  ~ In r (map fst acc) -> merge_n_one c r b p acc = acc ++ [(r, (c, b, p))].
Proof.
  induction acc as [|[r0 [[c0 b0] p0]] acc' IH]; intro H; cbn [merge_n_one]; [reflexivity|].
  cbn [map fst In] in H. assert (Hne: String.eqb r0 r = false) by (apply String.eqb_neq; intro E; apply H; left; exact E).
  rewrite Hne. cbn [app]. f_equal. apply IH. intro Hi. apply H. right. exact Hi.
Qed.

Lemma mn_some c r b p pre c0 b0 p0 post :
  ~ In r (map fst pre) ->
  merge_n_one c r b p (pre ++ (r, (c0, b0, p0)) :: post) = pre ++ (r, (eOr c c0, SITE c b b0, SITE c p p0)) :: post.
Proof.
  intro Hn. induction pre as [|[r1 [[c1 b1] p1]] pre' IH]; cbn [app merge_n_one].
  - rewrite String.eqb_refl. reflexivity.
  - cbn [map fst In] in Hn. assert (Hne: String.eqb r1 r = false) by (apply String.eqb_neq; intro E; apply Hn; left; exact E).
    rewrite Hne. f_equal. apply IH. intro Hi. apply Hn. right. exact Hi.
Qed.

Lemma item_eq {A B C D} (a a': A) (b b': B) (c c': C) (d d': D) :
  (a, b, c, d) = (a', b', c', d') -> a = a' /\ b = b' /\ c = c' /\ d = d'.
Proof. intro H; inversion H; auto. Qed.

Lemma ent_eq {A B C D} (r r': A) (a a': B) (b b': C) (c c': D) :
  (r, (a, b, c)) = (r', (a', b', c')) -> r = r' /\ a = a' /\ b = b' /\ c = c'.
Proof. intro H; inversion H; auto. Qed.

Section Spec.
  Variable rho : forall k, string -> type k.

  Definition NItem := (BExp * string * BExp * SExp (Bit 32))%type.

  Definition EntOk (l: list NItem) (e: NEnt) : Prop :=
    let '(r, (c, b, p)) := e in
    ((den rho c = true <-> exists c' b' p', In (c', r, b', p') l /\ den rho c' = true) /\
     (den rho c = true -> exists c' b' p', In (c', r, b', p') l /\ den rho c' = true /\ den rho b = den rho b' /\ den rho p = den rho p') /\
     (exists c' b' p', In (c', r, b', p') l)).

  Definition SpecN (acc: list NEnt) (l: list NItem) : Prop :=
    NoDup (map fst acc) /\ (forall e, In e acc -> EntOk l e) /\
    (forall c' r b' p', In (c', r, b', p') l -> exists c b p, In (r, (c, b, p)) acc).

  Lemma in_split_first_n (r: string) (acc: list NEnt) :
    In r (map fst acc) -> exists pre c0 b0 p0 post,
      acc = pre ++ (r, (c0, b0, p0)) :: post /\ ~ In r (map fst pre).
  Proof.
    induction acc as [|[r1 [[c1 b1] p1]] acc' IH]; intro H; [destruct H|].
    cbn [map fst In] in H. destruct (String.string_dec r1 r) as [E|N].
    - subst r1. exists [], c1, b1, p1, acc'. cbn. split; [reflexivity|intro Hn; exact Hn].
    - destruct H as [H|H]; [exfalso; apply N; exact H|].
      destruct (IH H) as (pre & c0 & b0 & p0 & post & E & Hn).
      exists ((r1, (c1, b1, p1)) :: pre), c0, b0, p0, post. split.
      + cbn [app]. rewrite E. reflexivity.
      + cbn [map fst In]. intros [H1|H1]; [apply N; exact H1|apply Hn; exact H1].
  Qed.

  (** Une entrée d'un autre nom n'est pas touchée par l'ajout d'une écriture. *)
  Lemma entok_app l c r b p r1 c1 b1 p1 :
    r1 <> r -> EntOk l (r1, (c1, b1, p1)) -> EntOk (l ++ [(c, r, b, p)]) (r1, (c1, b1, p1)).
  Proof.
    intros Hne (A & B & C). refine (conj _ (conj _ _)).
    - split; intro H.
      + destruct (proj1 A H) as (c' & b' & p' & Hi & Hc'). exists c', b', p'. split; [apply in_or_app; left; exact Hi|exact Hc'].
      + destruct H as (c' & b' & p' & Hi & Hc'). apply in_app_or in Hi as [Hi|Hi].
        * apply (proj2 A). exists c', b', p'. split; assumption.
        * destruct Hi as [Hi|[]]. destruct (item_eq _ _ _ _ _ _ _ _ Hi) as (_ & E & _ & _). exfalso. apply Hne. symmetry. exact E.
    - intro H. destruct (B H) as (c' & b' & p' & Hi & Hc' & Hb & Hp). exists c', b', p'. split; [apply in_or_app; left; exact Hi|repeat split; assumption].
    - destruct C as (c' & b' & p' & Hi). exists c', b', p'. apply in_or_app. left. exact Hi.
  Qed.

  Lemma nodup_snoc_n {A} (l: list A) x : NoDup l -> ~ In x l -> NoDup (l ++ [x]).
  Proof.
    induction l as [|y r IH]; cbn [app]; intros Hn Hx.
    - constructor; [intros []|constructor].
    - inversion Hn as [|? ? Hy Hr]; subst. constructor.
      + intro Hi. apply in_app_or in Hi as [Hi|Hi]; [exact (Hy Hi)|]. destruct Hi as [Hi|[]]. apply Hx. left. symmetry. exact Hi.
      + apply IH; [exact Hr|]. intro Hi. apply Hx. right. exact Hi.
  Qed.

  Lemma merge_n_step_none l c r b p acc :
    SpecN acc l -> ~ In r (map fst acc) ->
    SpecN (acc ++ [(r, (c, b, p))]) (l ++ [(c, r, b, p)]).
  Proof.
    intros (Hnd & Hs1 & Hs2) Hn.
    assert (Hnone: forall c' b' p', ~ In (c', r, b', p') l).
    { intros c' b' p' Hi. destruct (Hs2 _ _ _ _ Hi) as (c0 & b0 & p0 & Hin).
      apply Hn. rewrite in_map_iff. exists (r, (c0, b0, p0)). split; [reflexivity|exact Hin]. }
    refine (conj _ (conj _ _)).
    - rewrite map_app. cbn [map fst]. apply nodup_snoc_n; assumption.
    - intros [r1 [[c1 b1] p1]] Hin. apply in_app_or in Hin as [Hin|Hin].
      + assert (Hne: r1 <> r) by (intro E; subst r1; apply Hn; rewrite in_map_iff; exists (r, (c1, b1, p1)); split; [reflexivity|exact Hin]).
        apply entok_app; [exact Hne|exact (Hs1 _ Hin)].
      + destruct Hin as [Hin|[]]. destruct (ent_eq _ _ _ _ _ _ _ _ Hin) as (E1 & E2 & E3 & E4); subst r1 c1 b1 p1. refine (conj _ (conj _ _)).
        * split.
          -- intro H. exists c, b, p. split; [apply in_or_app; right; left; reflexivity|exact H].
          -- intros (c' & b' & p' & Hi & Hc'). apply in_app_or in Hi as [Hi|Hi].
             ++ exfalso. exact (Hnone _ _ _ Hi).
             ++ destruct Hi as [Hi|[]]. destruct (item_eq _ _ _ _ _ _ _ _ Hi) as (E1 & _ & _ & _); subst c'. exact Hc'.
        * intro H. exists c, b, p. split; [apply in_or_app; right; left; reflexivity|exact (conj H (conj eq_refl eq_refl))].
        * exists c, b, p. apply in_or_app. right. left. reflexivity.
    - intros c' r' b' p' Hi. apply in_app_or in Hi as [Hi|Hi].
      + destruct (Hs2 _ _ _ _ Hi) as (c0 & b0 & p0 & Hin). exists c0, b0, p0. apply in_or_app. left. exact Hin.
      + destruct Hi as [Hi|[]]. destruct (item_eq _ _ _ _ _ _ _ _ Hi) as (E1 & E2 & E3 & E4); subst c' r' b' p'. exists c, b, p. apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma merge_n_step_some l c r b p pre c0 b0 p0 post :
    SpecN (pre ++ (r, (c0, b0, p0)) :: post) l -> ~ In r (map fst pre) ->
    SpecN (pre ++ (r, (eOr c c0, SITE c b b0, SITE c p p0)) :: post) (l ++ [(c, r, b, p)]).
  Proof.
    intros (Hnd & Hs1 & Hs2) Hpre.
    assert (Hpost: ~ In r (map fst post)).
    { rewrite map_app in Hnd. cbn [map fst] in Hnd. apply NoDup_remove_2 in Hnd. intro Hi. apply Hnd. apply in_or_app. right. exact Hi. }
    assert (Hold: In (r, (c0, b0, p0)) (pre ++ (r, (c0, b0, p0)) :: post)) by (apply in_or_app; right; left; reflexivity).
    destruct (Hs1 _ Hold) as (A & B & C).
    refine (conj _ (conj _ _)).
    - rewrite map_app in Hnd |- *. cbn [map fst] in Hnd |- *. exact Hnd.
    - intros [r1 [[c1 b1] p1]] Hin. apply in_app_or in Hin as [Hin|Hin].
      + assert (Hne: r1 <> r) by (intro E; subst r1; apply Hpre; rewrite in_map_iff; exists (r, (c1, b1, p1)); split; [reflexivity|exact Hin]).
        apply entok_app; [exact Hne|exact (Hs1 _ (in_or_app _ _ _ (or_introl Hin)))].
      + destruct Hin as [Hin|Hin].
        * destruct (ent_eq _ _ _ _ _ _ _ _ Hin) as (E1 & E2 & E3 & E4); subst r1 c1 b1 p1. refine (conj _ (conj _ _)).
          -- cbn [den]. unfold evalBinBool. cbn. split.
             ++ intro Hq. destruct (Bool.orb_true_elim _ _ Hq) as [Hc|Hc0].
                ** exists c, b, p. split; [apply in_or_app; right; left; reflexivity|exact Hc].
                ** destruct (proj1 A Hc0) as (c' & b' & p' & Hi & Hc'). exists c', b', p'. split; [apply in_or_app; left; exact Hi|exact Hc'].
             ++ intros (c' & b' & p' & Hi & Hc'). apply in_app_or in Hi as [Hi|Hi].
                ** apply Bool.orb_true_iff. right. apply (proj2 A). exists c', b', p'. split; assumption.
                ** destruct Hi as [Hi|[]]. destruct (item_eq _ _ _ _ _ _ _ _ Hi) as (E1 & _ & _ & _); subst c'. apply Bool.orb_true_iff. left. exact Hc'.
          -- intro Hq. cbn [den] in Hq |- *. unfold evalBinBool in Hq. cbn in Hq.
             destruct (den rho c) eqn:Hc.
             ++ exists c, b, p. split; [apply in_or_app; right; left; reflexivity|exact (conj Hc (conj eq_refl eq_refl))].
             ++ cbn in Hq. destruct (B Hq) as (c' & b' & p' & Hi & Hc' & Hb & Hp). exists c', b', p'. split; [apply in_or_app; left; exact Hi|repeat split; assumption].
          -- exists c, b, p. apply in_or_app. right. left. reflexivity.
        * assert (Hne: r1 <> r) by (intro E; subst r1; apply Hpost; rewrite in_map_iff; exists (r, (c1, b1, p1)); split; [reflexivity|exact Hin]).
          apply entok_app; [exact Hne|exact (Hs1 _ (in_or_app _ _ _ (or_intror (List.in_cons _ _ _ Hin))))].
    - intros c' r' b' p' Hi. apply in_app_or in Hi as [Hi|Hi].
      + destruct (Hs2 _ _ _ _ Hi) as (c1 & b1 & p1 & Hin). apply in_app_or in Hin as [Hin|Hin].
        * exists c1, b1, p1. apply in_or_app. left. exact Hin.
        * destruct Hin as [Hin|Hin].
          -- destruct (ent_eq _ _ _ _ _ _ _ _ Hin) as (E1 & E2 & E3 & E4); subst r' c1 b1 p1. exists (eOr c c0), (SITE c b b0), (SITE c p p0). apply in_or_app. right. left. reflexivity.
          -- exists c1, b1, p1. apply in_or_app. right. right. exact Hin.
      + destruct Hi as [Hi|[]]. destruct (item_eq _ _ _ _ _ _ _ _ Hi) as (E1 & E2 & E3 & E4); subst c' r' b' p'.
        exists (eOr c c0), (SITE c b b0), (SITE c p p0). apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma merge_n_one_spec l c r b p acc :
    SpecN acc l -> SpecN (merge_n_one c r b p acc) (l ++ [(c, r, b, p)]).
  Proof.
    intros Hs. destruct (in_dec String.string_dec r (map fst acc)) as [Hin|Hn].
    - destruct (in_split_first_n r acc Hin) as (pre & c0 & b0 & p0 & post & E & Hpre).
      subst acc. rewrite (mn_some c r b p pre c0 b0 p0 post Hpre). apply merge_n_step_some; assumption.
    - rewrite mn_none by exact Hn. apply merge_n_step_none; assumption.
  Qed.

  Definition nconv (x : BExp * string * bool * SExp (Bit 32)) : NItem :=
    let '(c, r, b, p) := x in (c, r, (SConst (ConstBool b) : BExp), p).

  Lemma merge_nwrites_spec lrest : forall acc ldone,
    SpecN acc (map nconv ldone) ->
    SpecN (merge_nwrites lrest acc) (map nconv (ldone ++ lrest)).
  Proof.
    induction lrest as [|[[[c r] b] p] l' IH]; intros acc ldone Hs; cbn [merge_nwrites].
    - rewrite app_nil_r. exact Hs.
    - pose proof (IH (merge_n_one c r (SConst (ConstBool b)) p acc) (ldone ++ [(c, r, b, p)])) as R.
      rewrite <- app_assoc in R. cbn [app] in R. apply R.
      rewrite map_app. cbn [map nconv]. apply merge_n_one_spec. exact Hs.
  Qed.

  (** Théorème : la fusion des écritures natives, [l] étant la liste des écritures (validité constante). *)
  Theorem merge_nwrites_sound l : SpecN (merge_nwrites l []) (map nconv l).
  Proof.
    pose proof (merge_nwrites_spec l [] []) as R. cbn [app map] in R. apply R.
    refine (conj (NoDup_nil _) (conj _ _)); [intros e []|intros c' r b' p' []].
  Qed.

  Lemma SpecN_rev acc l : SpecN acc l -> SpecN (rev acc) l.
  Proof.
    intros (Hnd & Hs1 & Hs2). refine (conj _ (conj _ _)).
    - rewrite map_rev. apply NoDup_rev. exact Hnd.
    - intros e Hin. apply Hs1. exact (proj2 (in_rev acc _) Hin).
    - intros c' r b' p' Hi. destruct (Hs2 _ _ _ _ Hi) as (c & b & p & Hin). exists c, b, p. exact (proj1 (in_rev acc _) Hin).
  Qed.
End Spec.
