(** T3, étape 3 (§5.10), palier 4b : la fusion des écritures d'un même registre ([merge_writes] de FidPrint.v) :
    une entrée par registre, sa condition est la disjonction des conditions des écritures de ce registre, sa
    valeur est celle d'une écriture dont la condition est vraie (sous la même sémantique [den]). *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidPrint.
Import ListNotations.
Local Open Scope list_scope.

(** Sans entrée de nom [r] : la fusion ajoute en fin. *)
Lemma mo_none c r k v (acc: list WEnt) :
  ~ In r (map fst acc) -> merge_one c r k v acc = acc ++ [(r, existT _ k (c, v))].
Proof.
  induction acc as [|[r0 [k0 [c0 v0]]] acc' IH]; intro H; cbn [merge_one]; [reflexivity|].
  cbn [map fst In] in H. assert (Hne: String.eqb r0 r = false) by (apply String.eqb_neq; intro E; apply H; left; exact E).
  rewrite Hne. cbn [app]. f_equal. apply IH. intro Hi. apply H. right. exact Hi.
Qed.

(** Première entrée de nom [r] en [pre ++ x :: post] (sans entrée de nom [r] dans [pre]) : fusion en place. *)
Lemma mo_some c r k v pre k0 c0 v0 post (H: k0 = k) :
  ~ In r (map fst pre) ->
  merge_one c r k v (pre ++ (r, existT _ k0 (c0, v0)) :: post) =
  pre ++ (r, existT _ k (eOr c c0, SITE c v (eq_rect k0 SE v0 k H))) :: post.
Proof.
  intro Hn. induction pre as [|[r1 [k1 [c1 v1]]] pre' IH]; cbn [app merge_one].
  - rewrite String.eqb_refl. subst k0. destruct (decKind k k) as [E|N]; [|exfalso; apply N; reflexivity].
    f_equal. f_equal. f_equal. f_equal.
    rewrite <- (Eqdep_dec.eq_rect_eq_dec decKind). rewrite <- (Eqdep_dec.eq_rect_eq_dec decKind). reflexivity.
  - cbn [map fst In] in Hn. assert (Hne: String.eqb r1 r = false) by (apply String.eqb_neq; intro E; apply Hn; left; exact E).
    rewrite Hne. f_equal. apply IH. intro Hi. apply Hn. right. exact Hi.
Qed.

Section Spec.
  Variable rho : forall k, string -> type k.

  Definition Item := (BExp * string * { k : Kind & SE k })%type.

  Definition Hkind (l: list Item) : Prop :=
    forall c1 c2 r k1 k2 v1 v2, In (c1, r, existT (fun k => SE k) k1 v1) l ->
      In (c2, r, existT (fun k => SE k) k2 v2) l -> k1 = k2.

  Definition SpecAcc (acc: list WEnt) (l: list Item) : Prop :=
    NoDup (map fst acc) /\
    (forall r k c v, In (r, existT _ k (c, v)) acc ->
       ((den rho c = true <-> exists c' k' v', In (c', r, existT (fun k => SE k) k' v') l /\ den rho c' = true) /\
        (den rho c = true -> exists c' v', In (c', r, existT (fun k => SE k) k v') l /\ den rho c' = true /\ den rho v = den rho v') /\
        (exists c' v', In (c', r, existT (fun k => SE k) k v') l))) /\
    (forall c' r k' v', In (c', r, existT (fun k => SE k) k' v') l -> exists k c v, In (r, existT _ k (c, v)) acc).

  Lemma in_split_first (r: string) (acc: list WEnt) :
    In r (map fst acc) -> exists pre k0 c0 v0 post,
      acc = pre ++ (r, existT _ k0 (c0, v0)) :: post /\ ~ In r (map fst pre).
  Proof.
    induction acc as [|[r1 [k1 [c1 v1]]] acc' IH]; intro H; [destruct H|].
    cbn [map fst In] in H. destruct (String.string_dec r1 r) as [E|N].
    - subst r1. exists [], k1, c1, v1, acc'. cbn. split; [reflexivity|intro Hn; exact Hn].
    - destruct H as [H|H]; [exfalso; apply N; exact H|].
      destruct (IH H) as (pre & k0 & c0 & v0 & post & E & Hn).
      exists ((r1, existT _ k1 (c1, v1)) :: pre), k0, c0, v0, post. split.
      + cbn [app]. rewrite E. reflexivity.
      + cbn [map fst In]. intros [H1|H1]; [apply N; exact H1|apply Hn; exact H1].
  Qed.

  Lemma went_inj (r: string) k (c: BExp) (v: SE k) (r1: string) k1 (c1: BExp) (v1: SE k1) :
    (r, existT (fun k => (BExp * SE k)%type) k (c, v)) = (r1, existT (fun k => (BExp * SE k)%type) k1 (c1, v1)) ->
    r = r1 /\ k = k1 /\ (forall (E: k = k1), eq_rect k SE v k1 E = v1 /\ c = c1).
  Proof.
    intro H. pose proof (f_equal fst H) as E1. cbn in E1. pose proof (f_equal snd H) as E2. cbn in E2.
    pose proof (f_equal (@projT1 _ _) E2) as Ek. cbn in Ek. refine (conj E1 (conj Ek _)). intro E. subst k1.
    apply (Eqdep_dec.inj_pair2_eq_dec _ decKind) in E2. injection E2 as <- <-.
    split; [|reflexivity]. rewrite <- (Eqdep_dec.eq_rect_eq_dec decKind). reflexivity.
  Qed.

  Lemma item_inj (c: BExp) (r: string) k (v: SE k) (c': BExp) (r': string) k' (v': SE k') :
    (c, r, existT (fun k => SE k) k v) = (c', r', existT (fun k => SE k) k' v') ->
    c = c' /\ r = r' /\ k = k' /\ (forall (E: k = k'), eq_rect k SE v k' E = v').
  Proof.
    intro H. pose proof (f_equal (fun x => fst (fst x)) H) as E1. cbn in E1.
    pose proof (f_equal (fun x => snd (fst x)) H) as E2. cbn in E2.
    pose proof (f_equal snd H) as E3. cbn in E3. pose proof (f_equal (@projT1 _ _) E3) as Ek. cbn in Ek.
    refine (conj E1 (conj E2 (conj Ek _))). intro E. subst k'.
    apply (Eqdep_dec.inj_pair2_eq_dec _ decKind) in E3. subst v'.
    rewrite <- (Eqdep_dec.eq_rect_eq_dec decKind). reflexivity.
  Qed.

  Lemma nodup_snoc {A} (l: list A) x : NoDup l -> ~ In x l -> NoDup (l ++ [x]).
  Proof.
    induction l as [|y r IH]; cbn [app]; intros Hn Hx.
    - constructor; [intros []|constructor].
    - inversion Hn as [|? ? Hy Hr]; subst. constructor.
      + intro Hi. apply in_app_or in Hi as [Hi|Hi]; [exact (Hy Hi)|]. destruct Hi as [Hi|[]]. apply Hx. left. symmetry. exact Hi.
      + apply IH; [exact Hr|]. intro Hi. apply Hx. right. exact Hi.
  Qed.

  Lemma merge_step_none l c r k v acc :
    SpecAcc acc l -> ~ In r (map fst acc) ->
    SpecAcc (acc ++ [(r, existT _ k (c, v))]) (l ++ [(c, r, existT (fun k => SE k) k v)]).
  Proof.
    intros (Hnd & Hs1 & Hs2) Hn.
    assert (Hnone: forall c' k' v', ~ In (c', r, existT (fun k => SE k) k' v') l).
    { intros c' k' v' Hi. destruct (Hs2 _ _ _ _ Hi) as (k0 & c0 & v0 & Hin).
      apply Hn. rewrite in_map_iff. exists (r, existT _ k0 (c0, v0)). split; [reflexivity|exact Hin]. }
    refine (conj _ (conj _ _)).
    - rewrite map_app. cbn [map fst]. apply nodup_snoc; assumption.
    - intros r1 k1 c1 v1 Hin. apply in_app_or in Hin as [Hin|Hin].
      + destruct (Hs1 _ _ _ _ Hin) as (A & B & C).
        assert (Hne: r1 <> r) by (intro E; subst r1; apply Hn; rewrite in_map_iff; exists (r, existT _ k1 (c1, v1)); split; [reflexivity|exact Hin]).
        refine (conj _ (conj _ _)).
        * split; intro H.
          -- destruct (proj1 A H) as (c' & k' & v' & Hi & Hc'). exists c', k', v'. split; [apply in_or_app; left; exact Hi|exact Hc'].
          -- destruct H as (c' & k' & v' & Hi & Hc'). apply in_app_or in Hi as [Hi|Hi].
             ++ apply (proj2 A). exists c', k', v'. split; assumption.
             ++ destruct Hi as [Hi|[]]. destruct (item_inj _ _ _ _ _ _ _ _ Hi) as (_ & E2 & _). exfalso. apply Hne. symmetry. exact E2.
        * intro H. destruct (B H) as (c' & v' & Hi & Hc' & Hv'). exists c', v'. split; [apply in_or_app; left; exact Hi|split; assumption].
        * destruct C as (c' & v' & Hi). exists c', v'. apply in_or_app. left. exact Hi.
      + destruct Hin as [Hin|[]]. destruct (went_inj _ _ _ _ _ _ _ _ Hin) as (E1 & Ek & Ev). subst r1 k1.
        destruct (Ev eq_refl) as [Ev1 Ec]. cbn in Ev1. subst c1 v1.
        refine (conj _ (conj _ _)).
        * split.
          -- intro H. exists c, k, v. split; [apply in_or_app; right; left; reflexivity|exact H].
          -- intros (c' & k' & v' & Hi & Hc'). apply in_app_or in Hi as [Hi|Hi].
             ++ exfalso. exact (Hnone _ _ _ Hi).
             ++ destruct Hi as [Hi|[]]. destruct (item_inj _ _ _ _ _ _ _ _ Hi) as (E3 & _). subst c'. exact Hc'.
        * intro H. exists c, v. split; [apply in_or_app; right; left; reflexivity|split; [exact H|reflexivity]].
        * exists c, v. apply in_or_app. right. left. reflexivity.
    - intros c' r' k' v' Hi. apply in_app_or in Hi as [Hi|Hi].
      + destruct (Hs2 _ _ _ _ Hi) as (k0 & c0 & v0 & Hin). exists k0, c0, v0. apply in_or_app. left. exact Hin.
      + destruct Hi as [Hi|[]]. destruct (item_inj _ _ _ _ _ _ _ _ Hi) as (E1 & E2 & Ek & Ev). subst c' r' k'.
        specialize (Ev eq_refl). cbn in Ev. subst v'. exists k, c, v. apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma merge_step_some l c r k v pre k0 c0 v0 post (H: k0 = k) :
    SpecAcc (pre ++ (r, existT _ k0 (c0, v0)) :: post) l -> ~ In r (map fst pre) ->
    SpecAcc (pre ++ (r, existT _ k (eOr c c0, SITE c v (eq_rect k0 SE v0 k H))) :: post)
            (l ++ [(c, r, existT (fun k => SE k) k v)]).
  Proof.
    intros (Hnd & Hs1 & Hs2) Hpre. subst k0.
    assert (Hpost: ~ In r (map fst post)).
    { rewrite map_app in Hnd. cbn [map fst] in Hnd. apply NoDup_remove_2 in Hnd. intro Hi. apply Hnd. apply in_or_app. right. exact Hi. }
    assert (Hold: In (r, existT _ k (c0, v0)) (pre ++ (r, existT _ k (c0, v0)) :: post)) by (apply in_or_app; right; left; reflexivity).
    destruct (Hs1 _ _ _ _ Hold) as (A & B & C).
    assert (Hev: eq_rect k SE v0 k eq_refl = v0) by reflexivity.
    refine (conj _ (conj _ _)).
    - rewrite map_app in Hnd |- *. cbn [map fst] in Hnd |- *. exact Hnd.
    - intros r1 k1 c1 v1 Hin. apply in_app_or in Hin as [Hin|Hin].
      + (* entrée de pre *)
        destruct (Hs1 _ _ _ _ (in_or_app _ _ _ (or_introl Hin))) as (A1 & B1 & C1).
        assert (Hne: r1 <> r) by (intro E; subst r1; apply Hpre; rewrite in_map_iff; exists (r, existT _ k1 (c1, v1)); split; [reflexivity|exact Hin]).
        refine (conj _ (conj _ _)).
        * split; intro Hq.
          -- destruct (proj1 A1 Hq) as (c' & k' & v' & Hi & Hc'). exists c', k', v'. split; [apply in_or_app; left; exact Hi|exact Hc'].
          -- destruct Hq as (c' & k' & v' & Hi & Hc'). apply in_app_or in Hi as [Hi|Hi].
             ++ apply (proj2 A1). exists c', k', v'. split; assumption.
             ++ destruct Hi as [Hi|[]]. destruct (item_inj _ _ _ _ _ _ _ _ Hi) as (_ & E2 & _). exfalso. apply Hne. symmetry. exact E2.
        * intro Hq. destruct (B1 Hq) as (c' & v' & Hi & Hc' & Hv'). exists c', v'. split; [apply in_or_app; left; exact Hi|split; assumption].
        * destruct C1 as (c' & v' & Hi). exists c', v'. apply in_or_app. left. exact Hi.
      + destruct Hin as [Hin|Hin].
        * (* entrée fusionnée *)
          destruct (went_inj _ _ _ _ _ _ _ _ Hin) as (E1 & Ek & Ev). subst r1 k1.
          destruct (Ev eq_refl) as [Ev1 Ec]. cbn in Ev1. subst c1 v1.
          refine (conj _ (conj _ _)).
          -- cbn [den]. unfold evalBinBool. cbn. split.
             ++ intro Hq. destruct (Bool.orb_true_elim _ _ Hq) as [Hc|Hc0].
                ** exists c, k, v. split; [apply in_or_app; right; left; reflexivity|exact Hc].
                ** destruct (proj1 A Hc0) as (c' & k' & v' & Hi & Hc'). exists c', k', v'. split; [apply in_or_app; left; exact Hi|exact Hc'].
             ++ intros (c' & k' & v' & Hi & Hc'). apply in_app_or in Hi as [Hi|Hi].
                ** apply Bool.orb_true_iff. right. apply (proj2 A). exists c', k', v'. split; assumption.
                ** destruct Hi as [Hi|[]]. destruct (item_inj _ _ _ _ _ _ _ _ Hi) as (E3 & _). subst c'. apply Bool.orb_true_iff. left. exact Hc'.
          -- intro Hq. cbn [den]. unfold evalBinBool in Hq. cbn in Hq. cbn [den] in Hq |- *.
             destruct (den rho c) eqn:Hc.
             ++ exists c, v. split; [apply in_or_app; right; left; reflexivity|split; [exact Hc|reflexivity]].
             ++ cbn in Hq. destruct (B Hq) as (c' & v' & Hi & Hc' & Hv'). exists c', v'. split; [apply in_or_app; left; exact Hi|split; [exact Hc'|]].
                try rewrite Hev. exact Hv'.
          -- exists c, v. apply in_or_app. right. left. reflexivity.
        * (* entrée de post *)
          destruct (Hs1 _ _ _ _ (in_or_app _ _ _ (or_intror (List.in_cons _ _ _ Hin)))) as (A1 & B1 & C1).
          assert (Hne: r1 <> r) by (intro E; subst r1; apply Hpost; rewrite in_map_iff; exists (r, existT _ k1 (c1, v1)); split; [reflexivity|exact Hin]).
          refine (conj _ (conj _ _)).
          -- split; intro Hq.
             ++ destruct (proj1 A1 Hq) as (c' & k' & v' & Hi & Hc'). exists c', k', v'. split; [apply in_or_app; left; exact Hi|exact Hc'].
             ++ destruct Hq as (c' & k' & v' & Hi & Hc'). apply in_app_or in Hi as [Hi|Hi].
                ** apply (proj2 A1). exists c', k', v'. split; assumption.
                ** destruct Hi as [Hi|[]]. destruct (item_inj _ _ _ _ _ _ _ _ Hi) as (_ & E2 & _). exfalso. apply Hne. symmetry. exact E2.
          -- intro Hq. destruct (B1 Hq) as (c' & v' & Hi & Hc' & Hv'). exists c', v'. split; [apply in_or_app; left; exact Hi|split; assumption].
          -- destruct C1 as (c' & v' & Hi). exists c', v'. apply in_or_app. left. exact Hi.
    - intros c' r' k' v' Hi. apply in_app_or in Hi as [Hi|Hi].
      + destruct (Hs2 _ _ _ _ Hi) as (k1 & c1 & v1 & Hin). apply in_app_or in Hin as [Hin|Hin].
        * exists k1, c1, v1. apply in_or_app. left. exact Hin.
        * destruct Hin as [Hin|Hin].
          -- destruct (went_inj _ _ _ _ _ _ _ _ Hin) as (E1 & Ek & Ev). subst r' k1.
             exists k, (eOr c c0), (SITE c v (eq_rect k SE v0 k eq_refl)). apply in_or_app. right. left. reflexivity.
          -- exists k1, c1, v1. apply in_or_app. right. right. exact Hin.
      + destruct Hi as [Hi|[]]. destruct (item_inj _ _ _ _ _ _ _ _ Hi) as (E1 & E2 & Ek & Ev). subst c' r' k'.
        exists k, (eOr c c0), (SITE c v (eq_rect k SE v0 k eq_refl)). apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma merge_one_spec l c r k v acc :
    Hkind (l ++ [(c, r, existT (fun k => SE k) k v)]) -> SpecAcc acc l ->
    SpecAcc (merge_one c r k v acc) (l ++ [(c, r, existT (fun k => SE k) k v)]).
  Proof.
    intros HK Hs. destruct (in_dec String.string_dec r (map fst acc)) as [Hin|Hn].
    - destruct (in_split_first r acc Hin) as (pre & k0 & c0 & v0 & post & E & Hpre).
      destruct Hs as (Hnd & Hs1 & Hs2) eqn:Hs0.
      assert (Hold: In (r, existT _ k0 (c0, v0)) acc) by (rewrite E; apply in_or_app; right; left; reflexivity).
      destruct (Hs1 _ _ _ _ Hold) as (_ & _ & (c' & v' & Hi)).
      assert (Hk0: k0 = k).
      { apply (HK c' c r k0 k v' v); apply in_or_app; [left; exact Hi|right; left; reflexivity]. }
      subst acc. rewrite (mo_some c r k v pre k0 c0 v0 post Hk0 Hpre). apply merge_step_some; [|exact Hpre].
      exact (conj Hnd (conj Hs1 Hs2)).
    - rewrite mo_none by exact Hn. apply merge_step_none; assumption.
  Qed.

  Lemma Hkind_incl (l1 l2: list Item) : (forall x, In x l1 -> In x l2) -> Hkind l2 -> Hkind l1.
  Proof. intros Hi HK c1 c2 r k1 k2 v1 v2 H1 H2. exact (HK c1 c2 r k1 k2 v1 v2 (Hi _ H1) (Hi _ H2)). Qed.

  Lemma merge_writes_spec lrest : forall acc ldone,
    Hkind (ldone ++ lrest) -> SpecAcc acc ldone -> SpecAcc (merge_writes lrest acc) (ldone ++ lrest).
  Proof.
    induction lrest as [|[[c r] [k v]] l' IH]; intros acc ldone HK Hs; cbn [merge_writes].
    - rewrite app_nil_r. exact Hs.
    - assert (HK': Hkind ((ldone ++ [(c, r, existT (fun k => SE k) k v)]) ++ l')) by (rewrite <- app_assoc; exact HK).
      assert (HK1: Hkind (ldone ++ [(c, r, existT (fun k => SE k) k v)])).
      { eapply Hkind_incl; [|exact HK']. intros x Hx. apply in_or_app. left. exact Hx. }
      pose proof (IH (merge_one c r k v acc) (ldone ++ [(c, r, existT (fun k => SE k) k v)]) HK'
                    (merge_one_spec ldone c r k v acc HK1 Hs)) as R.
      rewrite <- app_assoc in R. exact R.
  Qed.

  Theorem merge_writes_sound l : Hkind l -> SpecAcc (merge_writes l []) l.
  Proof.
    intro HK. pose proof (merge_writes_spec l [] [] HK) as R. cbn [app] in R. apply R.
    refine (conj (NoDup_nil _) (conj _ _)); [intros r k c v []|intros c' r k' v' []].
  Qed.

  (** Le renversement de l'imprimeur ([rev (merge_writes ...)]) conserve la spécification. *)
  Lemma SpecAcc_rev acc l : SpecAcc acc l -> SpecAcc (rev acc) l.
  Proof.
    intros (Hnd & Hs1 & Hs2). refine (conj _ (conj _ _)).
    - rewrite map_rev. apply NoDup_rev. exact Hnd.
    - intros r k c v Hin. apply Hs1. exact (proj2 (in_rev acc _) Hin).
    - intros c' r k' v' Hi. destruct (Hs2 _ _ _ _ Hi) as (k & c & v & Hin). exists k, c, v. exact (proj1 (in_rev acc _) Hin).
  Qed.
End Spec.
