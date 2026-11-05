(** T3, étape 3 (§5.10), palier 3d : l'ordre des éléments de [vec_elems] (entrelacement des moitiés d'un [Vec]) est
    celui de [evalVec] : le [j]-ième élément est la valeur à l'indice [natToWord m j]. *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics.
Require Import fid.FidSym.
Import ListNotations.

Lemma interleave_nth {A} (l1 l2: list A) : length l1 = length l2 -> forall j d, (j < 2 * length l1)%nat ->
  nth j (interleave l1 l2) d = if Nat.odd j then nth (j / 2) l2 d else nth (j / 2) l1 d.
Proof.
  revert l2. induction l1 as [|x r1 IH]; intros l2 Hl j d Hj; [cbn in Hj; lia|].
  destruct l2 as [|y r2]; [cbn in Hl; lia|]. cbn [length] in Hl, Hj. cbn [interleave].
  destruct j as [|[|j']].
  - reflexivity.
  - reflexivity.
  - cbn [nth]. rewrite (IH r2 ltac:(lia) j' d ltac:(lia)).
    replace (S (S j') / 2)%nat with (S (j' / 2)) by lia.
    rewrite Nat.odd_succ, Nat.even_succ. cbn [nth]. reflexivity.
Qed.

Lemma vec_elems_len {A n} (v: Vec A n) : length (vec_elems v) = Nat.pow 2 n.
Proof.
  induction v as [a|n v1 IH1 v2 IH2]; cbn [vec_elems]; [reflexivity|].
  assert (Hi: forall l1 l2: list A, length (interleave l1 l2) = length l1 + length l2).
  { intro l1. induction l1 as [|x r IH]; intros l2.
    - cbn [interleave length]. reflexivity.
    - destruct l2 as [|y r2].
      + cbn [interleave]. rewrite app_nil_r. cbn [length]. lia.
      + cbn [interleave length]. rewrite IH. cbn [length]. lia. }
  rewrite Hi, IH1, IH2. rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma zodd_nat j : Z.odd (Z.of_nat j) = Nat.odd j /\ Z.even (Z.of_nat j) = Nat.even j.
Proof.
  induction j as [|j [IH1 IH2]]; [split; reflexivity|].
  rewrite Nat2Z.inj_succ, Z.odd_succ, Z.even_succ, Nat.odd_succ, Nat.even_succ. split; assumption.
Qed.

Lemma nat_lt_pow2 n j : (j < 2 ^ n)%nat -> (Z.of_nat j < 2 ^ Z.of_nat n)%Z.
Proof. intro H. apply Nat2Z.inj_lt in H. rewrite Nat2Z.inj_pow in H. exact H. Qed.

Lemma natToWord_odd n j : (j < 2 ^ (S n))%nat -> whd (natToWord (S n) j) = Nat.odd j.
Proof.
  intro H. rewrite whd_eqn, unsigned_natToWord. rewrite Z.mod_small.
  - apply (proj1 (zodd_nat j)).
  - split; [lia|]. apply nat_lt_pow2. exact H.
Qed.

Lemma natToWord_tl n j : (j < 2 ^ (S n))%nat -> wtl (natToWord (S n) j) = natToWord n (j / 2).
Proof.
  intro H. apply Zmod.unsigned_inj. rewrite unsigned_wtl, !unsigned_natToWord.
  rewrite Z.mod_small by (split; [lia|]; apply nat_lt_pow2; exact H).
  rewrite Nat2Z.inj_div. cbn [Z.of_nat Pos.of_succ_nat Pos.to_nat]. 
  rewrite Z.mod_small; [reflexivity|]. split; [apply Z.div_pos; lia|].
  assert (Hj: (Z.of_nat j < 2 ^ Z.of_nat (S n))%Z) by (apply nat_lt_pow2; exact H).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hj by lia.
  apply Z.div_lt_upper_bound; lia.
Qed.

Lemma vec_elems_nth {A n} (v: Vec A n) (d: A) :
  forall j, (j < 2 ^ n)%nat -> nth j (vec_elems v) d = evalVec v (natToWord n j).
Proof.
  induction v as [a|n v1 IH1 v2 IH2]; intros j Hj.
  - cbn [vec_elems]. cbn [Nat.pow] in Hj. assert (j = 0)%nat by lia. subst. reflexivity.
  - cbn [vec_elems]. cbn [evalVec].
    pose proof (vec_elems_len v1) as L1. pose proof (vec_elems_len v2) as L2.
    pose proof (natToWord_odd n j Hj) as Ho. pose proof (natToWord_tl n j Hj) as Ht.
    rewrite Ho, Ht.
    assert (Hm: (j / 2 < 2 ^ n)%nat) by (rewrite Nat.pow_succ_r' in Hj; lia).
    assert (Hlen: length (vec_elems v1) = length (vec_elems v2)) by lia.
    rewrite (interleave_nth _ _ Hlen j d ltac:(lia)).
    destruct (Nat.odd j); [apply IH2|apply IH1]; exact Hm.
Qed.

(** Version générique : deux listes de longueur [2^m] décrites par des fonctions de mots s'entrelacent en la liste
    décrite par la fonction du [Vec] suivant. *)
Lemma interleave_word {A} m (l1 l2: list A) (f1 f2: word m -> A) (d: A) :
  length l1 = Nat.pow 2 m -> length l2 = Nat.pow 2 m ->
  (forall j, (j < 2 ^ m)%nat -> nth j l1 d = f1 (natToWord m j)) ->
  (forall j, (j < 2 ^ m)%nat -> nth j l2 d = f2 (natToWord m j)) ->
  forall j, (j < 2 ^ (S m))%nat ->
    nth j (interleave l1 l2) d =
    (if whd (natToWord (S m) j) then f2 (wtl (natToWord (S m) j)) else f1 (wtl (natToWord (S m) j))).
Proof.
  intros L1 L2 H1 H2 j Hj.
  pose proof (natToWord_odd m j Hj) as Ho. pose proof (natToWord_tl m j Hj) as Ht. rewrite Ho, Ht.
  assert (Hj2: (j < 2 * 2 ^ m)%nat) by (rewrite Nat.pow_succ_r' in Hj; lia).
  assert (Hm: (j / 2 < 2 ^ m)%nat) by lia.
  assert (Hlen: length l1 = length l2) by lia. assert (Hb: (j < 2 * length l1)%nat) by lia.
  rewrite (interleave_nth l1 l2 Hlen j d Hb).
  destruct (Nat.odd j); [apply H2|apply H1]; exact Hm.
Qed.

Lemma interleave_len {A} (l1 l2: list A) : length (interleave l1 l2) = length l1 + length l2.
Proof.
  revert l2. induction l1 as [|x r IH]; intros l2.
  - cbn [interleave length]. reflexivity.
  - destruct l2 as [|y r2].
    + cbn [interleave]. rewrite app_nil_r. cbn [length]. lia.
    + cbn [interleave length]. rewrite IH. cbn [length]. lia.
Qed.

Lemma interleave_map {A B} (f: A -> B) (l1 l2: list A) : map f (interleave l1 l2) = interleave (map f l1) (map f l2).
Proof.
  revert l2. induction l1 as [|x r IH]; intros l2.
  - cbn [interleave map]. reflexivity.
  - destruct l2 as [|y r2].
    + cbn [map interleave]. rewrite !app_nil_r. reflexivity.
    + cbn [interleave map]. rewrite IH. reflexivity.
Qed.
