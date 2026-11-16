(** * Lecture après mise à jour d'un vecteur de Sail

    [vec_access_update_dec] : lire l'indice [m'] d'un vecteur dont l'indice [m] a été mis à jour rend la valeur
    écrite si [m = m'], l'ancienne valeur sinon (indices dans les bornes).  Sert aux registres [pmpcfg_n] et
    [pmpaddr_n] (vecteurs de 64 éléments).

    Axiomes : aucun. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List.
From SailStdpp Require Import Base.
Import ListNotations.
Local Open Scope Z_scope.

Lemma nth_list_update {A} (xs: list A) (j: nat) (x: A) (i: nat) (d: A) :
  (j < length xs)%nat -> nth i (list_update xs j x) d = if Nat.eqb i j then x else nth i xs d.
Proof.
  intros Hj. unfold list_update.
  destruct (Nat.eqb_spec i j) as [->|Hne].
  - rewrite app_nth2 by (rewrite length_firstn; lia). rewrite length_firstn.
    replace (Nat.min j (length xs)) with j by lia. rewrite Nat.sub_diag. reflexivity.
  - destruct (Nat.lt_ge_cases i j) as [Hl|Hg].
    + rewrite app_nth1 by (rewrite length_firstn; lia). rewrite nth_firstn. destruct (Nat.ltb_spec i j); [reflexivity | lia].
    + rewrite app_nth2 by (rewrite length_firstn; lia). rewrite length_firstn.
      replace (Nat.min j (length xs)) with j by lia.
      assert (E: (i - j = S (i - j - 1))%nat) by lia. rewrite E. cbn [nth]. rewrite nth_skipn.
      f_equal. lia.
Qed.

Lemma length_list_update {A} (xs: list A) (j: nat) (x: A) : (j < length xs)%nat -> length (list_update xs j x) = length xs.
Proof.
  intros Hj. unfold list_update. rewrite length_app, length_firstn, length_cons, length_skipn. lia.
Qed.

Lemma vec_access_update_dec {T n} `{Inhabited T} (v: vec T n) (m m': Z) (t: T) :
  0 <= m < n -> 0 <= m' < n ->
  vec_access_dec (vec_update_dec v m t) m' = if Z.eqb m m' then t else vec_access_dec v m'.
Proof.
  intros Hm Hm'. unfold vec_update_dec.
  destruct (sumbool_of_bool (0 <=? m <? n)) as [e|e]; [|exfalso; apply Bool.not_true_iff_false in e; apply e; lia].
  cbn [projT1]. unfold vec_access_dec, access_list_dec, access_list_inc, update_list_dec, update_list_inc, length_list.
  pose proof (projT2 v) as Hlen. destruct v as [l Hl]. cbn [projT1] in *. cbn [projT2] in Hlen.
  assert (Hlen' : Z.of_nat (length l) = n) by lia.
  rewrite length_list_update by lia.
  replace (Z.of_nat (length l) - 1 - m' <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (Z.of_nat (length l) - 1 - m <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite nth_list_update by lia.
  destruct (Z.eqb_spec m m') as [->|Hne].
  - rewrite Nat.eqb_refl. reflexivity.
  - assert (Hn : Nat.eqb (Z.to_nat (Z.of_nat (length l) - 1 - m')) (Z.to_nat (Z.of_nat (length l) - 1 - m)) = false).
    { apply Nat.eqb_neq. intros E. apply Hne. lia. }
    rewrite Hn. reflexivity.
Qed.
