(** Extraction et remplacement d'un élément dans un tableau (bedrock2 [array]) d'éléments
    quelconques : [array_split] sort le n-ième élément, [array_setn] décrit le tableau où il est
    remplacé. *)
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require Import bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
From Stdlib Require Import List ZArith Lia Zmod.Bits.
Import ListNotations.
Local Open Scope Z_scope.

Section KArr.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {T : Type} (el : word -> T -> mem -> Prop) (sz : word).

  Definition setn (n : nat) (v : T) (xs : list T) : list T := firstn n xs ++ v :: skipn (S n) xs.

  (** Adresse du n-ième élément. *)
  Definition addr_at (s : word) (n : nat) : word :=
    Zmod.add s (Zmod.of_Z (2 ^ 32) (Zmod.unsigned sz * Z.of_nat n)).

  Lemma split_nth (d : T) : forall n xs, (n < length xs)%nat -> xs = firstn n xs ++ nth n xs d :: skipn (S n) xs.
  Proof.
    induction n as [|n IH]; intros xs H; destruct xs as [|a l]; cbn in H |- *; try lia.
    - reflexivity.
    - f_equal. apply IH. lia.
  Qed.

  Lemma array_setn s n v xs :
    (n < length xs)%nat ->
    Lift1Prop.iff1 (array el sz s (setn n v xs))
      (sep (array el sz s (firstn n xs))
           (sep (el (addr_at s n) v)
                (array el sz (Zmod.add (addr_at s n) sz) (skipn (S n) xs)))).
  Proof.
    intros H. unfold setn.
    rewrite (array_append el sz (firstn n xs) (v :: skipn (S n) xs) s).
    rewrite array_cons. rewrite length_firstn.
    replace (Nat.min n (length xs)) with n by lia.
    reflexivity.
  Qed.

  Lemma array_split (d : T) s n xs :
    (n < length xs)%nat ->
    Lift1Prop.iff1 (array el sz s xs)
      (sep (array el sz s (firstn n xs))
           (sep (el (addr_at s n) (nth n xs d))
                (array el sz (Zmod.add (addr_at s n) sz) (skipn (S n) xs)))).
  Proof.
    intros H. rewrite <-(array_setn s n (nth n xs d) xs H).
    unfold setn. rewrite <-(split_nth d n xs H). reflexivity.
  Qed.

  (** « Lentille » : le n-ième élément et le reste du tableau, avec la façon de remplacer l'élément. *)
  Lemma array_lens (d : T) s n xs R m :
    (n < length xs)%nat ->
    (sep (array el sz s xs) R) m ->
    exists Rest,
      (sep (el (addr_at s n) (nth n xs d)) Rest) m /\
      forall m' v, (sep (el (addr_at s n) v) Rest) m' -> (sep (array el sz s (setn n v xs)) R) m'.
  Proof.
    intros Hn Hm.
    exists (sep (array el sz s (firstn n xs))
                (sep (array el sz (Zmod.add (addr_at s n) sz) (skipn (S n) xs)) R)). split.
    - seprewrite_in (array_split d s n xs Hn) Hm. ecancel_assumption.
    - intros m' v Hm'. seprewrite (array_setn s n v xs Hn). ecancel_assumption.
  Qed.
End KArr.
