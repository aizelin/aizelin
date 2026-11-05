(** Égalité décidable sur les [Kind] de Kami (Kami fournit aussi [decKind] dans Syntax.v ; cette version a été écrite avant de le repérer), nécessaire pour construire la valuation
    d'une trace (FidConv.v) sans axiome classique. *)

From Coq Require Import String List Arith PeanoNat.
Require Import Kami.Syntax Kami.Lib.Struct.

Definition kind_tag (k: Kind) : nat :=
  match k with Bool => 0 | Bit _ => 1 | Vector _ _ => 2 | @Struct _ _ => 3 | Array _ _ => 4 end.
Lemma ne_tag k1 k2 : kind_tag k1 <> kind_tag k2 -> k1 <> k2.
Proof. intros H E. apply H. rewrite E. reflexivity. Qed.
Lemma bit_ne n1 n2 : n1 <> n2 -> Bit n1 <> Bit n2. Proof. intros N H. apply N. congruence. Qed.
Lemma vec_ne_n a1 a2 n1 n2 : n1 <> n2 -> Vector a1 n1 <> Vector a2 n2. Proof. intros N H. apply N. congruence. Qed.
Lemma vec_ne_k a1 a2 n1 n2 : a1 <> a2 -> Vector a1 n1 <> Vector a2 n2. Proof. intros N H. apply N. congruence. Qed.
Lemma arr_ne_n a1 a2 n1 n2 : n1 <> n2 -> Array a1 n1 <> Array a2 n2. Proof. intros N H. apply N. congruence. Qed.
Lemma arr_ne_k a1 a2 n1 n2 : a1 <> a2 -> Array a1 n1 <> Array a2 n2. Proof. intros N H. apply N. congruence. Qed.
Lemma struct_ne_n n1 n2 v1 v2 : n1 <> n2 -> @Struct n1 v1 <> @Struct n2 v2. Proof. intros N H. apply N. congruence. Qed.
Lemma struct_ne_v n v1 v2 : v1 <> v2 -> @Struct n v1 <> @Struct n v2.
Proof. intros N H. apply N. inversion H as [[H1]]. apply Eqdep.EqdepTheory.inj_pair2 in H1. exact H1. Qed.
Lemma attr_ne_name (h h': Attribute Kind) m (t t': Vector.t (Attribute Kind) m) :
  attrName h <> attrName h' -> Vector.cons _ h m t <> Vector.cons _ h' m t'.
Proof. intros N H. apply N. inversion H. reflexivity. Qed.
Lemma attr_ne_ty (h h': Attribute Kind) m (t t': Vector.t (Attribute Kind) m) :
  attrType h <> attrType h' -> Vector.cons _ h m t <> Vector.cons _ h' m t'.
Proof. intros N H. apply N. inversion H. reflexivity. Qed.
Lemma attr_ne_tl (h h': Attribute Kind) m (t t': Vector.t (Attribute Kind) m) :
  t <> t' -> Vector.cons _ h m t <> Vector.cons _ h' m t'.
Proof. intros N H. apply N. inversion H as [[H1 H2]]. apply Eqdep.EqdepTheory.inj_pair2 in H2. exact H2. Qed.
Lemma attr_eq (h h': Attribute Kind) m (t t': Vector.t (Attribute Kind) m) :
  attrName h = attrName h' -> attrType h = attrType h' -> t = t' -> Vector.cons _ h m t = Vector.cons _ h' m t'.
Proof. intros E1 E2 E3. destruct h, h'. cbn in *. subst. reflexivity. Qed.

Definition tagne (a b: Kind) (H: Nat.eqb (kind_tag a) (kind_tag b) = false) : a <> b := ne_tag a b (proj1 (Nat.eqb_neq _ _) H).

Fixpoint kdec (k1 k2: Kind) {struct k1} : {k1 = k2} + {k1 <> k2} :=
  match k1 as k1' return {k1' = k2} + {k1' <> k2} with
  | Bool => match k2 as k2' return {Bool = k2'} + {Bool <> k2'} with
              | Bool => left eq_refl
              | Bit n2 => right (tagne (Bool) (Bit n2) eq_refl)
              | Vector a2 n2 => right (tagne (Bool) (Vector a2 n2) eq_refl)
              | @Struct n2 v2 => right (tagne (Bool) (@Struct n2 v2) eq_refl)
              | Array a2 n2 => right (tagne (Bool) (Array a2 n2) eq_refl)
              end
  | Bit n1 => match k2 as k2' return {Bit n1 = k2'} + {Bit n1 <> k2'} with
              | Bit n2 => match Nat.eq_dec n1 n2 with left E => left (f_equal Bit E) | right N => right (bit_ne _ _ N) end
              | Bool => right (tagne (Bit n1) (Bool) eq_refl)
              | Vector a2 n2 => right (tagne (Bit n1) (Vector a2 n2) eq_refl)
              | @Struct n2 v2 => right (tagne (Bit n1) (@Struct n2 v2) eq_refl)
              | Array a2 n2 => right (tagne (Bit n1) (Array a2 n2) eq_refl)
              end
  | Vector a1 n1 => match k2 as k2' return {Vector a1 n1 = k2'} + {Vector a1 n1 <> k2'} with
              | Vector a2 n2 => match Nat.eq_dec n1 n2 with
                | right N => right (vec_ne_n _ _ _ _ N)
                | left E1 => match kdec a1 a2 with
                  | right N => right (vec_ne_k _ _ _ _ N)
                  | left E2 => left (match E1 in _ = m return Vector a1 n1 = Vector a2 m with eq_refl => f_equal (fun x => Vector x n1) E2 end)
                  end
                end
              | Bool => right (tagne (Vector a1 n1) (Bool) eq_refl)
              | Bit n2 => right (tagne (Vector a1 n1) (Bit n2) eq_refl)
              | @Struct n2 v2 => right (tagne (Vector a1 n1) (@Struct n2 v2) eq_refl)
              | Array a2 n2 => right (tagne (Vector a1 n1) (Array a2 n2) eq_refl)
              end
  | Array a1 n1 => match k2 as k2' return {Array a1 n1 = k2'} + {Array a1 n1 <> k2'} with
              | Array a2 n2 => match Nat.eq_dec n1 n2 with
                | right N => right (arr_ne_n _ _ _ _ N)
                | left E1 => match kdec a1 a2 with
                  | right N => right (arr_ne_k _ _ _ _ N)
                  | left E2 => left (match E1 in _ = m return Array a1 n1 = Array a2 m with eq_refl => f_equal (fun x => Array x n1) E2 end)
                  end
                end
              | Bool => right (tagne (Array a1 n1) (Bool) eq_refl)
              | Bit n2 => right (tagne (Array a1 n1) (Bit n2) eq_refl)
              | Vector a2 n2 => right (tagne (Array a1 n1) (Vector a2 n2) eq_refl)
              | @Struct n2 v2 => right (tagne (Array a1 n1) (@Struct n2 v2) eq_refl)
              end
  | @Struct n1 v1 => match k2 as k2' return {@Struct n1 v1 = k2'} + {@Struct n1 v1 <> k2'} with
              | @Struct n2 v2 =>
                match Nat.eq_dec n1 n2 with
                | right N => right (struct_ne_n _ _ _ _ N)
                | left E =>
                  match E in _ = m return forall w: Vector.t (Attribute Kind) m, {@Struct n1 v1 = @Struct m w} + {@Struct n1 v1 <> @Struct m w} with
                  | eq_refl => fun w =>
                    match (fix vdec (m: nat) (a: Vector.t (Attribute Kind) m) {struct a} :
                             forall b: Vector.t (Attribute Kind) m, {a = b} + {a <> b} :=
                             match a as a' in Vector.t _ m' return forall b: Vector.t (Attribute Kind) m', {a' = b} + {a' <> b} with
                             | Vector.nil _ => fun b => left (Vector.case0 (fun b' => Vector.nil _ = b') eq_refl b)
                             | Vector.cons _ h m' t => fun b =>
                                 Vector.caseS' b (fun b' => {Vector.cons _ h m' t = b'} + {Vector.cons _ h m' t <> b'})
                                   (fun h' t' =>
                                      match string_dec (attrName h) (attrName h') with
                                      | right N => right (attr_ne_name _ _ _ _ _ N)
                                      | left E1 =>
                                        match kdec (attrType h) (attrType h') with
                                        | right N => right (attr_ne_ty _ _ _ _ _ N)
                                        | left E2 =>
                                          match vdec m' t t' with
                                          | right N => right (attr_ne_tl _ _ _ _ _ N)
                                          | left E3 => left (attr_eq _ _ _ _ _ E1 E2 E3)
                                          end
                                        end
                                      end)
                             end) n1 v1 w with
                    | left E2 => left (f_equal (@Struct n1) E2)
                    | right N => right (struct_ne_v _ _ _ N)
                    end
                  end v2
                end
              | Bool => right (tagne (@Struct n1 v1) (Bool) eq_refl)
              | Bit n2 => right (tagne (@Struct n1 v1) (Bit n2) eq_refl)
              | Vector a2 n2 => right (tagne (@Struct n1 v1) (Vector a2 n2) eq_refl)
              | Array a2 n2 => right (tagne (@Struct n1 v1) (Array a2 n2) eq_refl)
              end
  end.
