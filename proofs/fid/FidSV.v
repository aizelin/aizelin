(** T3, étape 3 (§5.10), palier 1 : sémantique de vecteurs de bits du SystemVerilog imprimé, écrite ici, sur [Z] :
    une valeur de largeur [w] est un entier de [0, 2^w[.  Chaque opérateur est défini par l'arithmétique modulaire,
    indépendamment de [Zmod] de Kami ; on démontre que les opérateurs de Kami (via [evalUniBit] etc.) s'y
    conforment. *)

From Coq Require Import ZArith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics.
Local Open Scope Z_scope.

Definition pw2 (w: nat) : Z := 2 ^ Z.of_nat w.
Definition tz (w: nat) (z: Z) : Z := z mod pw2 w.

Definition sv_add w a b := tz w (a + b).
Definition sv_sub w a b := tz w (a - b).
Definition sv_neg w a := tz w (- a).
Definition sv_inv w a := Z.ones (Z.of_nat w) - a.
Definition sv_and (a b: Z) := Z.land a b.
Definition sv_or (a b: Z) := Z.lor a b.
Definition sv_xor (a b: Z) := Z.lxor a b.
Definition sv_sll w a s := tz w (Z.shiftl a s).
Definition sv_srl (a s: Z) := Z.shiftr a s.
(** valeur signée d'un entier de largeur [w] *)
Definition sv_signed w a := if Z.ltb (2 * a) (pw2 w) then a else a - pw2 w.
Definition sv_sra w a s := tz w (Z.shiftr (sv_signed w a) s).
Definition sv_slt w a b := Z.ltb (sv_signed w a) (sv_signed w b).
Definition sv_lt (a b: Z) := Z.ltb a b.
Definition sv_concat (w2: nat) (a b: Z) := a * pw2 w2 + b.
Definition sv_slice (w lo: nat) (a: Z) := tz w (Z.shiftr a (Z.of_nat lo)).
Definition sv_zext (w: nat) (a: Z) := tz w a.
Definition sv_sext (w1 w2: nat) (a: Z) := tz w2 (sv_signed w1 a).

Section Ops.
  Variable n : nat.
  Local Notation W := (word n).
  Local Notation u := (@Zmod.unsigned (2 ^ Z.of_nat n)).

  Lemma word_range (x: W) : 0 <= u x < pw2 n.
  Proof. unfold pw2. apply Zmod.unsigned_pos_bound. apply Z.pow_pos_nonneg; lia. Qed.

  Lemma sv_add_ok (x y: W) : u (evalBinBit (Add n) x y) = sv_add n (u x) (u y).
  Proof. cbn [evalBinBit]. apply Zmod.unsigned_add. Qed.
  Lemma sv_sub_ok (x y: W) : u (evalBinBit (Sub n) x y) = sv_sub n (u x) (u y).
  Proof. cbn [evalBinBit]. apply Zmod.unsigned_sub. Qed.
  Lemma sv_neg_ok (x: W) : u (evalUniBit (Neg n) x) = sv_neg n (u x).
  Proof. cbn [evalUniBit]. apply Zmod.unsigned_opp. Qed.
  Lemma sv_inv_ok (x: W) : u (evalUniBit (Inv n) x) = sv_inv n (u x).
  Proof. cbn [evalUniBit]. apply bits.unsigned_not'. Qed.
  Lemma sv_or_ok (x y: W) : u (evalBinBit (Bor n) x y) = sv_or (u x) (u y).
  Proof. cbn [evalBinBit]. apply bits.unsigned_or. Qed.
  Lemma sv_xor_ok (x y: W) : u (evalBinBit (Bxor n) x y) = sv_xor (u x) (u y).
  Proof. cbn [evalBinBit]. apply bits.unsigned_xor. Qed.

  Lemma signed_ok (x: W) : @Zmod.signed (2 ^ Z.of_nat n) x = sv_signed n (u x).
  Proof.
    unfold Zmod.signed, sv_signed. pose proof (word_range x) as H. unfold pw2 in *. unfold Z.double.
    assert (Hp: 0 < 2 ^ Z.of_nat n) by (apply Z.pow_pos_nonneg; lia).
    rewrite (Z.abs_eq (u x)) by lia. rewrite (Z.abs_eq (2 ^ Z.of_nat n)) by lia. reflexivity.
  Qed.

  Lemma sv_and_ok (x y: W) : u (evalBinBit (Band n) x y) = sv_and (u x) (u y).
  Proof. cbn [evalBinBit]. apply Zmod.unsigned_and_small. apply Z.pow_nonneg; lia. Qed.
End Ops.

Section Shifts.
  Variables n m : nat.
  Lemma amount_ok (y: word m) : Z.of_nat (wordToNat y) = @Zmod.unsigned (pw2 m) y.
  Proof. apply Z_of_nat_wordToNat. Qed.
  Lemma amount_nonneg (y: word m) : 0 <= @Zmod.unsigned (pw2 m) y.
  Proof. apply word_range. Qed.

  Lemma sv_sll_ok (x: word n) (y: word m) :
    @Zmod.unsigned (pw2 n) (evalBinBit (Sll n m) x y) = sv_sll n (Zmod.unsigned x) (Zmod.unsigned y).
  Proof. cbn [evalBinBit]. rewrite amount_ok. apply Zmod.unsigned_slu. Qed.

  Lemma sv_srl_ok (x: word n) (y: word m) :
    @Zmod.unsigned (pw2 n) (evalBinBit (Srl n m) x y) = sv_srl (Zmod.unsigned x) (Zmod.unsigned y).
  Proof. cbn [evalBinBit]. rewrite amount_ok. apply Zmod.unsigned_sru. apply amount_nonneg. Qed.

  Lemma sv_sra_ok (x: word n) (y: word m) :
    @Zmod.unsigned (pw2 n) (evalBinBit (Sra n m) x y) = sv_sra n (Zmod.unsigned x) (Zmod.unsigned y).
  Proof.
    cbn [evalBinBit]. rewrite amount_ok. rewrite Zmod.unsigned_srs by apply amount_nonneg.
    unfold sv_sra, tz. rewrite (signed_ok n x). reflexivity.
  Qed.
End Shifts.

Lemma sv_lt_ok n (x y: word n) : evalBinBitBool (Lt n) x y = sv_lt (Zmod.unsigned x) (Zmod.unsigned y).
Proof. reflexivity. Qed.

Lemma sv_slt_ok n (x y: word n) : evalBinBitBool (Slt n) x y = sv_slt n (Zmod.unsigned x) (Zmod.unsigned y).
Proof. cbn [evalBinBitBool]. unfold sv_slt. rewrite (signed_ok n x), (signed_ok n y). reflexivity. Qed.

Section Layout.
  Lemma sv_concat_ok n1 n2 (x: word n1) (y: word n2) :
    @Zmod.unsigned (2 ^ Z.of_nat (n2 + n1)) (evalBinBit (Concat n1 n2) x y) =
    sv_concat n2 (Zmod.unsigned x) (Zmod.unsigned y).
  Proof.
    cbn [evalBinBit]. rewrite unsigned_combine. unfold sv_concat, pw2. lia.
  Qed.

  Lemma div_mod_split a p q : 0 < p -> 0 < q -> (a mod (p * q)) / p = (a / p) mod q.
  Proof.
    intros Hp Hq. rewrite Zmod_mul_split by assumption.
    rewrite Z.mul_comm. rewrite Z.div_add by lia.
    rewrite Z.div_small by (pose proof (Z.mod_pos_bound a p Hp); lia). lia.
  Qed.

  Lemma sv_slice_extract_ok n1 n2 n3 (w: word (n1 + n2 + n3)) :
    @Zmod.unsigned (2 ^ Z.of_nat n2) (evalUniBit (ConstExtract n1 n2 n3) w) =
    sv_slice n2 n1 (Zmod.unsigned w).
  Proof.
    cbn [evalUniBit]. rewrite unsigned_split2, unsigned_split1. unfold sv_slice, tz, pw2.
    rewrite Z.shiftr_div_pow2 by lia. rewrite (Nat2Z.inj_add n1 n2). rewrite Z.pow_add_r by lia.
    apply div_mod_split; apply Z.pow_pos_nonneg; lia.
  Qed.

  Lemma sv_trunc_ok m1 m2 (w: word (m1 + m2)) :
    @Zmod.unsigned (2 ^ Z.of_nat m1) (evalUniBit (Trunc m1 m2) w) = sv_slice m1 0 (Zmod.unsigned w).
  Proof.
    cbn [evalUniBit]. rewrite unsigned_split1. unfold sv_slice, tz, pw2. cbn [Z.of_nat].
    rewrite Z.shiftr_0_r. reflexivity.
  Qed.

  Lemma sv_trunclsb_ok m1 m2 (w: word (m1 + m2)) :
    @Zmod.unsigned (2 ^ Z.of_nat m2) (evalUniBit (TruncLsb m1 m2) w) = sv_slice m2 m1 (Zmod.unsigned w).
  Proof.
    cbn [evalUniBit]. rewrite unsigned_split2. unfold sv_slice, tz, pw2.
    rewrite Z.shiftr_div_pow2 by lia. symmetry. apply Z.mod_small.
    pose proof (unsigned_range_add w). pose proof (pow2_pos_Z m1). pose proof (pow2_pos_Z m2).
    split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia.
  Qed.
End Layout.
