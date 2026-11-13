(** * Mise à zéro du bit 0 (cible de [JALR]) : [update_vec_dec w 0 'b"0"] et [and x (lnot 1)]

    Côté Sail, [JALR] met le bit 0 de la cible à zéro par [update_vec_dec] ; côté riscv-coq, par [and (...) (lnot 1)].
    Ici, la valeur entière de la première forme, et l'égalité avec le masque [2^32 - 2] sur un entier de 32 bits.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailBits.
Import Defs.
Local Open Scope Z_scope.

Lemma uint_update0 (w: mword 32) : uint (update_vec_dec w 0 (('b"0") : mword 1)) = Z.shiftl (Z.shiftr (uint w) 1) 1.
Proof.
  unfold update_vec_dec, update_mword_dec. rewrite uint_bv'.
  unfold MachineWord.MachineWord.update_slice. cbn. unfold MachineWord.MachineWord.slice.
  rewrite !bv_concat_unsigned, !bv_extract_unsigned. cbn.
  - assert (A: bv_unsigned (MachineWord.MachineWord.N_to_word 1 (0 + 0)) = 0) by (vm_compute; reflexivity).
    rewrite A.
    pose proof (uint_range w) as R. cbn in R. specialize (R ltac:(vm_compute; intro; discriminate)). change (2 ^ 32) with 4294967296 in R.
    assert (B: 0 <= Z.shiftr (uint w) 1 < 2147483648).
    { rewrite Z.shiftr_div_pow2 by (vm_compute; intro; discriminate). change (2 ^ 1) with 2. lia. }
    unfold bv_wrap, bv_modulus.
    change (Z.of_N (0 + 1)) with 1. change (Z.of_N (32 - 1 - 0)) with 31. change (Z.of_N 0) with 0. change (2 ^ 0) with 1. change (2 ^ 31) with 2147483648.
    assert (E: uint w = bv_unsigned w) by apply uint_bv'. rewrite E in B |- *.
    assert (B2: 0 <= Z.shiftr (@bv_unsigned 32%N w) 1 < 2147483648) by exact B.
    rewrite (Z.mod_small (Z.shiftr (@bv_unsigned 32%N w) 1) 2147483648) by exact B2.
    rewrite Z.mod_1_r, Z.shiftl_0_l, !Z.lor_0_r. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma shift_land (u: Z) : 0 <= u < 2 ^ 32 -> Z.shiftl (Z.shiftr u 1) 1 = Z.land u (2 ^ 32 - 2).
Proof.
  intros Hu. apply Z.bits_inj'. intros n Hn.
  assert (M: 2 ^ 32 - 2 = Z.shiftl (Z.ones 31) 1).
  { rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.ones_equiv. change (2 ^ 31) with 2147483648. change (2 ^ 32) with 4294967296. lia. }
  rewrite M. rewrite Z.land_spec. rewrite !Z.shiftl_spec by lia.
  destruct (Z_le_dec 1 n) as [H1|H1].
  - rewrite Z.shiftr_spec by lia. replace (n - 1 + 1) with n by lia. rewrite Z.testbit_ones_nonneg by lia.
    destruct (Z.ltb_spec (n - 1) 31) as [H2|H2].
    + rewrite Bool.andb_true_r. reflexivity.
    +
      assert (Ht: Z.testbit u n = false).
      { rewrite <- (Z.mod_small u (2 ^ 32)) by lia. apply Z.mod_pow2_bits_high. lia. }
      rewrite Ht. reflexivity.
  - rewrite (Z.testbit_neg_r (Z.ones 31) (n - 1)) by lia. rewrite (Z.testbit_neg_r (Z.shiftr u 1) (n - 1)) by lia. rewrite Bool.andb_false_r. reflexivity.
Qed.
