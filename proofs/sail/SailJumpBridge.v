(** * Ponts des immédiats de branchement et de saut

    Côté Sail, l'immédiat de [BTYPE] (13 bits) et de [JAL] (21 bits) est la concaténation de tranches du mot, suivie
    d'un zéro ; côté riscv-coq, c'est [signExtend] d'un [Z.lor] de décalages de tranches.  Les deux sont égaux, en
    entier signé.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia Btauto.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import coqutil.Z.BitOps riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailDecodeBridge.
Import Defs.
Local Open Scope Z_scope.

Lemma lor_perm4 a b c d : Z.lor (Z.lor (Z.lor a d) b) c = Z.lor (Z.lor (Z.lor a b) c) d.
Proof.
  apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec. btauto.
Qed.

Lemma lor_perm4b a b c d : Z.lor (Z.lor (Z.lor a b) c) d = Z.lor (Z.lor (Z.lor a d) c) b.
Proof.
  apply Z.bits_inj'. intros i Hi. rewrite !Z.lor_spec. btauto.
Qed.

Lemma imm13_z (u: Z) :
  Z.lor (Z.shiftl (Z.lor (Z.shiftl (Z.lor (Z.shiftl (Z.lor (Z.shiftl (bitSlice u 31 32) 1) (bitSlice u 7 8)) 6) (bitSlice u 25 31)) 4) (bitSlice u 8 12)) 1) 0
  = Z.lor (Z.lor (Z.lor (Z.shiftl (bitSlice u 31 32) 12) (Z.shiftl (bitSlice u 25 31) 5)) (Z.shiftl (bitSlice u 8 12) 1)) (Z.shiftl (bitSlice u 7 8) 11).
Proof.
  rewrite Z.lor_0_r. rewrite !Z.shiftl_lor, !Z.shiftl_shiftl by lia.
  replace (1 + (6 + (4 + 1))) with 12 by reflexivity. replace (6 + (4 + 1)) with 11 by reflexivity. replace (4 + 1) with 5 by reflexivity.
  apply lor_perm4.
Qed.

Lemma imm21_z (u: Z) :
  Z.lor (Z.shiftl (Z.lor (Z.shiftl (Z.lor (Z.shiftl (Z.lor (Z.shiftl (bitSlice u 31 32) 8) (bitSlice u 12 20)) 1) (bitSlice u 20 21)) 10) (bitSlice u 21 31)) 1) 0
  = Z.lor (Z.lor (Z.lor (Z.shiftl (bitSlice u 31 32) 20) (Z.shiftl (bitSlice u 21 31) 1)) (Z.shiftl (bitSlice u 20 21) 11)) (Z.shiftl (bitSlice u 12 20) 12).
Proof.
  rewrite Z.lor_0_r. rewrite !Z.shiftl_lor, !Z.shiftl_shiftl by lia.
  replace (8 + (1 + (10 + 1))) with 20 by reflexivity. replace (1 + (10 + 1)) with 12 by reflexivity. replace (10 + 1) with 11 by reflexivity.
  apply lor_perm4b.
Qed.

Lemma uint_b0 : uint (('b"0") : mword 1) = 0.
Proof. rewrite uint_bv'. reflexivity. Qed.

Lemma sint_imm13 (w: mword 32) :
  sint (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) (('b"0") : mword 1))
  = signExtend 13 (Z.lor (Z.lor (Z.lor (Z.shiftl (bitSlice (uint w) 31 32) 12) (Z.shiftl (bitSlice (uint w) 25 31) 5)) (Z.shiftl (bitSlice (uint w) 8 12) 1)) (Z.shiftl (bitSlice (uint w) 7 8) 11)).
Proof.
  rewrite sint_smod by lia. rewrite !uint_concat by lia. rewrite !uint_slice by lia. rewrite uint_b0.
  unfold signExtend. f_equal. exact (imm13_z (uint w)).
Qed.

Lemma sint_imm21 (w: mword 32) :
  sint (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 19 12)) (subrange_vec_dec w 20 20)) (subrange_vec_dec w 30 21)) (('b"0") : mword 1))
  = signExtend 21 (Z.lor (Z.lor (Z.lor (Z.shiftl (bitSlice (uint w) 31 32) 20) (Z.shiftl (bitSlice (uint w) 21 31) 1)) (Z.shiftl (bitSlice (uint w) 20 21) 11)) (Z.shiftl (bitSlice (uint w) 12 20) 12)).
Proof.
  rewrite sint_smod by lia. rewrite !uint_concat by lia. rewrite !uint_slice by lia. rewrite uint_b0.
  unfold signExtend. f_equal. exact (imm21_z (uint w)).
Qed.
