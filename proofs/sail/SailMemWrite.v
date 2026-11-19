From Stdlib Require Import ZArith List Lia Btauto.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailRun Aizelin.Sail.SailJump Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam Aizelin.Sail.SailArith.
Import Defs.
Local Open Scope Z_scope.

(** * Rangements : [write_ram] pour quatre octets

    [uint_to_bytes4] : aller-retour d'octets de [to_bytes_le] pour 4 octets (valeur du mot reconstruit = valeur du mot).
    [runm_write_ram4] : dans [runm], [write_ram Write_plain (Store Data)] sur quatre octets à l'adresse [a] réussit
    (rend [true]), laisse les registres inchangés et remplace dans la mémoire les quatre octets à partir de [a] par ceux
    de [data] en little-endian ([memwrite ... (uint data)]).

    Restrictions : écriture simple ([Write_plain]), [Store Data], largeur 4.  [MemWrite] est interprété comme réussissant
    toujours : choix d'interprétation de [runm], pas propriété du modèle.

    Axiomes : aucun. *)

Lemma cast_N_unsigned {n m} (x: bv n) (H: n = m) : bv_unsigned (cast_N x H) = bv_unsigned x.
Proof. subst. rewrite (cast_N_refl (T := bv)). reflexivity. Qed.

Lemma bvu_ac8 (x: bv 8) d :
  bv_unsigned (@autocast (fun n : Z => bv (match n with Z.pos p => N.pos p | _ => 0%N end)) 8 8 d x) = bv_unsigned x.
Proof.
  unfold autocast. destruct (Z.eq_dec 8 8) as [e|n]; [|exfalso; apply n; reflexivity].
  rewrite (cast_Z_refl (T := fun n : Z => bv (match n with Z.pos p => N.pos p | _ => 0%N end))). reflexivity.
Qed.

Lemma bvu_s24 (data: mword 32) :
  @bv_unsigned 8 (@subrange_vec_dec 32 data 31 24) = Z.shiftr (uint data) 24 mod 2 ^ 8.
Proof.
  pose proof (uint_subrange data 31 24 ltac:(lia) ltac:(lia)) as H. rewrite uint_bv' in H. exact H.
Qed.

Lemma bvu_s16 (data: mword 32) :
  @bv_unsigned 8 (@subrange_vec_dec 32 data 23 16) = Z.shiftr (uint data) 16 mod 2 ^ 8.
Proof.
  pose proof (uint_subrange data 23 16 ltac:(lia) ltac:(lia)) as H. rewrite uint_bv' in H. exact H.
Qed.

Lemma bvu_s8 (data: mword 32) :
  @bv_unsigned 8 (@subrange_vec_dec 32 data 15 8) = Z.shiftr (uint data) 8 mod 2 ^ 8.
Proof.
  pose proof (uint_subrange data 15 8 ltac:(lia) ltac:(lia)) as H. rewrite uint_bv' in H. exact H.
Qed.

Lemma bvu_s0 (data: mword 32) :
  @bv_unsigned 8 (@subrange_vec_dec 32 data 7 0) = Z.shiftr (uint data) 0 mod 2 ^ 8.
Proof.
  pose proof (uint_subrange data 7 0 ltac:(lia) ltac:(lia)) as H. rewrite uint_bv' in H. exact H.
Qed.

Lemma uint_to_bytes4 (data: mword 32) :
  bv_unsigned (bv_of_bytes (to_bytes_le 4 data)) = uint data.
Proof.
  unfold to_bytes_le, foreach_Z_up. cbn [foreach_Z_up'].
  change (Z.abs_nat (0 - (4 - 1))) with 3%nat.
  cbn [foreach_Z_up' Z.add Z.mul Z.leb Z.compare Pos.add Pos.mul Pos.compare Pos.compare_cont Nat.add sumbool_of_bool]. cbn.
  cbv - [subrange_vec_dec autocast uint bv_unsigned bv_concat cast_N].
  rewrite cast_N_unsigned.
  rewrite !bv_concat_unsigned'.
  rewrite !bvu_ac8.
  rewrite (bvu_s24 data), (bvu_s16 data), (bvu_s8 data), (bvu_s0 data).
  pose proof (uint_range32 data) as R.
  change (bv_unsigned (bv_0 0)) with 0. unfold bv_wrap, bv_modulus. change (Z.of_N 32) with 32. change (Z.of_N 24) with 24.
  change (Z.of_N 16) with 16. change (Z.of_N 8) with 8. change (Z.of_N 0) with 0.
  revert R. generalize (uint data) as X. intros X R.
  assert (HX0: forall k, 32 <= k -> Z.testbit X k = false).
  { intros k Hk. rewrite <- (Z.mod_small X (2 ^ 32)) by lia. apply Z.mod_pow2_bits_high. lia. }
  apply Z.bits_inj'. intros j Hj.
  repeat (first [rewrite Z.lor_spec by lia | rewrite tb_shl by lia | rewrite tb_wrap by lia | rewrite tb_shr_t by lia | rewrite Z.bits_0]).
  replace (j - 24 + 24) with j by lia. replace (j - 16 + 16) with j by lia. replace (j - 8 + 8) with j by lia. replace (j - 0 + 0) with j by lia.
  destruct (Z_lt_dec j 8) as [A|A].
  - simp_cmp. cbn; btauto.
  - destruct (Z_lt_dec j 16) as [B|B].
    + simp_cmp. cbn; btauto.
    + destruct (Z_lt_dec j 24) as [C|C].
      * simp_cmp. cbn; btauto.
      * destruct (Z_lt_dec j 32) as [D|D].
        -- simp_cmp. cbn; btauto.
        -- simp_cmp. rewrite (HX0 j) by lia. cbn; btauto.
Qed.

Lemma runm_write_ram4 (a: physaddrbits) (data: mword (8 * 4)) (st: sstate) (mem: pmem) :
  runm (write_ram Write_plain (Store Data) (Physaddr a) 4 data tt) (st, mem) = Some (true, (st, memwrite mem (bv_unsigned a) 4 (uint data))).
Proof.
  unfold write_ram. cbn. f_equal. f_equal. f_equal. f_equal. exact (uint_to_bytes4 data).
Qed.
