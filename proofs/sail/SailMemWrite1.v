From Stdlib Require Import ZArith List Lia Btauto.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailRun Aizelin.Sail.SailJump Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam Aizelin.Sail.SailArith Aizelin.Sail.SailMemWrite.
Import Defs.
Local Open Scope Z_scope.

(** * Rangements : [write_ram] pour un octet

    [uint_to_bytes1] : aller-retour d'octets de [to_bytes_le] pour 1 octet(s).  [runm_write_ram1] : dans [runm],
    [write_ram Write_plain (Store Data)] sur un octet à l'adresse [a] réussit (rend [true]), laisse les registres inchangés et
    remplace dans la mémoire les octets à partir de [a] par ceux de [data] en little-endian.  Mêmes restrictions que
    [SailMemWrite.runm_write_ram4] ([MemWrite] réussit toujours : choix d'interprétation de [runm]).

    Axiomes : aucun. *)

Lemma bvu1_0 (data: mword 8) :
  @bv_unsigned 8 (@subrange_vec_dec 8 data 7 0) = Z.shiftr (uint data) 0 mod 2 ^ 8.
Proof.
  pose proof (uint_subrange data 7 0 ltac:(lia) ltac:(lia)) as H. rewrite uint_bv' in H. exact H.
Qed.

Lemma uint_to_bytes1 (data: mword 8) :
  bv_unsigned (bv_of_bytes (to_bytes_le 1 data)) = uint data.
Proof.
  unfold to_bytes_le, foreach_Z_up. cbn [foreach_Z_up'].
  change (Z.abs_nat (0 - (1 - 1))) with 0%nat.
  cbn [foreach_Z_up' Z.add Z.mul Z.leb Z.compare Pos.add Pos.mul Pos.compare Pos.compare_cont Nat.add sumbool_of_bool]. cbn.
  cbv - [subrange_vec_dec autocast uint bv_unsigned bv_concat cast_N].
  rewrite cast_N_unsigned.
  rewrite !bv_concat_unsigned'.
  rewrite !bvu_ac8.
  rewrite (bvu1_0 data).
  pose proof (uint_range data ltac:(cbn; lia)) as R. cbn in R.
  change (bv_unsigned (bv_0 0)) with 0. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8. change (Z.of_N 0) with 0. change (Z.of_N 8) with 8.
  revert R. generalize (uint data) as X. intros X R.
  assert (HX0: forall k, 8 <= k -> Z.testbit X k = false).
  { intros k Hk. rewrite <- (Z.mod_small X (2 ^ 8)) by lia. apply Z.mod_pow2_bits_high. lia. }
  apply Z.bits_inj'. intros j Hj.
  repeat (first [rewrite Z.lor_spec by lia | rewrite tb_shl by lia | rewrite tb_wrap by lia | rewrite tb_shr_t by lia | rewrite Z.bits_0]).
  replace (j - 0 + 0) with j by lia.
  destruct (Z_lt_dec j 8) as [A0|A0]; [simp_cmp; cbn; btauto|].
  simp_cmp. rewrite (HX0 j) by lia. cbn; btauto.
Qed.

Lemma runm_write_ram1 (a: physaddrbits) (data: mword (8 * 1)) (st: sstate) (mem: pmem) :
  runm (write_ram Write_plain (Store Data) (Physaddr a) 1 data tt) (st, mem) = Some (true, (st, memwrite mem (bv_unsigned a) 1 (uint data))).
Proof.
  unfold write_ram. cbn. f_equal. f_equal. f_equal. f_equal. exact (uint_to_bytes1 data).
Qed.
