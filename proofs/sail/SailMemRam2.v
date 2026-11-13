(** * Chargements et rangements : [read_ram] pour deux octets

    [bytes2_z] : réassemblage de deux octets ; [uint_from_bytes2] : aller-retour d'octets de [from_bytes_le] pour
    2 octets.  [runm_read_ram2_uint] : dans [runm], [read_ram Read_plain (Load Data)] sur deux octets à l'adresse [a]
    réussit, rend [v] et l'état inchangé, et [uint v] est le mot little-endian des deux octets de la mémoire
    ([memval_nat] sur 2 octets).  Pour LH/LHU.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia Btauto.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailRun Aizelin.Sail.SailJump Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam Aizelin.Sail.SailArith.
Import Defs.
Local Open Scope Z_scope.

Lemma bytes2_z (X: Z) : 0 <= X < 2 ^ 16 ->
  Z.lor (Z.land (Z.lor (Z.land 0 (Z.lnot (Z.shiftl (Z.ones (7 - 0 + 1)) 0))) (Z.shiftl (Z.shiftr X 0 mod 2 ^ 8) 0))
                (Z.lnot (Z.shiftl (Z.ones (15 - 8 + 1)) 8))) (Z.shiftl (Z.shiftr X 8 mod 2 ^ 8) 8) = X.
Proof.
  intros R.
  assert (HX0: forall k, 16 <= k -> Z.testbit X k = false) by (intros k Hk; exact (tb_hi X 16 k ltac:(lia) R Hk)).
  apply Z.bits_inj'. intros j Hj.
  repeat (first [rewrite Z.lor_spec by lia | rewrite Z.land_spec by lia | rewrite tb_shl by lia | rewrite tb_wrap by lia
                | rewrite tb_lnot by lia | rewrite tb_ones_t by lia | rewrite tb_shr_t by lia | rewrite Z.bits_0]).
  replace (j - 0 + 0) with j by lia. replace (j - 8 + 8) with j by lia.
  destruct (Z_lt_dec j 8) as [A|A].
  - simp_cmp. cbn; btauto.
  - destruct (Z_lt_dec j 16) as [B|B].
    + simp_cmp. cbn; btauto.
    + simp_cmp. rewrite (HX0 j) by lia. cbn; btauto.
Qed.

Lemma uint_from_bytes2 (x: bv (8 * Z.to_N 2)) : uint (from_bytes_le 2 (@bytes_of_bv 2 x)) = bv_unsigned x.
Proof.
  unfold from_bytes_le, foreach_Z_up. cbn [foreach_Z_up'].
  change (Z.abs_nat (0 - (2 - 1))) with 1%nat. cbn [foreach_Z_up' Z.add Z.mul Z.leb Z.compare Pos.add Pos.mul Pos.compare Pos.compare_cont Nat.add sumbool_of_bool]. cbn.
  cbv -[update_subrange_vec_dec zeros autocast vec_access_dec list_init bv_extract uint list_init_length].
  cbv -[update_subrange_vec_dec zeros autocast bv_extract uint].
  rewrite !uint_update_sub by lia.
  unfold autocast.
  repeat (match goal with |- context [match Z.eq_dec ?a ?b with left _ => _ | right _ => _ end] =>
            destruct (Z.eq_dec a b) as [?e|?n]; [|exfalso; apply n; reflexivity] end).
  rewrite !uint_cast_Z.
  assert (U0: uint (zeros 16) = 0) by (unfold uint; cbn; reflexivity).
  rewrite U0.
  rewrite !uint_bv'. rewrite !bv_extract_unsigned. unfold bv_wrap, bv_modulus.
  pose proof (bv_unsigned_in_range _ x) as R. cbn in R.
  change (let (b, _) := x in b) with (bv_unsigned x).
  unfold bv_modulus in R. change (Z.of_N (8 * 2)) with 16 in R.
  change (Z.of_N 0) with 0. change (Z.of_N 8) with 8.
  exact (bytes2_z _ R).
Qed.

Lemma runm_read_ram2 (a: physaddrbits) (ms: mstate) :
  runm (read_ram Read_plain (Load Data) (Physaddr a) 2 false) ms
  = Some ((from_bytes_le 2 (@bytes_of_bv 2 (Z_to_bv (8 * Z.to_N 2) (memval_nat (snd ms) (bv_unsigned a) 2))), default_meta), ms).
Proof. unfold read_ram. cbn. reflexivity. Qed.

Lemma runm_read_ram2_uint (a: physaddrbits) (ms: mstate) :
  exists v, runm (read_ram Read_plain (Load Data) (Physaddr a) 2 false) ms = Some ((v, default_meta), ms)
         /\ uint v = memval_nat (snd ms) (bv_unsigned a) 2.
Proof.
  eexists. split; [apply runm_read_ram2|].
  rewrite uint_from_bytes2. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  pose proof (memval_nat_range (snd ms) 2 (bv_unsigned a)) as R.
  change (Z.of_N (8 * Z.to_N 2)) with 16. change (Z.of_nat 2) with 2 in R.
  apply Z.mod_small. lia.
Qed.
