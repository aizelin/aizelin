(** * Mise à jour d'une tranche de bits d'un mot : valeur entière

    [uint_update_sub] : pour un mot [w] de [n] bits et une tranche [o, m] avec [0 <= o <= m < n], la valeur de
    [update_subrange_vec_dec w m o b] est celle de [w] dont la tranche est effacée, réunie à [b] décalé de [o].
    Elle sert à l'aller-retour d'octets de [from_bytes_le] (lecture en RAM de [read_ram]) : [uint_from_bytes4] montre que
    [from_bytes_le 4 (bytes_of_bv x)] a la valeur de [x] (mot de 32 bits).  Les lemmes [tb_*] donnent les
    bits des opérations entières sous forme totale en l'indice, [update_int] l'identité entière sous-jacente.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia Btauto.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ.
Import Defs.
Local Open Scope Z_scope.

(** Bits des opérations entières, sous une forme totale en l'indice [j]. *)
Lemma tb_wrap k x j : 0 <= k -> Z.testbit (x mod 2 ^ k) j = if (Z.leb 0 j && Z.ltb j k)%bool then Z.testbit x j else false.
Proof.
  intros Hk. destruct (Z.leb_spec 0 j) as [Hj|Hj].
  - destruct (Z.ltb_spec j k) as [H|H]; cbn.
    + apply Z.mod_pow2_bits_low; lia.
    + apply Z.mod_pow2_bits_high; lia.
  - cbn. apply Z.testbit_neg_r. lia.
Qed.

Lemma tb_shl x s j : 0 <= s -> Z.testbit (Z.shiftl x s) j = Z.testbit x (j - s).
Proof.
  intros Hs. destruct (Z.leb_spec 0 j) as [Hj|Hj]; [apply Z.shiftl_spec; lia|].
  rewrite !Z.testbit_neg_r by lia. reflexivity.
Qed.

Lemma tb_shr x s j : 0 <= s -> 0 <= j -> Z.testbit (Z.shiftr x s) j = Z.testbit x (j + s).
Proof. intros Hs Hj. apply Z.shiftr_spec. lia. Qed.

Lemma tb_shr_t x s j : 0 <= s -> Z.testbit (Z.shiftr x s) j = if Z.leb 0 j then Z.testbit x (j + s) else false.
Proof.
  intros Hs. destruct (Z.leb_spec 0 j) as [Hj|Hj]; [apply Z.shiftr_spec; lia|]. apply Z.testbit_neg_r. lia.
Qed.

Lemma tb_ones_t k j : 0 <= k -> Z.testbit (Z.ones k) j = (Z.leb 0 j && Z.ltb j k)%bool.
Proof.
  intros Hk. destruct (Z.leb_spec 0 j) as [Hj|Hj]; cbn.
  - apply Z.testbit_ones_nonneg; lia.
  - apply Z.testbit_neg_r. lia.
Qed.

Lemma tb_ones k j : 0 <= k -> 0 <= j -> Z.testbit (Z.ones k) j = Z.ltb j k.
Proof. intros Hk Hj. apply Z.testbit_ones_nonneg; lia. Qed.

Lemma tb_lnot x j : 0 <= j -> Z.testbit (Z.lnot x) j = negb (Z.testbit x j).
Proof. intros Hj. apply Z.lnot_spec. exact Hj. Qed.

(** Version entière de la mise à jour : bits de [w] hors de [o, m], bits de [b] dedans. *)
Ltac simp_cmp := repeat match goal with
  | |- context [Z.leb ?a ?b] => first [ rewrite (proj2 (Z.leb_le a b) ltac:(lia)) | rewrite (proj2 (Z.leb_gt a b) ltac:(lia)) ]
  | |- context [Z.ltb ?a ?b] => first [ rewrite (proj2 (Z.ltb_lt a b) ltac:(lia)) | rewrite (proj2 (Z.ltb_ge a b) ltac:(lia)) ]
  end.

Lemma update_int (w b n m o: Z) : 0 <= o -> o <= m -> m < n -> 0 <= w < 2 ^ n -> 0 <= b < 2 ^ (m - (o - 1)) ->
  Z.lor (Z.shiftl ((Z.shiftr w (m + 1)) mod 2 ^ (n - (m - o + 1) - o)) (m + 1)) (Z.lor (Z.shiftl b o) (w mod 2 ^ o))
  = Z.lor (Z.land w (Z.lnot (Z.shiftl (Z.ones (m - o + 1)) o))) (Z.shiftl b o).
Proof.
  intros Ho Hm Hn Hw Hb. replace (m - (o - 1)) with (m - o + 1) in Hb by lia. apply Z.bits_inj'. intros j Hj.
  rewrite !Z.lor_spec, Z.land_spec by lia. rewrite !tb_shl by lia.
  rewrite !tb_wrap by lia. rewrite tb_lnot by lia. rewrite tb_shl by lia. rewrite tb_ones_t by lia. rewrite tb_shr_t by lia.
  assert (Hw0: forall k, n <= k -> Z.testbit w k = false).
  { intros k Hk. rewrite <- (Z.mod_small w (2 ^ n)) by lia. apply Z.mod_pow2_bits_high. lia. }
  assert (Hb0: forall k, m - o + 1 <= k -> Z.testbit b k = false).
  { intros k Hk. rewrite <- (Z.mod_small b (2 ^ (m - o + 1))) by lia. apply Z.mod_pow2_bits_high. lia. }
  replace (j - (m + 1) + (m + 1)) with j by lia.
  destruct (Z_lt_dec j o) as [A|A].
  - simp_cmp. rewrite (Z.testbit_neg_r b (j - o)) by lia. cbn; btauto.
  - destruct (Z_le_dec j m) as [B|B].
    + simp_cmp. cbn; btauto.
    + destruct (Z_lt_dec j n) as [C|C].
      * simp_cmp. rewrite (Hb0 (j - o)) by lia. cbn; btauto.
      * simp_cmp. rewrite (Hb0 (j - o)) by lia. rewrite (Hw0 j) by lia. cbn; btauto.
Qed.

Lemma uint_update_sub {n} (w: mword n) (m o: Z) (b: mword (m - (o - 1))) : 0 <= o -> o <= m -> m < n ->
  uint (update_subrange_vec_dec w m o b) = Z.lor (Z.land (uint w) (Z.lnot (Z.shiftl (Z.ones (m - o + 1)) o))) (Z.shiftl (uint b) o).
Proof.
  intros Ho Hm Hn. unfold update_subrange_vec_dec.
  unfold MachineWord.MachineWord.update_slice.
  assert (E: Z.of_N (MachineWord.MachineWord.Z_idx n) = n) by (unfold MachineWord.MachineWord.Z_idx; rewrite Z2N.id by lia; reflexivity).
  rewrite (autocast_eq _ E). rewrite (uint_cast_Z _ E). unfold to_word_idx. rewrite uint_bv'. rewrite cast_idx_unsigned.
  rewrite !bv_concat_unsigned. unfold MachineWord.MachineWord.slice. rewrite !bv_extract_unsigned.
  unfold bv_wrap, bv_modulus, MachineWord.MachineWord.Z_idx.
  - assert (A1: Z.of_N (Z.to_N o + Z.to_N (m - (o - 1))) = m + 1) by (zify; lia).
    assert (A2: Z.of_N (Z.to_N n - Z.to_N (m - (o - 1)) - Z.to_N o) = n - (m - o + 1) - o) by (zify; lia).
    assert (A3: Z.of_N (Z.to_N o) = o) by (rewrite Z2N.id by lia; reflexivity).
    rewrite A1, A2, A3. change (Z.of_N 0) with 0. rewrite Z.shiftr_0_r.
    pose proof (uint_range w) as Rw. pose proof (uint_range b) as Rb.
    assert (Rw2: 0 <= uint w < 2 ^ n) by (specialize (Rw ltac:(lia)); lia).
    assert (Rb2: 0 <= uint b < 2 ^ (m - (o - 1))) by (specialize (Rb ltac:(lia)); lia).
    pose proof (update_int (uint w) (uint b) n m o Ho Hm Hn Rw2 Rb2) as U. rewrite !uint_bv' in U. rewrite !uint_bv'. exact U.
  - unfold MachineWord.MachineWord.Z_idx. apply N.add_comm.
  - unfold MachineWord.MachineWord.Z_idx. zify. lia.
Qed.

(** Réassemblage de quatre octets (lecture d'un mot de 32 bits en RAM). *)
Lemma bytes4_z (X: Z) : 0 <= X < 2 ^ 32 ->
  Z.lor
    (Z.land
       (Z.lor
          (Z.land (Z.lor (Z.land (Z.lor (Z.land 0 (Z.lnot (Z.shiftl (Z.ones (7 - 0 + 1)) 0))) (Z.shiftl (Z.shiftr X 0 mod 2 ^ 8) 0)) (Z.lnot (Z.shiftl (Z.ones (15 - 8 + 1)) 8))) (Z.shiftl (Z.shiftr X 8 mod 2 ^ 8) 8))
             (Z.lnot (Z.shiftl (Z.ones (23 - 16 + 1)) 16)))
          (Z.shiftl (Z.shiftr X 16 mod 2 ^ 8) 16))
       (Z.lnot (Z.shiftl (Z.ones (31 - 24 + 1)) 24)))
    (Z.shiftl (Z.shiftr X 24 mod 2 ^ 8) 24) = X.
Proof.
  intros HX. apply Z.bits_inj'. intros j Hj.
  assert (HX0: forall k, 32 <= k -> Z.testbit X k = false).
  { intros k Hk. rewrite <- (Z.mod_small X (2 ^ 32)) by lia. apply Z.mod_pow2_bits_high. lia. }
  repeat (first [rewrite Z.lor_spec by lia | rewrite Z.land_spec by lia | rewrite tb_shl by lia | rewrite tb_wrap by lia
                | rewrite tb_lnot by lia | rewrite tb_ones_t by lia | rewrite tb_shr_t by lia | rewrite Z.bits_0]).
  replace (j - 0 + 0) with j by lia. replace (j - 8 + 8) with j by lia. replace (j - 16 + 16) with j by lia. replace (j - 24 + 24) with j by lia.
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

Lemma uint_autocast {a b} (x: mword a) (E: a = b) : uint (autocast x : mword b) = uint x.
Proof. rewrite (autocast_eq _ E). apply uint_cast_Z. Qed.

Lemma uint_from_bytes4 (x: bv (8 * Z.to_N 4)) : uint (from_bytes_le 4 (@bytes_of_bv 4 x)) = bv_unsigned x.
Proof.
  unfold from_bytes_le, foreach_Z_up. cbn [foreach_Z_up'].
  change (Z.abs_nat (0 - (4 - 1))) with 3%nat. cbn [foreach_Z_up' Z.add Z.mul Z.leb Z.compare Pos.add Pos.mul Pos.compare Pos.compare_cont Nat.add sumbool_of_bool]. cbn.
  cbv -[update_subrange_vec_dec zeros autocast vec_access_dec list_init bv_extract uint list_init_length].
  cbv -[update_subrange_vec_dec zeros autocast bv_extract uint].
  rewrite !uint_update_sub by lia.
  unfold autocast.
  repeat (match goal with |- context [match Z.eq_dec ?a ?b with left _ => _ | right _ => _ end] =>
            destruct (Z.eq_dec a b) as [?e|?n]; [|exfalso; apply n; reflexivity] end).
  rewrite !uint_cast_Z.
  assert (U0: uint (zeros 32) = 0) by (unfold uint; cbn; reflexivity).
  rewrite U0.
  rewrite !uint_bv'. rewrite !bv_extract_unsigned. unfold bv_wrap, bv_modulus.
  pose proof (bv_unsigned_in_range _ x) as R. cbn in R.
  assert (E32: bv_modulus (8 * 4) = 2 ^ 32) by (vm_compute; reflexivity). rewrite E32 in R.
  assert (HX: 0 <= bv_unsigned x < 2 ^ 32) by exact R.
  exact (bytes4_z (bv_unsigned x) HX).
Qed.
