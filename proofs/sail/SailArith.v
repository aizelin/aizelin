(** * Arithmétique des mots de 32 bits : opérations de Sail (stdpp) et de riscv-coq (Zmod)

    Les deux spécifications calculent sur des entiers de 32 bits, l'une avec les vecteurs de bits de stdpp
    ([mword 32] = [bv 32]), l'autre avec [Zmod (2^32)].  [to_mw] les met en correspondance ; chaque lemme dit que
    l'opération de Sail, vue en entier non signé ([uint]) ou signé ([sint]), est l'opération de riscv-coq.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Z.bitblast riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d.
Import Defs.
Local Open Scope Z_scope.

Notation W := (Zmod.Zmod (2 ^ 32)).

Definition to_mw (w: W) : mword 32 := mword_of_int (Zmod.unsigned w).

Lemma uint_bv {n} (x: mword n) : uint x = bv_unsigned x.
Proof.
  unfold uint, MachineWord.MachineWord.word_to_N. pose proof (bv_unsigned_in_range _ x).
  rewrite Z2N.id by lia. reflexivity.
Qed.

Lemma sint_bv (x: mword 32) : sint x = bv_signed x.
Proof. reflexivity. Qed.

Lemma uint_to_mw w : uint (to_mw w) = Zmod.unsigned w.
Proof.
  rewrite uint_bv. unfold to_mw, mword_of_int, MachineWord.MachineWord.Z_to_word. cbn.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  pose proof (Zmod.unsigned_range w). apply Z.mod_small. cbn in *. lia.
Qed.

Lemma mw_ext (a b: mword 32) : uint a = uint b -> a = b.
Proof. rewrite !uint_bv. intros H. apply bv_eq. exact H. Qed.

Lemma to_mw_ext (a: mword 32) (w: W) : uint a = Zmod.unsigned w -> a = to_mw w.
Proof. intros H. apply mw_ext. rewrite uint_to_mw. exact H. Qed.

Lemma uint_range32 (x: mword 32) : 0 <= uint x < 2 ^ 32.
Proof. rewrite uint_bv. pose proof (bv_unsigned_in_range _ x) as H. unfold bv_modulus in H. cbn in H |- *. exact H. Qed.

Lemma uint_add_vec (x y: mword 32) : uint (add_vec x y) = (uint x + uint y) mod 2 ^ 32.
Proof.
  rewrite !uint_bv. unfold add_vec, word_binop, MachineWord.MachineWord.add. rewrite bv_add_unsigned.
  unfold bv_wrap, bv_modulus. reflexivity.
Qed.

Lemma uint_sub_vec (x y: mword 32) : uint (sub_vec x y) = (uint x - uint y) mod 2 ^ 32.
Proof.
  rewrite !uint_bv. unfold sub_vec, word_binop, MachineWord.MachineWord.sub. rewrite bv_sub_unsigned.
  unfold bv_wrap, bv_modulus. reflexivity.
Qed.

Lemma uint_and_vec (x y: mword 32) : uint (and_vec x y) = Z.land (uint x) (uint y).
Proof.
  rewrite !uint_bv. unfold and_vec, word_binop, MachineWord.MachineWord.and. rewrite bv_and_unsigned. reflexivity.
Qed.

Lemma uint_or_vec (x y: mword 32) : uint (or_vec x y) = Z.lor (uint x) (uint y).
Proof.
  rewrite !uint_bv. unfold or_vec, word_binop, MachineWord.MachineWord.or. rewrite bv_or_unsigned. reflexivity.
Qed.

Lemma uint_xor_vec (x y: mword 32) : uint (xor_vec x y) = Z.lxor (uint x) (uint y).
Proof.
  rewrite !uint_bv. unfold xor_vec, word_binop, MachineWord.MachineWord.xor. rewrite bv_xor_unsigned. reflexivity.
Qed.

(** Ponts : l'opération de Sail sur [to_mw x], [to_mw y] est [to_mw] de l'opération de riscv-coq. *)
Lemma br_add x y : add_vec (to_mw x) (to_mw y) = to_mw (Zmod.add x y).
Proof. apply to_mw_ext. rewrite uint_add_vec, !uint_to_mw, Zmod.unsigned_add. reflexivity. Qed.

Lemma br_sub x y : sub_vec (to_mw x) (to_mw y) = to_mw (Zmod.sub x y).
Proof. apply to_mw_ext. rewrite uint_sub_vec, !uint_to_mw, Zmod.unsigned_sub. reflexivity. Qed.

Lemma br_and x y : and_vec (to_mw x) (to_mw y) = to_mw (Zmod.and x y).
Proof. apply to_mw_ext. rewrite uint_and_vec, !uint_to_mw. symmetry. exact (bits.unsigned_and x y). Qed.

Lemma br_or x y : or_vec (to_mw x) (to_mw y) = to_mw (Zmod.or x y).
Proof. apply to_mw_ext. rewrite uint_or_vec, !uint_to_mw. symmetry. exact (bits.unsigned_or x y). Qed.

Lemma br_xor x y : xor_vec (to_mw x) (to_mw y) = to_mw (Zmod.xor x y).
Proof. apply to_mw_ext. rewrite uint_xor_vec, !uint_to_mw. symmetry. exact (bits.unsigned_xor x y). Qed.

(** Décalages : la quantité de décalage est le champ bas de 5 bits. *)
Lemma uint_shamt (b: mword 32) : uint (subrange_vec_dec b (log2_xlen - 1) 0) = uint b mod 32.
Proof.
  cbv -[uint bv_extract Z.modulo]. rewrite !uint_bv. rewrite bv_extract_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N]. rewrite Z.shiftr_0_r. reflexivity.
Qed.

Lemma wrap_small (k: Z) : 0 <= k < 2 ^ 32 -> bv_wrap (MachineWord.MachineWord.Z_idx 32) (Z.of_N (MachineWord.MachineWord.Z_idx k)) = k.
Proof.
  intros Hk. unfold MachineWord.MachineWord.Z_idx. rewrite Z2N.id by lia. unfold bv_wrap, bv_modulus.
  cbn [Z.of_N]. exact (Z.mod_small k (2 ^ 32) Hk).
Qed.

Lemma uint_shiftl (a: mword 32) (k: Z) : 0 <= k < 2 ^ 32 -> uint (shiftl a k) = Z.shiftl (uint a) k mod 2 ^ 32.
Proof.
  intros Hk. rewrite uint_bv. unfold shiftl, MachineWord.MachineWord.logical_shift_left.
  rewrite bv_shiftl_unsigned. unfold MachineWord.MachineWord.N_to_word. rewrite Z_to_bv_unsigned.
  rewrite (wrap_small k Hk), uint_bv. reflexivity.
Qed.

Lemma uint_shiftr (a: mword 32) (k: Z) : 0 <= k < 2 ^ 32 -> uint (shiftr a k) = Z.shiftr (uint a) k.
Proof.
  intros Hk. rewrite uint_bv. unfold shiftr, MachineWord.MachineWord.logical_shift_right.
  rewrite bv_shiftr_unsigned. unfold MachineWord.MachineWord.N_to_word. rewrite Z_to_bv_unsigned.
  rewrite (wrap_small k Hk), uint_bv. reflexivity.
Qed.

Lemma uint_ashiftr (a: mword 32) (k: Z) : 0 <= k < 2 ^ 32 -> uint (arith_shiftr a k) = Z.shiftr (sint a) k mod 2 ^ 32.
Proof.
  intros Hk. rewrite uint_bv. unfold arith_shiftr, MachineWord.MachineWord.arith_shift_right.
  rewrite bv_ashiftr_unsigned. unfold MachineWord.MachineWord.N_to_word. rewrite Z_to_bv_unsigned.
  rewrite (wrap_small k Hk). unfold bv_wrap, bv_modulus. reflexivity.
Qed.

(** Les ponts de décalage. [regToShamt y = unsigned y mod 32] pour 32 bits. *)
Lemma shamt_mod (y: W) : (Zmod.unsigned y) mod 2 ^ (Z.log2 32) = Zmod.unsigned y mod 32.
Proof. reflexivity. Qed.

Lemma br_sll x y : riscv_extras.shift_bits_left (to_mw x) (subrange_vec_dec (to_mw y) (log2_xlen - 1) 0)
  = to_mw (Zmod.slu x (Zmod.unsigned y mod 2 ^ Z.log2 32)).
Proof.
  apply to_mw_ext. unfold riscv_extras.shift_bits_left. change (int_of_mword false _) with (uint (subrange_vec_dec (to_mw y) (log2_xlen - 1) 0)).
  rewrite uint_shamt, uint_to_mw. rewrite uint_shiftl by (pose proof (Z.mod_pos_bound (Zmod.unsigned y) 32 ltac:(lia)); lia).
  rewrite uint_to_mw, Zmod.unsigned_slu. reflexivity.
Qed.

Lemma br_srl x y : riscv_extras.shift_bits_right (to_mw x) (subrange_vec_dec (to_mw y) (log2_xlen - 1) 0)
  = to_mw (Zmod.sru x (Zmod.unsigned y mod 2 ^ Z.log2 32)).
Proof.
  apply to_mw_ext. unfold riscv_extras.shift_bits_right. change (int_of_mword false _) with (uint (subrange_vec_dec (to_mw y) (log2_xlen - 1) 0)).
  rewrite uint_shamt, uint_to_mw. rewrite uint_shiftr by (pose proof (Z.mod_pos_bound (Zmod.unsigned y) 32 ltac:(lia)); lia).
  rewrite uint_to_mw, Zmod.unsigned_sru by (apply Z.mod_pos_bound; cbn; lia). reflexivity.
Qed.

Lemma sint_to_mw w : sint (to_mw w) = Zmod.signed w.
Proof.
  assert (H: bv_unsigned (to_mw w) = Zmod.unsigned w) by (rewrite <- uint_bv; apply uint_to_mw).
  pose proof (Zmod.unsigned_range w) as R. cbn in R.
  unfold sint, MachineWord.MachineWord.word_to_Z, bv_signed, bv_swrap. rewrite H.
  unfold Zmod.signed. unfold bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  assert (R': 0 <= Zmod.unsigned w < 2 ^ 32) by (destruct R as [R|[R|R]]; [exact R | cbn in R; lia | cbn in R; lia]).
  replace (Z.of_N (MachineWord.MachineWord.Z_idx 32)) with 32 by reflexivity.
  rewrite (Z.abs_eq (Zmod.unsigned w)) by lia. replace (Z.abs (2 ^ 32)) with (2 ^ 32) by reflexivity.
  rewrite Z.double_spec.
  destruct (Z.ltb_spec (2 * Zmod.unsigned w) (2 ^ 32)).
  - rewrite (Z.mod_small (Zmod.unsigned w + 2 ^ 32 / 2)) by (cbn; lia). cbn; lia.
  - replace (Zmod.unsigned w + 2 ^ 32 / 2) with ((Zmod.unsigned w + 2 ^ 32 / 2 - 2 ^ 32) + 1 * 2 ^ 32) by lia.
    rewrite Z.mod_add by lia. rewrite (Z.mod_small (Zmod.unsigned w + 2 ^ 32 / 2 - 2 ^ 32)) by (cbn; lia). cbn; lia.
Qed.

Lemma br_sra x y : shift_bits_right_arith (to_mw x) (subrange_vec_dec (to_mw y) (log2_xlen - 1) 0)
  = to_mw (Zmod.srs x (Zmod.unsigned y mod 2 ^ Z.log2 32)).
Proof.
  apply to_mw_ext. unfold shift_bits_right_arith. 
  change (int_of_mword false _) with (uint (subrange_vec_dec (to_mw y) (log2_xlen - 1) 0)) || idtac.
  rewrite uint_shamt, uint_to_mw. rewrite uint_ashiftr by (pose proof (Z.mod_pos_bound (Zmod.unsigned y) 32 ltac:(lia)); lia).
  rewrite sint_to_mw, Zmod.unsigned_srs by (apply Z.mod_pos_bound; cbn; lia). reflexivity.
Qed.

Lemma uint_bool_bit (b: bool) : uint (zero_extend' 32 (bool_to_bit b)) = if b then 1 else 0.
Proof.
  cbv -[uint Z_to_bv bv_zero_extend]. destruct b.
  - rewrite uint_bv, bv_zero_extend_unsigned by (cbn; lia). rewrite Z_to_bv_unsigned. reflexivity.
  - rewrite uint_bv, bv_zero_extend_unsigned by (cbn; lia). rewrite Z_to_bv_unsigned. reflexivity.
Qed.

Definition zreg1 : W := Zmod.of_Z (2 ^ 32) 1.
Definition zreg0 : W := Zmod.of_Z (2 ^ 32) 0.

Lemma bit_to_mw (b: bool) : zero_extend' 32 (bool_to_bit b) = to_mw (if b then zreg1 else zreg0).
Proof.
  apply to_mw_ext. rewrite uint_bool_bit. destruct b; unfold zreg1, zreg0;
    rewrite Zmod.unsigned_of_Z_small by (cbn; lia); reflexivity.
Qed.

Lemma br_slt x y : zero_extend' 32 (bool_to_bit (zopz0zI_s (to_mw x) (to_mw y)))
  = to_mw (if Z.ltb (Zmod.signed x) (Zmod.signed y) then zreg1 else zreg0).
Proof. rewrite bit_to_mw. unfold zopz0zI_s. rewrite !sint_to_mw. reflexivity. Qed.

Lemma br_sltu x y : zero_extend' 32 (bool_to_bit (zopz0zI_u (to_mw x) (to_mw y)))
  = to_mw (if Z.ltb (Zmod.unsigned x) (Zmod.unsigned y) then zreg1 else zreg0).
Proof. rewrite bit_to_mw. unfold zopz0zI_u. rewrite !uint_to_mw. reflexivity. Qed.

(** Immédiat de 12 bits étendu en signe : c'est [fromImm] de l'entier signé. *)
Definition imm_of (i: mword 12) : Z := sint i.

Lemma br_ext {n} (i: mword n) : sign_extend' 32 i = to_mw (Zmod.of_Z (2 ^ 32) (sint i)).
Proof.
  apply to_mw_ext. rewrite Zmod.unsigned_of_Z. unfold sign_extend', sign_extend, exts_vec. 
  rewrite uint_bv. unfold MachineWord.MachineWord.sign_extend. rewrite bv_sign_extend_unsigned. unfold sint, MachineWord.MachineWord.word_to_Z, bv_wrap, bv_modulus. reflexivity.
Qed.

Lemma uint_trunc32 (z: Z) : uint (to_bits_truncate 32 z) = z mod 2 ^ 32.
Proof.
  cbv -[uint bv_extract Z_to_bv Z.modulo]. 
  destruct z as [|p|p]; rewrite uint_bv, bv_extract_unsigned, Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; cbn [Z.of_N];
    rewrite Z.shiftr_0_r, Z.mod_mod by lia; reflexivity.
Qed.


Definition sgn_int (sg: Signedness) (a: mword 32) : Z := match sg with Signed => sint a | Unsigned => uint a end.

Lemma hi_lemma (z: Z) : (Z.shiftr ((z mod 2 ^ 64) mod 2 ^ 64) 32) mod 2 ^ 32 = (z / 4294967296) mod 4294967296.
Proof.
  change 4294967296 with (2 ^ 32). rewrite Z.mod_mod by lia. rewrite Z.shiftr_div_pow2 by lia.
  rewrite <- Z.shiftr_div_pow2 by lia.
  Z.bitblast.
Qed.

Lemma lo_lemma (z: Z) : ((z mod 2 ^ 64) mod 2 ^ 64) mod 2 ^ 32 = z mod 4294967296.
Proof. change 4294967296 with (2 ^ 32). Z.bitblast. Qed.

Lemma uint_hi64 (z: Z) :
  uint (autocast (T := mword) (subrange_vec_dec (to_bits_truncate 64 z) 63 32) : mword 32) = (z / 2 ^ 32) mod 2 ^ 32.
Proof.
  cbv -[uint bv_extract Z_to_bv Z.modulo Z.div].
  destruct z as [|p|p]; rewrite uint_bv, bv_extract_unsigned, bv_extract_unsigned, Z_to_bv_unsigned;
    unfold bv_wrap, bv_modulus; cbn [Z.of_N]; rewrite Z.shiftr_0_r; apply hi_lemma.
Qed.

Lemma uint_lo64 (z: Z) :
  uint (autocast (T := mword) (subrange_vec_dec (to_bits_truncate 64 z) 31 0) : mword 32) = z mod 2 ^ 32.
Proof.
  cbv -[uint bv_extract Z_to_bv Z.modulo Z.div].
  destruct z as [|p|p]; rewrite uint_bv, bv_extract_unsigned, bv_extract_unsigned, Z_to_bv_unsigned;
    unfold bv_wrap, bv_modulus; cbn [Z.of_N]; rewrite Z.shiftr_0_r; rewrite Z.shiftr_0_r; apply lo_lemma.
Qed.

Lemma uint_mult (s1 s2: Signedness) (part: VectorHalf) (a b: mword 32) :
  uint (mult_to_bits_half 32 s1 s2 a b part) =
  match part with
  | Low => (sgn_int s1 a * sgn_int s2 b) mod 2 ^ 32
  | High => ((sgn_int s1 a * sgn_int s2 b) / 2 ^ 32) mod 2 ^ 32
  end.
Proof.
  unfold mult_to_bits_half. change (2 * 32) with 64. change (64 - 1) with 63. change (32 - 1) with 31.
  destruct part, s1, s2; cbv zeta; [apply uint_hi64 | apply uint_hi64 | apply uint_hi64 | apply uint_hi64
    | apply uint_lo64 | apply uint_lo64 | apply uint_lo64 | apply uint_lo64].
Qed.

(** Congruence du signé et du non signé. *)
Lemma signed_mod (w: W) : Zmod.signed w mod 2 ^ 32 = Zmod.unsigned w.
Proof.
  pose proof (Zmod.unsigned_range w) as R.
  assert (R': 0 <= Zmod.unsigned w < 2 ^ 32) by (destruct R as [R|[R|R]]; [exact R | cbn in R; lia | cbn in R; lia]).
  unfold Zmod.signed. destruct (Z.double (Z.abs (Zmod.unsigned w)) <? Z.abs (2 ^ 32)).
  - apply Z.mod_small; exact R'.
  - replace (Zmod.unsigned w - 2 ^ 32) with (Zmod.unsigned w + (-1) * 2 ^ 32) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small; exact R'.
Qed.

Lemma unsigned_range32 (w: W) : 0 <= Zmod.unsigned w < 2 ^ 32.
Proof. pose proof (Zmod.unsigned_range w) as R. destruct R as [R|[R|R]]; [exact R | cbn in R; lia | cbn in R; lia]. Qed.

Lemma sgn_to_mw (sg: Signedness) (w: W) : sgn_int sg (to_mw w) = match sg with Signed => Zmod.signed w | Unsigned => Zmod.unsigned w end.
Proof. destruct sg; cbn; [apply sint_to_mw | apply uint_to_mw]. Qed.

Lemma sgn_mod (sg: Signedness) (w: W) : (match sg with Signed => Zmod.signed w | Unsigned => Zmod.unsigned w end) mod 2 ^ 32 = Zmod.unsigned w.
Proof. destruct sg; [apply signed_mod | apply Z.mod_small, unsigned_range32]. Qed.

Definition sgz (sg: Signedness) (w: W) : Z := match sg with Signed => Zmod.signed w | Unsigned => Zmod.unsigned w end.

Lemma br_mul_low x y : mult_to_bits_half 32 Signed Signed (to_mw x) (to_mw y) Low = to_mw (Zmod.mul x y).
Proof.
  apply to_mw_ext. rewrite uint_mult, !sgn_to_mw, Zmod.unsigned_mul. fold (sgz Signed x). fold (sgz Signed y).
  cbn [sgz]. rewrite (Z.mul_mod (Zmod.signed x) (Zmod.signed y) (2 ^ 32)) by lia. rewrite !signed_mod. reflexivity.
Qed.

Lemma bitslice_hi (z: Z) : bitSlice z 32 64 = (z / 2 ^ 32) mod 2 ^ 32.
Proof.
  unfold bitSlice. change (64 - 32) with 32. rewrite <- Z.shiftr_div_pow2 by lia. Z.bitblast.
Qed.

Lemma br_mul_high s1 s2 x y : mult_to_bits_half 32 s1 s2 (to_mw x) (to_mw y) High
  = to_mw (Zmod.of_Z (2 ^ 32) (bitSlice (sgz s1 x * sgz s2 y) 32 64)).
Proof.
  apply to_mw_ext. rewrite uint_mult, !sgn_to_mw, Zmod.unsigned_of_Z, bitslice_hi. fold (sgz s1 x). fold (sgz s2 y).
  cbn [sgz]. rewrite Z.mod_mod by lia. reflexivity.
Qed.

(** Division et reste. *)
Definition minS : Z := - 2 ^ 31.

Lemma signed_range32 (w: W) : - 2 ^ 31 <= Zmod.signed w < 2 ^ 31.
Proof.
  pose proof (unsigned_range32 w). unfold Zmod.signed. 
  destruct (Z.double (Z.abs (Zmod.unsigned w)) <? Z.abs (2 ^ 32)) eqn:E.
  - rewrite Z.ltb_lt, Z.double_spec, Z.abs_eq in E by lia. cbn in E |- *. lia.
  - rewrite Z.ltb_nlt, Z.double_spec, Z.abs_eq in E by lia. cbn in E |- *. lia.
Qed.


Lemma mod32_small (k: Z) : - 2 ^ 31 <= k < 2 ^ 31 -> k mod 2 ^ 32 = if Z.leb 0 k then k else k + 2 ^ 32.
Proof.
  intros H. destruct (Z.leb_spec 0 k).
  - apply Z.mod_small. cbn in *. lia.
  - replace k with (k + 2 ^ 32 + (-1) * 2 ^ 32) at 1 by lia. rewrite Z.mod_add by lia.
    apply Z.mod_small. cbn in *. lia.
Qed.

Lemma signed_eq_iff (w: W) (k: Z) : - 2 ^ 31 <= k < 2 ^ 31 -> (Zmod.signed w = k <-> Zmod.unsigned w = k mod 2 ^ 32).
Proof.
  intros H. rewrite mod32_small by exact H. pose proof (unsigned_range32 w). unfold Zmod.signed.
  destruct (Z.double (Z.abs (Zmod.unsigned w)) <? Z.abs (2 ^ 32)) eqn:E.
  - rewrite Z.ltb_lt, Z.double_spec, Z.abs_eq in E by lia. cbn in *. destruct (Z.leb_spec 0 k); lia.
  - rewrite Z.ltb_nlt, Z.double_spec, Z.abs_eq in E by lia. cbn in *. destruct (Z.leb_spec 0 k); lia.
Qed.

Lemma eqb_of_Z (x: W) (k: Z) : Zmod.eqb x (Zmod.of_Z (2 ^ 32) k) = true <-> Zmod.unsigned x = k mod 2 ^ 32.
Proof.
  rewrite Zmod.eqb_eq. split.
  - intros ->. apply Zmod.unsigned_of_Z.
  - intros H. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_of_Z. exact H.
Qed.

Lemma uint_shamt_gen {n} (b: mword n) : uint (subrange_vec_dec b (log2_xlen - 1) 0) = uint b mod 32.
Proof.
  cbv -[uint bv_extract Z.modulo]. rewrite !uint_bv. rewrite bv_extract_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.of_N].
  rewrite Z.shiftr_0_r. reflexivity.
Qed.

Lemma br_slli x (sh: mword 6) : uint sh < 32 -> riscv_extras.shift_bits_left (to_mw x) (subrange_vec_dec sh (log2_xlen - 1) 0)
  = to_mw (Zmod.slu x (uint sh)).
Proof.
  intros Hs. apply to_mw_ext. unfold riscv_extras.shift_bits_left.
  change (int_of_mword false _) with (uint (subrange_vec_dec sh (log2_xlen - 1) 0)).
  pose proof (uint_range sh ltac:(cbn; lia)) as Hr. rewrite uint_shamt_gen.
  rewrite (Z.mod_small (uint sh) 32) by (cbn in Hr; lia).
  rewrite uint_shiftl by (cbn in Hr; lia). rewrite uint_to_mw, Zmod.unsigned_slu. reflexivity.
Qed.

Lemma br_srli x (sh: mword 6) : uint sh < 32 -> riscv_extras.shift_bits_right (to_mw x) (subrange_vec_dec sh (log2_xlen - 1) 0)
  = to_mw (Zmod.sru x (uint sh)).
Proof.
  intros Hs. apply to_mw_ext. unfold riscv_extras.shift_bits_right.
  change (int_of_mword false _) with (uint (subrange_vec_dec sh (log2_xlen - 1) 0)).
  pose proof (uint_range sh ltac:(cbn; lia)) as Hr. rewrite uint_shamt_gen.
  rewrite (Z.mod_small (uint sh) 32) by (cbn in Hr; lia).
  rewrite uint_shiftr by (cbn in Hr; lia). rewrite uint_to_mw, Zmod.unsigned_sru by (cbn in Hr; lia). reflexivity.
Qed.

Lemma br_srai x (sh: mword 6) : uint sh < 32 -> shift_bits_right_arith (to_mw x) (subrange_vec_dec sh (log2_xlen - 1) 0)
  = to_mw (Zmod.srs x (uint sh)).
Proof.
  intros Hs. apply to_mw_ext. unfold shift_bits_right_arith.
  pose proof (uint_range sh ltac:(cbn; lia)) as Hr. rewrite uint_shamt_gen.
  rewrite (Z.mod_small (uint sh) 32) by (cbn in Hr; lia).
  rewrite uint_ashiftr by (cbn in Hr; lia). rewrite sint_to_mw, Zmod.unsigned_srs by (cbn in Hr; lia). reflexivity.
Qed.

