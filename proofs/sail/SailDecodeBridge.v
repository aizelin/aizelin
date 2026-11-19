(** * Ponts entre les champs lus par les deux décodeurs

    Les tranches de Sail ([subrange_vec_dec], mots de bits) et celles de riscv-coq ([bitSlice], entiers) :
    registres, immédiat de 12 bits signé, champ de décalage, immédiat de [LUI]/[AUIPC].

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import coqutil.Z.BitOps riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ.
Import Defs.
Local Open Scope Z_scope.

Lemma uint_slice (w: mword 32) hi lo : 0 <= lo -> lo <= hi -> uint (subrange_vec_dec w hi lo) = bitSlice (uint w) lo (hi + 1).
Proof.
  intros Hl Hh. rewrite uint_subrange by lia. rewrite bitSlice_shr by lia. f_equal. f_equal. lia.
Qed.

Lemma sint_smod {n} (x: mword n) : 1 <= n -> sint x = Z.smodulo (uint x) (2 ^ n).
Proof.
  intros Hn. unfold sint, MachineWord.MachineWord.word_to_Z, bv_signed, bv_swrap. rewrite <- uint_bv'.
  unfold bv_wrap, bv_half_modulus, bv_modulus. unfold MachineWord.MachineWord.Z_idx. rewrite (Z2N.id n) by lia. unfold Z.smodulo, Z.omodulo. rewrite Z.quot_div_nonneg by (try apply Z.pow_nonneg; lia). generalize (2 ^ n); intros p. generalize (uint x); intros u. rewrite Z.sub_opp_r. ring.
Qed.

Lemma sint_slice12 (w: mword 32) : sint (subrange_vec_dec w 31 20) = signExtend 12 (bitSlice (uint w) 20 32).
Proof.
  rewrite (sint_smod (subrange_vec_dec w 31 20)) by lia.
  rewrite uint_slice by lia. unfold signExtend. reflexivity.
Qed.

Lemma uint_concat {a b} (x: mword a) (y: mword b) : 0 <= a -> 0 <= b -> uint (concat_vec x y) = Z.lor (Z.shiftl (uint x) b) (uint y).
Proof.
  intros Ha Hb. unfold concat_vec. 
  assert (E: Z.of_N (Z.to_N a + Z.to_N b)%N = a + b) by (rewrite N2Z.inj_add, !Z2N.id by lia; reflexivity).
  rewrite (autocast_eq _ E). rewrite uint_cast_Z. unfold to_word_idx. rewrite uint_bv', cast_idx_unsigned.
  unfold MachineWord.MachineWord.concat. rewrite bv_concat_unsigned. rewrite !uint_bv'. unfold MachineWord.MachineWord.Z_idx. rewrite Z2N.id by lia. reflexivity. reflexivity.
Qed.

Lemma sint_uimm (w: mword 32) : sint (concat_vec (subrange_vec_dec w 31 12) (Ox"000")) =
  signExtend 32 (Z.shiftl (bitSlice (uint w) 12 32) 12).
Proof.
  rewrite (sint_smod (concat_vec (subrange_vec_dec w 31 12) (Ox"000"))) by lia.
  rewrite uint_concat by lia. rewrite uint_slice by lia.
  assert (uint (Ox"000" : mword 12) = 0) by (rewrite uint_bv'; reflexivity). rewrite H. rewrite Z.lor_0_r.
  unfold signExtend. reflexivity.
Qed.

(** Le champ de décalage de 6 bits est inférieur à 32 quand le bit 25 est connu nul. *)
Lemma shamt_lt (w: mword 32) M V : known w M V -> Z.testbit M 25 = true -> Z.testbit V 25 = false ->
  uint (subrange_vec_dec w 25 20) < 32.
Proof.
  intros Hk HM HV. pose proof (known_bit w M V 25 Hk ltac:(lia) HM) as B. rewrite HV in B.
  rewrite uint_slice by lia. rewrite bitSlice_shr by lia. 
  pose proof (Z.mod_pos_bound (Z.shiftr (uint w) 20) (2 ^ (26 - 20)) ltac:(apply Z.pow_pos_nonneg; lia)) as R.
  destruct (Z_lt_dec (Z.shiftr (uint w) 20 mod 2 ^ (26 - 20)) 32) as [L|G]; [exact L|exfalso].
  assert (T: Z.testbit (Z.shiftr (uint w) 20 mod 2 ^ (26 - 20)) 5 = true).
  { rewrite Z.testbit_true by lia.
    replace (Z.shiftr (uint w) 20 mod 2 ^ (26 - 20) / 2 ^ 5) with 1; [reflexivity|].
    change (2 ^ (26 - 20)) with 64 in *. change (2 ^ 5) with 32. 
    apply Z.div_unique_pos with (r := Z.shiftr (uint w) 20 mod 64 - 32); lia. }
  rewrite Z.mod_pow2_bits_low in T by lia. rewrite Z.shiftr_spec in T by lia.
  replace (5 + 20) with 25 in T by lia. rewrite <- B in T. discriminate.
Qed.

(** Les champs de registre et de décalage, sous la forme où la spécification les lit. *)
Lemma f_rd (w: mword 32) : uint (subrange_vec_dec w 11 7) = bitSlice (uint w) 7 12.
Proof. rewrite uint_slice by lia. reflexivity. Qed.
Lemma f_rs1 (w: mword 32) : uint (subrange_vec_dec w 19 15) = bitSlice (uint w) 15 20.
Proof. rewrite uint_slice by lia. reflexivity. Qed.
Lemma f_rs2 (w: mword 32) : uint (subrange_vec_dec w 24 20) = bitSlice (uint w) 20 25.
Proof. rewrite uint_slice by lia. reflexivity. Qed.
Lemma f_sh (w: mword 32) : uint (subrange_vec_dec w 25 20) = bitSlice (uint w) 20 26.
Proof. rewrite uint_slice by lia. reflexivity. Qed.
