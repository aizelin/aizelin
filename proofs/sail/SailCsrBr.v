(** * CSR : ponts entre opérations sur les mots de Sail et sur les [W] de la spécification

    [br_not], [br_zext5], [gz_regidx], [gz_imm] : les opérandes de [csrrs], [csrrc] et des formes immédiates.

    Axiomes : aucun. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailDecode Aizelin.Sail.SailMemAccess Aizelin.Sail.SailCsr.
Import Defs.
Local Open Scope Z_scope.

Lemma uint_not_vec (x: mword 32) : uint (not_vec x) = 2 ^ 32 - 1 - uint x.
Proof.
  pose proof (uint_range32 x) as R. rewrite !uint_bv in *. unfold not_vec, word_unop, MachineWord.MachineWord.not. rewrite bv_not_unsigned.
  unfold bv_wrap, bv_modulus. cbn.
  match goal with |- context [bv_unsigned ?a] => pose proof (bv_unsigned_in_range _ a) as R2 end.
  unfold bv_modulus in R2. cbn in R2. change (2 ^ 32) with 4294967296 in *.
  symmetry. apply (Z.mod_unique_pos _ _ (-1)).
  - lia.
  - match goal with |- context [Z.lnot ?a] => pose proof (Z.add_lnot_diag a) end. lia.
Qed.

Lemma lxor_ones (x: Z) : 0 <= x < 2 ^ 32 -> Z.lxor x (2 ^ 32 - 1) = 2 ^ 32 - 1 - x.
Proof.
  intros R. assert (Hone : 2 ^ 32 - 1 = Z.ones 32) by (rewrite Z.ones_equiv; lia). rewrite Hone.
  assert (Hland : Z.land x (Z.lxor x (Z.ones 32)) = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.lxor_spec, Z.bits_0.
    destruct (Z_lt_dec n 32) as [Hl|Hl].
    - rewrite Z.ones_spec_low by lia. destruct (Z.testbit x n); reflexivity.
    - rewrite Z.ones_spec_high by lia. rewrite <- (Z.mod_small x (2 ^ 32)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
  pose proof (Z.add_nocarry_lxor _ _ Hland) as E.
  rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l in E. lia.
Qed.

Lemma br_not (x: W) : not_vec (to_mw x) = to_mw (lnot x).
Proof.
  apply to_mw_ext. rewrite uint_not_vec, uint_to_mw.
  change (lnot x) with (Zmod.xor x maxUnsigned).
  rewrite bits.unsigned_xor.
  pose proof (Zmod.unsigned_range x) as R. cbn in R.
  change (Zmod.unsigned (maxUnsigned : W)) with (2 ^ 32 - 1).
  rewrite lxor_ones by lia. lia.
Qed.

Lemma uint_zeros5 : uint (zeros' 5 : mword 5) = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma gz_imm (imm: mword 5) : eq_vec imm (zeros' 5) = Z.eqb (uint imm) 0.
Proof.
  destruct (eq_vec imm (zeros' 5)) eqn:E.
  - apply eq_vec_true_iff in E. subst imm. rewrite uint_zeros5. reflexivity.
  - symmetry. apply Z.eqb_neq. intros H. apply eq_vec_false_iff in E. apply E. apply mw_ext_gen. rewrite H, uint_zeros5. reflexivity.
Qed.

Lemma uint_zreg_i : uint (zero_extend' 5 ('b"00" : mword 2) : mword 5) = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma gz_regidx (r: regidx) : generic_eq r zreg = Z.eqb (ridx r) 0.
Proof.
  destruct r as [i]. cbn [ridx]. unfold generic_eq. unfold zreg.
  destruct (Z.eqb_spec (uint i) 0) as [H|H].
  - rewrite bool_decide_eq_true. f_equal. apply mw_ext_gen. rewrite H, uint_zreg_i. reflexivity.
  - rewrite bool_decide_eq_false. intros E. apply H. injection E as E. rewrite E. exact uint_zreg_i.
Qed.

Lemma zext5 (imm: mword 5) : zero_extend' 32 imm = to_mw (Zmod.of_Z (2 ^ 32) (uint imm)).
Proof.
  apply mw_ext. rewrite uint_to_mw. rewrite Zmod.unsigned_of_Z.
  pose proof (uint_range imm) as R. cbn in R. specialize (R ltac:(lia)).
  rewrite Z.mod_small by (cbn in *; lia).
  unfold zero_extend'. erewrite uint_zext; [reflexivity | lia | lia].
Qed.
