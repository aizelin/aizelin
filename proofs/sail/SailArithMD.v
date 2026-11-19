(** * Ponts de division et de reste (signés et non signés)

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailExec Aizelin.Sail.SailArith.
Import Defs.
Local Open Scope Z_scope.

Definition neg1 : W := Zmod.opp (Zmod.of_Z (2 ^ 32) 1).
Definition spec_div (x y: W) : W :=
  if andb (Zmod.eqb x (Zmod.of_Z (2 ^ 32) (- 2 ^ 31))) (Zmod.eqb y neg1) then x
  else if Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) then neg1 else Zmod.squot x y.

Lemma unsigned_neg1 : Zmod.unsigned neg1 = 4294967295.
Proof. unfold neg1. rewrite Zmod.unsigned_opp, Zmod.unsigned_of_Z. reflexivity. Qed.

Lemma quot_bound a b : b <> 0 -> Z.abs (Z.quot a b) <= Z.abs a.
Proof. intros H. rewrite <- Z.quot_abs by exact H. apply Z.quot_le_upper_bound; [lia | nia]. Qed.

Lemma eqb_zero (y: W) : Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) = true <-> Zmod.signed y = 0.
Proof. rewrite eqb_of_Z. rewrite (signed_eq_iff y 0) by (cbn; lia). reflexivity. Qed.

Lemma eqb_minS (x: W) : Zmod.eqb x (Zmod.of_Z (2 ^ 32) (- 2 ^ 31)) = true <-> Zmod.signed x = - 2 ^ 31.
Proof. rewrite eqb_of_Z. rewrite (signed_eq_iff x (- 2 ^ 31)) by (cbn; lia). reflexivity. Qed.

Lemma eqb_neg1 (y: W) : Zmod.eqb y neg1 = true <-> Zmod.signed y = - 1.
Proof.
  rewrite Zmod.eqb_eq. rewrite (signed_eq_iff y (-1)) by (cbn; lia).
  split; intros H; [rewrite H; apply unsigned_neg1 | ].
  apply Zmod.unsigned_inj. rewrite unsigned_neg1, H. reflexivity.
Qed.

Lemma iff_false (b: bool) (P: Prop) : (b = true <-> P) -> ~ P -> b = false.
Proof. intros H np. destruct b; [exfalso; apply np, H; reflexivity | reflexivity]. Qed.

Lemma br_div_s x y : sail_div false (to_mw x) (to_mw y) = to_mw (spec_div x y).
Proof.
  unfold sail_div, spec_div. apply to_mw_ext. rewrite uint_trunc32. rewrite !sint_to_mw. cbn [negb andb].
  pose proof (signed_range32 x) as Rx. pose proof (signed_range32 y) as Ry.
  pose proof (eqb_zero y) as E0. pose proof (eqb_minS x) as Em. pose proof (eqb_neg1 y) as En.
  unfold riscv_extras.tdiv_int.
  change (pow2 (xlen - 1)) with (2 ^ 31).
  destruct (Z.eqb_spec (Zmod.signed y) 0) as [Hy0|Hy0].
  - assert (B0: Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) = true) by (apply E0; exact Hy0).
    assert (B1: Zmod.eqb y neg1 = false) by (apply (iff_false _ _ En); lia).
    rewrite B0, B1, Bool.andb_false_r. change (if false then x else neg1) with neg1. rewrite unsigned_neg1. reflexivity.
  - pose proof (quot_bound (Zmod.signed x) (Zmod.signed y) Hy0) as Qb.
    pose proof (Z.quot_rem' (Zmod.signed x) (Zmod.signed y)) as Qr.
    pose proof (Z.rem_bound_abs (Zmod.signed x) (Zmod.signed y) Hy0) as Rb.
    assert (B0: Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) = false) by (apply (iff_false _ _ E0); exact Hy0).
    destruct (Zmod.signed x ÷ Zmod.signed y >=? 2 ^ 31) eqn:Hov.
    + apply Z.geb_le in Hov.
      assert (Hq: Zmod.signed x ÷ Zmod.signed y = 2 ^ 31) by (cbn in *; lia).
      rewrite Hq in Qr. cbn in *.
      assert (Hx: Zmod.signed x = - 2 ^ 31) by lia. assert (Hy: Zmod.signed y = - 1) by lia.
      assert (B1: Zmod.eqb x (Zmod.of_Z (2 ^ 32) (- 2 ^ 31)) = true) by (apply Em; exact Hx).
      assert (B2: Zmod.eqb y neg1 = true) by (apply En; exact Hy).
      rewrite B1, B2. cbn [andb]. symmetry. apply (signed_eq_iff x (- 2 ^ 31) ltac:(cbn; lia)). exact Hx.
    + assert (B3: andb (Zmod.eqb x (Zmod.of_Z (2 ^ 32) (- 2 ^ 31))) (Zmod.eqb y neg1) = false).
      { destruct (Zmod.eqb x (Zmod.of_Z (2 ^ 32) (- 2 ^ 31))) eqn:Bx; [|reflexivity].
        destruct (Zmod.eqb y neg1) eqn:By; [|reflexivity].
        pose proof (proj1 Em eq_refl) as Bx1. pose proof (proj1 En eq_refl) as By1. exfalso. clear Bx By.
        rewrite Bx1, By1 in Hov. vm_compute in Hov. discriminate. }
      rewrite B3, B0. unfold Zmod.squot. rewrite Zmod.unsigned_of_Z.
      destruct (Z.eqb_spec (Zmod.signed y) 0); [contradiction|]. 
      reflexivity.
Qed.

Definition spec_divu (x y: W) : W :=
  if Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) then Zmod.of_Z (2 ^ 32) (2 ^ 32 - 1) else Zmod.udiv x y.

Lemma eqb_zero_u (y: W) : Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) = true <-> Zmod.unsigned y = 0.
Proof. rewrite eqb_of_Z. reflexivity. Qed.

Lemma br_div_u x y : sail_div true (to_mw x) (to_mw y) = to_mw (spec_divu x y).
Proof.
  unfold sail_div, spec_divu. apply to_mw_ext. rewrite uint_trunc32. rewrite !uint_to_mw. cbn [negb andb].
  unfold riscv_extras.tdiv_int.
  pose proof (unsigned_range32 x). pose proof (unsigned_range32 y). pose proof (eqb_zero_u y) as E0.
  destruct (Z.eqb_spec (Zmod.unsigned y) 0) as [Hz|Hz].
  - assert (B0: Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) = true) by (apply E0; exact Hz). rewrite B0.
    rewrite Zmod.unsigned_of_Z. reflexivity.
  - assert (B0: Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) = false) by (apply (iff_false _ _ E0); exact Hz). rewrite B0.
    rewrite Zmod.unsigned_udiv by exact Hz. rewrite Z.quot_div_nonneg by lia. reflexivity.
Qed.

Definition spec_rem (x y: W) : W :=
  if andb (Zmod.eqb x (Zmod.of_Z (2 ^ 32) (- 2 ^ 31))) (Zmod.eqb y neg1) then Zmod.of_Z (2 ^ 32) 0
  else if Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) then x else Zmod.srem x y.

Lemma br_rem_s x y : sail_rem false (to_mw x) (to_mw y) = to_mw (spec_rem x y).
Proof.
  unfold sail_rem, spec_rem. apply to_mw_ext. rewrite uint_trunc32. rewrite !sint_to_mw. cbn [negb andb].
  pose proof (signed_range32 x) as Rx. pose proof (signed_range32 y) as Ry.
  pose proof (eqb_zero y) as E0. pose proof (eqb_minS x) as Em. pose proof (eqb_neg1 y) as En.
  unfold riscv_extras.tmod_int.
  destruct (Z.eqb_spec (Zmod.signed y) 0) as [Hy0|Hy0].
  - assert (B0: Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) = true) by (apply E0; exact Hy0).
    assert (B1: Zmod.eqb y neg1 = false) by (apply (iff_false _ _ En); lia).
    rewrite B0, B1, Bool.andb_false_r. change (if false then Zmod.of_Z (2 ^ 32) 0 else x) with x.
    cbn [orb]. rewrite signed_mod. reflexivity.
  - assert (B0: Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) = false) by (apply (iff_false _ _ E0); exact Hy0).
    rewrite B0. unfold Zmod.srem.
    destruct (Zmod.eqb x (Zmod.of_Z (2 ^ 32) (- 2 ^ 31))) eqn:Bx; destruct (Zmod.eqb y neg1) eqn:By; cbn [andb];
      rewrite Zmod.unsigned_of_Z; try reflexivity.
    pose proof (proj1 Em eq_refl) as Hx. pose proof (proj1 En eq_refl) as Hy. rewrite Hx, Hy. vm_compute. reflexivity.
Qed.

Definition spec_remu (x y: W) : W := if Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) then x else Zmod.umod x y.

Lemma br_rem_u x y : sail_rem true (to_mw x) (to_mw y) = to_mw (spec_remu x y).
Proof.
  unfold sail_rem, spec_remu. apply to_mw_ext. rewrite uint_trunc32. rewrite !uint_to_mw. cbn [negb andb].
  unfold riscv_extras.tmod_int.
  pose proof (unsigned_range32 x). pose proof (unsigned_range32 y). pose proof (eqb_zero_u y) as E0.
  destruct (Z.eqb_spec (Zmod.unsigned y) 0) as [Hz|Hz].
  - assert (B0: Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) = true) by (apply E0; exact Hz). rewrite B0.
    apply Z.mod_small. lia.
  - assert (B0: Zmod.eqb y (Zmod.of_Z (2 ^ 32) 0) = false) by (apply (iff_false _ _ E0); exact Hz). rewrite B0.
    rewrite Zmod.unsigned_umod. rewrite Z.rem_mod_nonneg by lia. apply Z.mod_small.
    pose proof (Z.mod_pos_bound (Zmod.unsigned x) (Zmod.unsigned y) ltac:(lia)). lia.
Qed.
