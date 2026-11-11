(** * Mêmes critères que [SailBits.v], pour le décodeur de riscv-coq (entiers [Z], [bitSlice])

    [decode] de riscv-coq compare des tranches [bitSlice inst lo hi] à des constantes avec [Z.eqb].  Pour un mot
    connu par un masque et une valeur ([Z.land inst M = V]), une comparaison dont un bit connu contredit la
    constante est fausse, une comparaison dont tous les bits sont connus et égaux est vraie.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
Require Import riscv.Utility.BitSlice.
Require Import Aizelin.Sail.SailBits.
Local Open Scope Z_scope.

Definition knownz (x M V: Z) : Prop := Z.land x M = V.

Lemma bitSlice_shr x s e : 0 <= s -> s <= e -> bitSlice x s e = Z.shiftr x s mod 2 ^ (e - s).
Proof. intros Hs He. rewrite bitSlice_alt by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma knownz_bit x M V j : knownz x M V -> 0 <= j -> Z.testbit M j = true -> Z.testbit V j = Z.testbit x j.
Proof. intros H Hj HM. rewrite <- H. rewrite Z.land_spec, HM. apply Bool.andb_true_r. Qed.

Lemma slicez_bit x s e j : 0 <= s -> s <= e -> s <= j < e -> Z.testbit (bitSlice x s e) (j - s) = Z.testbit x j.
Proof.
  intros Hs He Hj. rewrite bitSlice_shr by lia. rewrite Z.mod_pow2_bits_low by lia.
  rewrite Z.shiftr_spec by lia. f_equal. lia.
Qed.

Lemma eqbz_false x M V s e K : knownz x M V -> 0 <= s -> s <= e ->
  bad_from (Z.to_nat (e - s)) s s K M V = true -> Z.eqb (bitSlice x s e) K = false.
Proof.
  intros Hk Hs He Hb. destruct (Z.eqb (bitSlice x s e) K) eqn:E; [|reflexivity].
  exfalso. apply Z.eqb_eq in E. destruct (bad_from_sound _ _ _ _ _ _ Hb) as (j & Hj & HM & Hne).
  rewrite Z2Nat.id in Hj by lia. apply Hne.
  rewrite <- E. rewrite (slicez_bit x s e j) by lia. apply (knownz_bit x M V j Hk); [lia | exact HM].
Qed.

Lemma bitSlice_high x s e i : 0 <= s -> s <= e -> e - s <= i -> Z.testbit (bitSlice x s e) i = false.
Proof. intros. rewrite bitSlice_shr by lia. apply Z.mod_pow2_bits_high; lia. Qed.

Lemma K_high K n i : 0 <= K < 2 ^ n -> n <= i -> Z.testbit K i = false.
Proof.
  intros R Hi. destruct (Z.eq_dec K 0) as [->|Hz]; [apply Z.testbit_0_l|].
  apply Z.bits_above_log2; [lia|]. apply Z.log2_lt_pow2; [lia|].
  assert (2 ^ n <= 2 ^ i) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma eqbz_true x M V s e K : knownz x M V -> 0 <= s -> s <= e -> (Z.leb 0 K && Z.ltb K (2 ^ (e - s)))%bool = true ->
  good_from (Z.to_nat (e - s)) s s K M V = true -> Z.eqb (bitSlice x s e) K = true.
Proof.
  intros Hk Hs He RK Hg. apply Z.eqb_eq. apply Z.bits_inj'. intros i Hi.
  destruct (Z_lt_dec i (e - s)) as [Hlt|Hge].
  - pose proof (good_from_sound _ _ _ _ _ _ Hg (i + s)) as G. rewrite Z2Nat.id in G by lia.
    destruct G as [HM HV]; [lia|]. replace (i + s - s) with i in HV by lia.
    rewrite <- HV. replace i with (i + s - s) at 1 by lia. rewrite (slicez_bit x s e (i + s)) by lia.
    symmetry. apply (knownz_bit x M V (i + s) Hk); [lia | exact HM].
  - rewrite (K_high K (e - s) i) by lia. apply bitSlice_high; lia.
Qed.
