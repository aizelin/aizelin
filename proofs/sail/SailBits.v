(** * Tranches de bits : décider les gardes du décodeur de Sail sur un mot partiellement connu

    Le décodeur [encdec_backwards] du modèle est une cascade de gardes [eq_vec (subrange_vec_dec w hi lo) K].
    Un mot [w] est « connu » par un masque et une valeur : [Z.land (uint w) M = V].  Une garde dont une tranche
    contredit un bit connu est fausse ; une garde dont la tranche est entièrement connue et égale à [K] est vraie.
    Les deux critères se calculent sur des numéraux.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Import Defs.
Local Open Scope Z_scope.

Lemma cast_idx_unsigned {n m} (x : MachineWord.MachineWord.word n) (e : n = m) :
  bv_unsigned (MachineWord.MachineWord.cast_idx x e) = bv_unsigned x.
Proof. destruct e. unfold MachineWord.MachineWord.cast_idx. rewrite TypeCasts.cast_N_refl. reflexivity. Qed.

Lemma uint_bv' {n} (x: mword n) : uint x = bv_unsigned x.
Proof.
  unfold uint, MachineWord.MachineWord.word_to_N. pose proof (bv_unsigned_in_range _ x).
  rewrite Z2N.id by lia. reflexivity.
Qed.

Lemma uint_cast_Z {m n} (w: mword m) (E: m = n) : uint (cast_Z w E) = uint w.
Proof. unfold uint. exact (f_equal Z.of_N mword_to_N_cast_Z). Qed.

Lemma uint_subrange {n} (w: mword n) (hi lo: Z) : 0 <= lo -> 0 <= hi - lo + 1 ->
  uint (subrange_vec_dec w hi lo) = Z.shiftr (uint w) lo mod 2 ^ (hi - lo + 1).
Proof.
  intros Hlo Hm. unfold subrange_vec_dec.
  assert (E: Z.of_N (MachineWord.MachineWord.Z_idx (hi - lo + 1)) = hi - lo + 1)
    by (unfold MachineWord.MachineWord.Z_idx; rewrite Z2N.id by lia; reflexivity).
  rewrite (autocast_eq _ E). rewrite (uint_cast_Z _ E).
  rewrite uint_bv'. unfold to_word_idx. rewrite cast_idx_unsigned.
  unfold MachineWord.MachineWord.slice. rewrite bv_extract_unsigned.
  unfold bv_wrap, bv_modulus, MachineWord.MachineWord.Z_idx.
  rewrite uint_bv'. rewrite (Z2N.id (hi - lo + 1)) by lia. rewrite (Z2N.id lo) by lia. reflexivity.
Qed.

(** Mot connu. *)
Definition known (w: mword 32) (M V: Z) : Prop := Z.land (uint w) M = V.

Lemma known_bit w M V j : known w M V -> 0 <= j -> Z.testbit M j = true -> Z.testbit V j = Z.testbit (uint w) j.
Proof.
  intros H Hj HM. rewrite <- H. rewrite Z.land_spec, HM. apply Bool.andb_true_r.
Qed.

(** Bit [j] de la tranche. *)
Lemma slice_bit (w: mword 32) hi lo j : 0 <= lo -> 0 <= hi - lo + 1 -> lo <= j <= hi ->
  Z.testbit (uint (subrange_vec_dec w hi lo)) (j - lo) = Z.testbit (uint w) j.
Proof.
  intros Hlo Hm Hj. rewrite uint_subrange by assumption.
  rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia. f_equal. lia.
Qed.

(** Critère « faux » : un bit de la tranche est connu et diffère de celui de [K]. *)
Fixpoint bad_from (fuel: nat) (i lo kz M V: Z) : bool :=
  match fuel with
  | O => false
  | S f => (Z.testbit M i && negb (Bool.eqb (Z.testbit V i) (Z.testbit kz (i - lo)))) || bad_from f (i + 1) lo kz M V
  end.

Lemma bad_from_sound fuel i lo kz M V : bad_from fuel i lo kz M V = true ->
  exists j, i <= j < i + Z.of_nat fuel /\ Z.testbit M j = true /\ Z.testbit V j <> Z.testbit kz (j - lo).
Proof.
  revert i. induction fuel as [|f IH]; intros i H; [discriminate|].
  cbn [bad_from] in H. apply Bool.orb_true_iff in H as [H|H].
  - apply Bool.andb_true_iff in H as [H1 H2]. exists i. split; [lia|]. split; [exact H1|].
    intros E. rewrite E, Bool.eqb_reflx in H2. discriminate.
  - destruct (IH _ H) as (j & Hj & Hr). exists j. split; [lia | exact Hr].
Qed.

Lemma slice_false (w: mword 32) M V hi lo (K: mword (hi - lo + 1)) : known w M V -> 0 <= lo -> 0 <= hi - lo + 1 ->
  bad_from (Z.to_nat (hi - lo + 1)) lo lo (uint K) M V = true -> eq_vec (subrange_vec_dec w hi lo) K = false.
Proof.
  intros Hk Hlo Hm Hb. destruct (eq_vec (subrange_vec_dec w hi lo) K) eqn:E; [|reflexivity].
  exfalso. apply eq_vec_true_iff in E. destruct (bad_from_sound _ _ _ _ _ _ Hb) as (j & Hj & HM & Hne).
  rewrite Z2Nat.id in Hj by lia. apply Hne.
  rewrite <- E. rewrite (slice_bit w hi lo j) by lia. apply (known_bit w M V j Hk); [lia | exact HM].
Qed.

(** Critère « vrai » : tous les bits de la tranche sont connus et égaux à ceux de [K]. *)
Fixpoint good_from (fuel: nat) (i lo kz M V: Z) : bool :=
  match fuel with
  | O => true
  | S f => (Z.testbit M i && Bool.eqb (Z.testbit V i) (Z.testbit kz (i - lo))) && good_from f (i + 1) lo kz M V
  end.

Lemma good_from_sound fuel i lo kz M V : good_from fuel i lo kz M V = true ->
  forall j, i <= j < i + Z.of_nat fuel -> Z.testbit M j = true /\ Z.testbit V j = Z.testbit kz (j - lo).
Proof.
  revert i. induction fuel as [|f IH]; intros i H j Hj; [lia|].
  cbn [good_from] in H. apply Bool.andb_true_iff in H as [H H2]. apply Bool.andb_true_iff in H as [H1 H3].
  apply Bool.eqb_prop in H3. destruct (Z.eq_dec j i) as [->|Hne].
  - split; [exact H1 | exact H3].
  - apply (IH (i + 1) H2 j). lia.
Qed.


Lemma uint_high_false {n} (x: mword n) i : 0 <= n -> n <= i -> Z.testbit (uint x) i = false.
Proof.
  intros Hn Hi. pose proof (uint_range x ltac:(lia)) as R.
  destruct (Z.eq_dec (uint x) 0) as [Hz|Hz]; [rewrite Hz; apply Z.testbit_0_l|].
  apply Z.bits_above_log2; [lia|]. apply Z.log2_lt_pow2; [lia|].
  assert (2 ^ n <= 2 ^ i) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma slice_true (w: mword 32) M V hi lo (K: mword (hi - lo + 1)) : known w M V -> 0 <= lo -> 0 <= hi - lo + 1 ->
  good_from (Z.to_nat (hi - lo + 1)) lo lo (uint K) M V = true -> eq_vec (subrange_vec_dec w hi lo) K = true.
Proof.
  intros Hk Hlo Hm Hg. apply eq_vec_true_iff. apply bv_eq. rewrite <- !uint_bv'.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z_lt_dec i (hi - lo + 1)) as [Hlt|Hge].
  - pose proof (good_from_sound _ _ _ _ _ _ Hg (i + lo)) as G. rewrite Z2Nat.id in G by lia.
    destruct G as [HM HV]; [lia|]. replace (i + lo - lo) with i in HV by lia.
    rewrite <- HV. replace i with (i + lo - lo) at 1 by lia. rewrite (slice_bit w hi lo (i + lo)) by lia.
    symmetry. apply (known_bit w M V (i + lo) Hk); [lia | exact HM].
  - rewrite (uint_high_false K i) by lia.
    rewrite uint_subrange by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** Garde sur le mot entier : [eq_vec w K]. *)
Lemma word_false (w: mword 32) M V (K: mword 32) : known w M V ->
  bad_from 32 0 0 (uint K) M V = true -> eq_vec w K = false.
Proof.
  intros Hk Hb. destruct (eq_vec w K) eqn:E; [|reflexivity].
  exfalso. apply eq_vec_true_iff in E. destruct (bad_from_sound _ _ _ _ _ _ Hb) as (j & Hj & HM & Hne).
  apply Hne. rewrite <- E. replace (j - 0) with j by lia. apply (known_bit w M V j Hk); [lia | exact HM].
Qed.

Lemma word_true (w: mword 32) M V (K: mword 32) : known w M V ->
  good_from 32 0 0 (uint K) M V = true -> eq_vec w K = true.
Proof.
  intros Hk Hg. apply eq_vec_true_iff. apply bv_eq. rewrite <- !uint_bv'.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z_lt_dec i 32) as [Hlt|Hge].
  - pose proof (good_from_sound _ _ _ _ _ _ Hg i) as G. destruct G as [HM HV]; [cbn; lia|].
    replace (i - 0) with i in HV by lia. rewrite <- HV. symmetry. apply (known_bit w M V i Hk); [lia | exact HM].
  - rewrite (uint_high_false K i) by lia. rewrite (uint_high_false w i) by lia. reflexivity.
Qed.

(** Tranche entièrement connue : c'est une constante. *)
Lemma uint_of_int len k : 0 <= len -> uint (@mword_of_int len k) = k mod 2 ^ len.
Proof.
  intros Hl. rewrite uint_bv'. unfold mword_of_int, MachineWord.MachineWord.Z_to_word.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus, MachineWord.MachineWord.Z_idx.
  rewrite Z2N.id by lia. reflexivity.
Qed.

Lemma slice_const (w: mword 32) M V hi lo : known w M V -> 0 <= lo -> 0 <= hi - lo + 1 ->
  good_from (Z.to_nat (hi - lo + 1)) lo lo (Z.shiftr V lo mod 2 ^ (hi - lo + 1)) M V = true ->
  subrange_vec_dec w hi lo = @mword_of_int (hi - lo + 1) (Z.shiftr V lo mod 2 ^ (hi - lo + 1)).
Proof.
  intros Hk Hlo Hm Hg. apply eq_vec_true_iff. apply (slice_true w M V hi lo _ Hk Hlo Hm).
  rewrite uint_of_int by lia. rewrite Z.mod_mod by (apply Z.pow_nonzero; lia). exact Hg.
Qed.
