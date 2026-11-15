(** * Relation entre les registres PMP de Sail et ceux de la spécification : lemmes de champs

    La spécification ([PmpSpec]) a quatre entrées : [pmpcfg0] (octet par octet) et [pmpaddr0..3] ; Sail a [pmpcfg_n] (vecteur
    d'octets) et [pmpaddr_n].  La relation est l'égalité des valeurs : [uint (octet i de pmpcfg_n) = pmp_cfg cfg0 i] et
    [uint (pmpaddr_n i) = a_i].  Ce fichier donne les lemmes de champs qui la rendent utilisable :
    - [pmpTORBound_0] : le grain du modèle est 0, [pmpTORBound x 0 = x] ;
    - [cfgA_tor] / [cfgA_off] : si le bit haut du champ A est nul (masque WARL de la spécification, décision P1), le champ A de
      Sail vaut [01] (TOR) quand le bit 3 de l'octet est 1, [00] (OFF) sinon ;
    - [cfgR_bit] / [cfgW_bit] : le bit R / W de Sail est le bit 0 / 1 de l'octet.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailBits Aizelin.Sail.SailJump
  Aizelin.Sail.SailMemPmp.
Import Defs.
Local Open Scope Z_scope.

Lemma mword_eq_uint' {n} (a b: mword n) : uint a = uint b -> a = b.
Proof. intros H. rewrite !uint_bv' in H. apply bv_eq. exact H. Qed.

Lemma pmpTORBound_0 (x: mword 32) : pmpTORBound x 0 = x.
Proof.
  unfold pmpTORBound.
  assert (E: not_vec (zero_extend' 32 (ones (Z.min 0 xlen))) = (ones 32 : mword 32)) by reflexivity.
  rewrite E. apply mword_eq_uint'. rewrite uint_and_vec.
  assert (U: uint (ones 32 : mword 32) = 2 ^ 32 - 1) by (unfold uint; vm_compute; reflexivity).
  rewrite U. replace (2 ^ 32 - 1) with (Z.ones 32) by (rewrite Z.ones_equiv; lia). rewrite Z.land_ones by lia.
  pose proof (uint_range32 x) as R. apply Z.mod_small. exact R.
Qed.

Lemma eq_vec1 (v: mword 1) : eq_vec v (('b"1") : mword 1) = Z.eqb (uint v) 1.
Proof.
  destruct (Z.eqb_spec (uint v) 1) as [E|E].
  - apply eq_vec_true_iff. apply mword_eq_uint'. rewrite E. reflexivity.
  - destruct (eq_vec v (('b"1") : mword 1)) eqn:Q; [|reflexivity].
    apply eq_vec_true_iff in Q. exfalso. apply E. rewrite Q. reflexivity.
Qed.

Lemma testbit0_eqb (c: Z) : Z.testbit c 0 = Z.eqb (c mod 2) 1.
Proof.
  assert (H: Z.testbit (c mod 2 ^ 1) 0 = Z.testbit c 0) by (apply Z.mod_pow2_bits_low; lia).
  change (2 ^ 1) with 2 in H. rewrite <- H.
  pose proof (Z.mod_pos_bound c 2 ltac:(lia)) as B.
  assert (c mod 2 = 0 \/ c mod 2 = 1) as [E|E] by lia; rewrite E; reflexivity.
Qed.

Lemma two_bits (c: Z) :
  Z.shiftr c 3 mod 2 ^ 2 = (if Z.testbit c 3 then 1 else 0) + 2 * (if Z.testbit c 4 then 1 else 0).
Proof.
  remember (Z.shiftr c 3 mod 2 ^ 2) as d eqn:Hd.
  assert (h0: Z.testbit d 0 = Z.testbit c 3).
  { rewrite Hd. rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia. reflexivity. }
  assert (h1: Z.testbit d 1 = Z.testbit c 4).
  { rewrite Hd. rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia. reflexivity. }
  pose proof (Z.mod_pos_bound (Z.shiftr c 3) (2 ^ 2) ltac:(lia)) as B. rewrite <- Hd in B. change (2 ^ 2) with 4 in B.
  assert (d = 0 \/ d = 1 \/ d = 2 \/ d = 3) as [E|[E|[E|E]]] by lia; rewrite <- h0, <- h1; rewrite E; reflexivity.
Qed.

Lemma cfgA (x: mword 8) :
  Z.testbit (uint x) 4 = false ->
  subrange_vec_dec x 4 3 = ((if Z.testbit (uint x) 3 then ('b"01") else ('b"00")) : mword 2).
Proof.
  intros H4. apply mword_eq_uint'. rewrite uint_subrange by lia. change (4 - 3 + 1) with 2.
  rewrite two_bits, H4. destruct (Z.testbit (uint x) 3); vm_compute; reflexivity.
Qed.

Lemma cfgA_tor (x: mword 8) : Z.testbit (uint x) 4 = false -> Z.testbit (uint x) 3 = true -> subrange_vec_dec x 4 3 = (('b"01") : mword 2).
Proof. intros H4 H3. rewrite (cfgA x H4), H3. reflexivity. Qed.

Lemma cfgA_off (x: mword 8) : Z.testbit (uint x) 4 = false -> Z.testbit (uint x) 3 = false -> subrange_vec_dec x 4 3 = (('b"00") : mword 2).
Proof. intros H4 H3. rewrite (cfgA x H4), H3. reflexivity. Qed.

Lemma cfgR (x: mword 8) : eq_vec (_get_Pmpcfg_ent_R x) (('b"1") : mword 1) = Z.testbit (uint x) 0.
Proof.
  unfold _get_Pmpcfg_ent_R. rewrite eq_vec1.
  assert (U: uint (subrange_vec_dec x 0 0 : mword 1) = Z.shiftr (uint x) 0 mod 2 ^ (0 - 0 + 1)) by exact (uint_subrange x 0 0 ltac:(lia) ltac:(lia)).
  rewrite U. change (0 - 0 + 1) with 1. rewrite Z.shiftr_0_r. change (2 ^ 1) with 2. rewrite testbit0_eqb. reflexivity.
Qed.

Lemma cfgW (x: mword 8) : eq_vec (_get_Pmpcfg_ent_W x) (('b"1") : mword 1) = Z.testbit (uint x) 1.
Proof.
  unfold _get_Pmpcfg_ent_W. rewrite eq_vec1.
  assert (U: uint (subrange_vec_dec x 1 1 : mword 1) = Z.shiftr (uint x) 1 mod 2 ^ (1 - 1 + 1)) by exact (uint_subrange x 1 1 ltac:(lia) ltac:(lia)).
  rewrite U. change (1 - 1 + 1) with 1. change (2 ^ 1) with 2.
  assert (E: Z.testbit (uint x) 1 = Z.testbit (Z.shiftr (uint x) 1) 0) by (rewrite Z.shiftr_spec by lia; reflexivity).
  rewrite E, testbit0_eqb. reflexivity.
Qed.
