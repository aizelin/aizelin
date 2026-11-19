(** * Chargements et rangements : [read_ram] pour quatre octets

    [runm_read_ram4_uint] : dans l'interprète avec lectures en mémoire, [read_ram Read_plain (Load Data)] sur quatre octets
    à l'adresse [a] réussit, rend la valeur [v] et l'état inchangé, et [uint v] est le mot little-endian formé des quatre
    octets de la mémoire ([memval_nat]).  Pièces : [memval_nat_range] (la valeur tient sur 8n bits),
    [uint_from_bytes4] (aller-retour d'octets, [SailBytes.v]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia Btauto.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailRun Aizelin.Sail.SailJump Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes.
Import Defs.
Local Open Scope Z_scope.

Lemma lt_pow2_of_bits (x N: Z) : 0 <= x -> 0 <= N -> (forall j, N <= j -> Z.testbit x j = false) -> x < 2 ^ N.
Proof.
  intros Hx HN Hb. destruct (Z_lt_dec x (2 ^ N)) as [H|H]; [exact H|exfalso].
  assert (Hpos: 0 < x) by (pose proof (Z.pow_pos_nonneg 2 N ltac:(lia) HN); lia).
  pose proof (Z.bit_log2 x Hpos) as B.
  assert (HL: N <= Z.log2 x).
  { assert (H2: 2 ^ N <= x) by lia. pose proof (Z.log2_le_mono _ _ H2) as L. rewrite Z.log2_pow2 in L by lia. exact L. }
  rewrite (Hb (Z.log2 x) HL) in B. discriminate.
Qed.

Lemma tb_hi (v K j: Z) : 0 <= K -> 0 <= v < 2 ^ K -> K <= j -> Z.testbit v j = false.
Proof.
  intros HK Hv Hj. rewrite <- (Z.mod_small v (2 ^ K)) by lia. apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma memval_nat_range (mem: pmem) (n: nat) : forall a, 0 <= memval_nat mem a n < 2 ^ (8 * Z.of_nat n).
Proof.
  induction n as [|k IH]; intros a; cbn [memval_nat].
  - change (2 ^ (8 * Z.of_nat 0)) with 1. lia.
  - specialize (IH (a + 1)) as [I0 I1].
    assert (M0: 0 <= mem a mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    assert (Hl: 0 <= Z.lor (mem a mod 256) (Z.shiftl (memval_nat mem (a + 1) k) 8)).
    { apply Z.lor_nonneg. split; [lia|]. apply Z.shiftl_nonneg. lia. }
    split; [exact Hl|].
    rewrite Nat2Z.inj_succ. replace (8 * Z.succ (Z.of_nat k)) with (8 * Z.of_nat k + 8) by lia.
    refine (lt_pow2_of_bits _ _ Hl _ _). { lia. }
    intros j Hj. rewrite Z.lor_spec. rewrite Z.shiftl_spec by lia.
    rewrite (tb_hi (mem a mod 256) 8 j) by (try (change (2 ^ 8) with 256); lia).
    rewrite (tb_hi (memval_nat mem (a + 1) k) (8 * Z.of_nat k) (j - 8)) by lia.
    reflexivity.
Qed.

Lemma runm_read_ram4 (a: physaddrbits) (ms: mstate) :
  runm (read_ram Read_plain (Load Data) (Physaddr a) 4 false) ms
  = Some ((from_bytes_le 4 (@bytes_of_bv 4 (Z_to_bv (8 * Z.to_N 4) (memval_nat (snd ms) (bv_unsigned a) 4))), default_meta), ms).
Proof. unfold read_ram. cbn. reflexivity. Qed.

Lemma runm_read_ram4_uint (a: physaddrbits) (ms: mstate) :
  exists v, runm (read_ram Read_plain (Load Data) (Physaddr a) 4 false) ms = Some ((v, default_meta), ms)
         /\ uint v = memval_nat (snd ms) (bv_unsigned a) 4.
Proof.
  eexists. split; [apply runm_read_ram4|].
  rewrite uint_from_bytes4. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  pose proof (memval_nat_range (snd ms) 4 (bv_unsigned a)) as R.
  change (Z.of_N (8 * Z.to_N 4)) with 32. change (Z.of_nat 4) with 4 in R.
  apply Z.mod_small. lia.
Qed.
