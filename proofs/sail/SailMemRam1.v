(** * Chargements et rangements : [read_ram] pour un octet

    [uint_from_bytes1] : aller-retour d'octets de [from_bytes_le] pour 1 octet.  [runm_read_ram1_uint] : dans [runm],
    [read_ram Read_plain (Load Data)] sur un octet à l'adresse [a] réussit, rend [v] et l'état inchangé, et [uint v] est
    l'octet de la mémoire à [a] ([memval_nat] sur 1 octet).  Première largeur autre que 4 octets, pour LB/LBU.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia Btauto.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailRun Aizelin.Sail.SailJump Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam Aizelin.Sail.SailArith.
Import Defs.
Local Open Scope Z_scope.

Lemma uint_from_bytes1 (x: bv (8 * Z.to_N 1)) : uint (from_bytes_le 1 (@bytes_of_bv 1 x)) = bv_unsigned x.
Proof.
  unfold from_bytes_le, foreach_Z_up. cbn [foreach_Z_up'].
  change (Z.abs_nat (0 - (1 - 1))) with 0%nat. cbn [foreach_Z_up' Z.add Z.mul Z.leb Z.compare Pos.add Pos.mul Pos.compare Pos.compare_cont Nat.add sumbool_of_bool]. cbn.
  cbv -[update_subrange_vec_dec zeros autocast vec_access_dec list_init bv_extract uint list_init_length].
  cbv -[update_subrange_vec_dec zeros autocast bv_extract uint].
  rewrite !uint_update_sub by lia.
  unfold autocast.
  repeat (match goal with |- context [match Z.eq_dec ?a ?b with left _ => _ | right _ => _ end] =>
            destruct (Z.eq_dec a b) as [?e|?n]; [|exfalso; apply n; reflexivity] end).
  rewrite !uint_cast_Z.
  assert (U0: uint (zeros 8) = 0) by (unfold uint; cbn; reflexivity).
  rewrite U0.
  rewrite !uint_bv'. rewrite !bv_extract_unsigned. unfold bv_wrap, bv_modulus.
  pose proof (bv_unsigned_in_range _ x) as R. cbn in R.
  change (Z.of_N 0) with 0. change (Z.of_N 8) with 8.
  rewrite Z.shiftr_0_r, Z.shiftl_0_r, Z.land_0_l, Z.lor_0_l.
  change (let (b, _) := x in b) with (bv_unsigned x).
  unfold bv_modulus in R. change (Z.of_N (8 * 1)) with 8 in R.
  apply Z.mod_small. exact R.
Qed.

Lemma runm_read_ram1 (a: physaddrbits) (ms: mstate) :
  runm (read_ram Read_plain (Load Data) (Physaddr a) 1 false) ms
  = Some ((from_bytes_le 1 (@bytes_of_bv 1 (Z_to_bv (8 * Z.to_N 1) (memval_nat (snd ms) (bv_unsigned a) 1))), default_meta), ms).
Proof. unfold read_ram. cbn. reflexivity. Qed.

Lemma runm_read_ram1_uint (a: physaddrbits) (ms: mstate) :
  exists v, runm (read_ram Read_plain (Load Data) (Physaddr a) 1 false) ms = Some ((v, default_meta), ms)
         /\ uint v = memval_nat (snd ms) (bv_unsigned a) 1.
Proof.
  eexists. split; [apply runm_read_ram1|].
  rewrite uint_from_bytes1. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  pose proof (memval_nat_range (snd ms) 1 (bv_unsigned a)) as R.
  change (Z.of_N (8 * Z.to_N 1)) with 8. change (Z.of_nat 1) with 1 in R.
  apply Z.mod_small. lia.
Qed.
