(** * CSR : écriture et lecture de [pmpcfg0] dans le modèle Sail

    [run_pmpWriteCfgReg0] : si les quatre octets de [v] valent moins de 16 et si les entrées 0 à 3 ne sont pas
    verrouillées, [pmpWriteCfgReg 0 v] remplace l'octet [i] de [pmpcfg_n] par [lbyte] de l'octet [i] de [v].
    [run_pmpReadCfgReg0] : [pmpReadCfgReg 0] rend la concaténation des octets 3 à 0.

    Axiomes : aucun (hors ceux des fonctions du modèle que les définitions mentionnent). *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeBridge Aizelin.Sail.SailVecLemmas Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrPmpAddr
  Aizelin.Sail.SailCsrPmpCfg.
Import Defs.
Local Open Scope Z_scope.

Definition vb (v: mword 32) (i: Z) : mword 8 :=
  autocast (T := mword) (subrange_vec_dec v (Z.add (Z.mul 8 i) 7) (Z.mul 8 i)).

Lemma uint_vb (v: mword 32) (i: Z) : 0 <= i < 4 -> uint (vb v i) = (uint v / 2 ^ (8 * i)) mod 256.
Proof.
  intros Hi. unfold vb.
  assert (E: Z.add (Z.mul 8 i) 7 - Z.mul 8 i + 1 = 8) by lia.
  rewrite (autocast_eq _ E). rewrite uint_cast_Z. rewrite uint_subrange by lia.
  rewrite E. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Definition cfg_body (v: mword 32) (i: Z) : monad exception unit :=
  (if Z.ltb (Z.add (Z.mul 0 4) i) sys_pmp_usable_count return M (unit) then
     read_reg pmpcfg_n >>= fun (w__0 : vec (mword 8) 64) =>
     read_reg pmpcfg_n >>= fun (w__1 : vec (mword 8) 64) =>
     (pmpWriteCfg (vec_access_dec w__1 (Z.add (Z.mul 0 4) i)) (vb v i)) >>= fun (w__2 : mword 8) =>
     write_reg pmpcfg_n (vec_update_dec w__0 (Z.add (Z.mul 0 4) i) w__2)
     : M (unit)
   else returnM tt).

Lemma pmpWriteCfgReg0_eq (v: mword 32) : pmpWriteCfgReg 0 v = foreach_ZM_up 0 3 1 tt (fun i (_: unit) => cfg_body v i).
Proof. reflexivity. Qed.

Definition cstep (s: sstate) (i: Z) (b: mword 8) : sstate := supd s pmpcfg_n (vec_update_dec (s pmpcfg_n) i b).

Lemma cstep_acc (s: sstate) (i j: Z) (b: mword 8) : 0 <= i < 64 -> 0 <= j < 64 ->
  vec_access_dec (cstep s i b pmpcfg_n) j = if Z.eqb i j then b else vec_access_dec (s pmpcfg_n) j.
Proof. intros Hi Hj. unfold cstep. rewrite supd_same. apply vec_access_update_dec; assumption. Qed.

Lemma run_cfg_iter (v: mword 32) (i: Z) (s: sstate) : 0 <= i < 4 ->
  pmpLocked (vec_access_dec (s pmpcfg_n) i) = false -> uint (vb v i) < 16 ->
  run (cfg_body v i) s = Some (tt, cstep s i (lbyte (vb v i))).
Proof.
  intros Hi HL Hb. unfold cfg_body. unfold sys_pmp_usable_count.
  replace (Z.add (Z.mul 0 4) i <? 4) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
  rewrite run_read_pmpcfg_bind. cbv beta. rewrite run_read_pmpcfg_bind. cbv beta.
  replace (Z.add (Z.mul 0 4) i) with i by lia.
  rewrite run_bind, run_pmpWriteCfg_ok by assumption. cbv iota beta.
  reflexivity.
Qed.

Definition cfg4 (v: mword 32) (st: sstate) : sstate :=
  cstep (cstep (cstep (cstep st 0 (lbyte (vb v 0))) 1 (lbyte (vb v 1))) 2 (lbyte (vb v 2))) 3 (lbyte (vb v 3)).

Lemma pmpLocked_cstep (s: sstate) (i j: Z) (b: mword 8) : 0 <= i < 64 -> 0 <= j < 64 -> i <> j ->
  vec_access_dec (cstep s i b pmpcfg_n) j = vec_access_dec (s pmpcfg_n) j.
Proof. intros Hi Hj Hne. rewrite cstep_acc by assumption. destruct (Z.eqb_spec i j); [congruence|reflexivity]. Qed.

Lemma run_pmpWriteCfgReg0 (v: mword 32) (st: sstate) :
  uint (vb v 0) < 16 -> uint (vb v 1) < 16 -> uint (vb v 2) < 16 -> uint (vb v 3) < 16 ->
  (forall i, 0 <= i < 4 -> pmpLocked (vec_access_dec (st pmpcfg_n) i) = false) ->
  run (pmpWriteCfgReg 0 v) st = Some (tt, cfg4 v st).
Proof.
  intros B0 B1 B2 B3 HL.
  assert (L0: pmpLocked (vec_access_dec (st pmpcfg_n) 0) = false) by (apply HL; lia).
  assert (L1: pmpLocked (vec_access_dec (st pmpcfg_n) 1) = false) by (apply HL; lia).
  assert (L2: pmpLocked (vec_access_dec (st pmpcfg_n) 2) = false) by (apply HL; lia).
  assert (L3: pmpLocked (vec_access_dec (st pmpcfg_n) 3) = false) by (apply HL; lia).
  rewrite pmpWriteCfgReg0_eq. unfold foreach_ZM_up.
  change (S (Z.abs_nat (0 - 3))) with (S (S (S (S O)))).
  rewrite (unroll_foreach_ZM_up' _ _ 0 3 1 3%nat tt _) by lia.
  rewrite run_bind, (run_cfg_iter v 0 st ltac:(lia) L0 B0). cbv iota beta.
  change (0 + 1) with 1.
  rewrite (unroll_foreach_ZM_up' _ _ 1 3 1 2%nat tt _) by lia.
  rewrite run_bind, (run_cfg_iter v 1 (cstep st 0 (lbyte (vb v 0))) ltac:(lia)
    ltac:(rewrite pmpLocked_cstep by lia; exact L1) B1). cbv iota beta.
  change (1 + 1) with 2.
  rewrite (unroll_foreach_ZM_up' _ _ 2 3 1 1%nat tt _) by lia.
  rewrite run_bind, (run_cfg_iter v 2 (cstep (cstep st 0 (lbyte (vb v 0))) 1 (lbyte (vb v 1))) ltac:(lia)
    ltac:(rewrite pmpLocked_cstep by lia; rewrite pmpLocked_cstep by lia; exact L2) B2). cbv iota beta.
  change (2 + 1) with 3.
  rewrite (unroll_foreach_ZM_up' _ _ 3 3 1 0%nat tt _) by lia.
  rewrite run_bind, (run_cfg_iter v 3 (cstep (cstep (cstep st 0 (lbyte (vb v 0))) 1 (lbyte (vb v 1))) 2 (lbyte (vb v 2))) ltac:(lia)
    ltac:(rewrite pmpLocked_cstep by lia; rewrite pmpLocked_cstep by lia; rewrite pmpLocked_cstep by lia; exact L3) B3). cbv iota beta.
  change (3 + 1) with 4.
  cbn [foreach_ZM_up']. change (4 <=? 3) with false. cbv iota.
  reflexivity.
Qed.

Definition rd_cfg (V: vec (mword 8) 64) : mword 32 :=
  concat_vec (vec_access_dec V (Z.add (Z.mul 0 4) 3))
    (concat_vec (vec_access_dec V (Z.add (Z.mul 0 4) 2))
       (concat_vec (vec_access_dec V (Z.add (Z.mul 0 4) 1)) (vec_access_dec V (Z.add (Z.mul 0 4) 0)))).

Lemma run_pmpReadCfgReg0 (s: sstate) : run (pmpReadCfgReg 0) s = Some (rd_cfg (s pmpcfg_n), s).
Proof.
  unfold pmpReadCfgReg.
  rewrite run_read_pmpcfg_bind. cbv beta. rewrite run_read_pmpcfg_bind. cbv beta.
  rewrite run_read_pmpcfg_bind. cbv beta. rewrite run_read_pmpcfg_bind. cbv beta.
  rewrite run_ret. reflexivity.
Qed.

Lemma lor_shiftl_add (x y b: Z) : 0 <= x -> 0 <= y < 2 ^ b -> 0 <= b -> Z.lor (Z.shiftl x b) y = x * 2 ^ b + y.
Proof.
  intros Hx Hy Hb.
  assert (Hand: Z.land (Z.shiftl x b) y = 0).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_dec n b) as [Hl|Hge].
    - rewrite Z.shiftl_spec_low by lia. reflexivity.
    - assert (Hyn: Z.testbit y n = false).
      { rewrite <- (Z.mod_small y (2 ^ b)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity. }
      rewrite Hyn. apply Bool.andb_false_r. }
  pose proof (Z.add_lor_land (Z.shiftl x b) y) as E. rewrite Hand in E.
  rewrite Z.shiftl_mul_pow2 in * by lia. lia.
Qed.

Lemma uint8_lt (b: mword 8) : 0 <= uint b < 256.
Proof. pose proof (uint_range b) as R. cbn in R. specialize (R ltac:(lia)). cbn in R. lia. Qed.

Lemma uint_rd_cfg (V: vec (mword 8) 64) :
  uint (rd_cfg V) = uint (vec_access_dec V 0) + 256 * uint (vec_access_dec V 1) + 65536 * uint (vec_access_dec V 2)
                    + 16777216 * uint (vec_access_dec V 3).
Proof.
  unfold rd_cfg. cbn [Z.mul Z.add].
  rewrite (uint_concat (a := 8) (b := 24) _ _ ltac:(lia) ltac:(lia)).
  rewrite (uint_concat (a := 8) (b := 16) _ _ ltac:(lia) ltac:(lia)).
  rewrite (uint_concat (a := 8) (b := 8) _ _ ltac:(lia) ltac:(lia)).
  pose proof (uint8_lt (vec_access_dec V (0 * 4 + 0))) as R0. pose proof (uint8_lt (vec_access_dec V (0 * 4 + 1))) as R1.
  pose proof (uint8_lt (vec_access_dec V (0 * 4 + 2))) as R2. pose proof (uint8_lt (vec_access_dec V (0 * 4 + 3))) as R3.
  rewrite (lor_shiftl_add _ _ 8) by (replace (2 ^ 8) with 256 by reflexivity; lia).
  rewrite (lor_shiftl_add _ _ 16) by (replace (2 ^ 16) with 65536 by reflexivity; replace (2 ^ 8) with 256 by reflexivity; lia).
  rewrite (lor_shiftl_add _ _ 24) by (replace (2 ^ 24) with 16777216 by reflexivity; replace (2 ^ 16) with 65536 by reflexivity; replace (2 ^ 8) with 256 by reflexivity; lia).
  cbn [Z.mul Z.add].
  replace (2 ^ 24) with 16777216 by reflexivity. replace (2 ^ 16) with 65536 by reflexivity. replace (2 ^ 8) with 256 by reflexivity.
  change (0 * 4 + 0) with 0 in *. change (0 * 4 + 1) with 1 in *. change (0 * 4 + 2) with 2 in *. change (0 * 4 + 3) with 3 in *.
  lia.
Qed.

