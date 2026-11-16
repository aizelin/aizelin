(** * MRET : bits de [mstatus] avant et après

    [mret_ms_U] et [mret_ms_M] (SailMret.v) : bits 3, 7, 11, 12, 17 et 39 du résultat, autres bits inchangés. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
From Stdlib Require Import btauto.Btauto.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailDecode Aizelin.Sail.SailMret.
Import Defs.
Local Open Scope Z_scope.

Definition tb (w: mword 64) (j: Z) : bool := Z.testbit (uint w) j.

Lemma tb_sub1 (w: mword 64) (k: Z) : 0 <= k -> k < 64 -> Z.testbit (uint (subrange_vec_dec w k k)) 0 = tb w k.
Proof.
  intros Hk Hk64. rewrite uint_subrange by lia. rewrite tb_wrap by lia. rewrite tb_shr_t by lia.
  simp_cmp. try (cbn; unfold tb; f_equal; lia).
Qed.

Lemma u1 : uint (('b"1") : mword 1) = 1. Proof. vm_compute. reflexivity. Qed.
Lemma u0 : uint (('b"0") : mword 1) = 0. Proof. vm_compute. reflexivity. Qed.
Lemma uUser : uint (privLevel_to_bits User) = 0. Proof. vm_compute. reflexivity. Qed.

Lemma tb_ms_aux (w: mword 64) (m o j: Z) (b: mword (m - (o - 1))) : 0 <= o -> o <= m -> m < 64 -> 0 <= j ->
  (j < o \/ m < j) -> Z.testbit (uint (update_subrange_vec_dec w m o b)) j = Z.testbit (uint w) j.
Proof.
  intros Ho Hm Hn Hj Hout. rewrite tb_upd by lia.
  destruct (Z.leb o j && Z.leb j m)%bool eqn:E; [|reflexivity].
  apply andb_prop in E as [E1 E2]. rewrite Z.leb_le in E1, E2. lia.
Qed.

Lemma ms_U_bits (w: mword 64) :
  tb (mret_ms_U w) 3 = tb w 7 /\ tb (mret_ms_U w) 7 = true /\ tb (mret_ms_U w) 11 = false /\ tb (mret_ms_U w) 12 = false
  /\ tb (mret_ms_U w) 17 = false /\ tb (mret_ms_U w) 39 = false
  /\ forall j, 0 <= j -> j <> 3 -> j <> 7 -> j <> 11 -> j <> 12 -> j <> 17 -> j <> 39 -> tb (mret_ms_U w) j = tb w j.
Proof.
  unfold mret_ms_U, tb. repeat split.
  - rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia.
    cbn. unfold _get_Mstatus_MPIE. exact (tb_sub1 w 7 ltac:(lia) ltac:(lia)).
  - rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia.
    vm_compute. reflexivity.
  - rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia.
    vm_compute. reflexivity.
  - rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia.
    vm_compute. reflexivity.
  - rewrite tb_upd by lia. vm_compute. reflexivity.
  - rewrite tb_upd by lia. rewrite tb_upd by lia. vm_compute. reflexivity.
  - intros j Hj H3 H7 H11 H12 H17 H39.
    repeat (rewrite tb_ms_aux by lia). reflexivity.
Qed.

Lemma ms_M_bits (w: mword 64) :
  tb (mret_ms_M w) 3 = tb w 7 /\ tb (mret_ms_M w) 7 = true /\ tb (mret_ms_M w) 11 = false /\ tb (mret_ms_M w) 12 = false
  /\ tb (mret_ms_M w) 17 = tb w 17 /\ tb (mret_ms_M w) 39 = false
  /\ forall j, 0 <= j -> j <> 3 -> j <> 7 -> j <> 11 -> j <> 12 -> j <> 39 -> tb (mret_ms_M w) j = tb w j.
Proof.
  unfold mret_ms_M, tb. repeat split.
  - rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia.
    cbn. unfold _get_Mstatus_MPIE. exact (tb_sub1 w 7 ltac:(lia) ltac:(lia)).
  - rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia.
    vm_compute. reflexivity.
  - rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia.
    vm_compute. reflexivity.
  - rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia. rewrite tb_upd by lia.
    vm_compute. reflexivity.
  - repeat (rewrite tb_ms_aux by lia). reflexivity.
  - rewrite tb_upd by lia. vm_compute. reflexivity.
  - intros j Hj H3 H7 H11 H12 H39.
    repeat (rewrite tb_ms_aux by lia). reflexivity.
Qed.
