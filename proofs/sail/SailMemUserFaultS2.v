(** * Mode U : rangement de 2 octet(s) refusé par la PMP, côté Sail

    Comme [SailMemUserFaultS] (rangement de quatre octets), pour la largeur 2 : [runm_execute_STORE2_U_deny] rend le [Trap] de la faute
    d'accès de rangement.  Fichier engendré par [scripts/sail-gen-store-fault.py 2].

    Axiomes : ceux de [SailMemAccessW2] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes
  Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemPmaS
  Aizelin.Sail.SailMemWrite Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemAccess
  Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL Aizelin.Sail.SailMemUserL2
  Aizelin.Sail.SailMemUserW Aizelin.Sail.SailRunMemX Aizelin.Sail.SailMemUserFault Aizelin.Sail.SailMret
  Aizelin.Sail.SailMemChecked2 Aizelin.Sail.SailMemCheckedW2 Aizelin.Sail.SailMemAccess2 Aizelin.Sail.SailMemAccessW2
  Aizelin.Sail.SailMemUserSt2 Aizelin.Sail.SailMemUserFaultS.
Import Defs.
Local Open Scope Z_scope.

Lemma runm_mem_write_ea2_deny (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 2 (Store Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 2 = true ->
  runm (mem_write_ea paddr 2 User (Store Data) PBMT_PMA false false false) (st, mem)
    = Some (Err (Physaddr (bits_of_physaddr paddr), f), (st, mem)).
Proof.
  intros Hp Hm Hr Hal. unfold mem_write_ea, catch_early_return.
  rewrite (runm_try_catch_throw _ _ (st, mem) (inl (Err (Physaddr (bits_of_physaddr paddr), f))) (st, mem)).
  - reflexivity.
  - rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_store_2_U paddr st reg Hm Hr Hal))). cbv beta iota.
    rewrite runmX_bind. rewrite runmX_retR. cbv beta iota. cbn [Phys_Mem_Access_Info_granule_size_exp Phys_Mem_Access_Info_splittable].
    rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_split_cannot_2 paddr st 0))). cbv beta iota.
    unfold misaligned_order, sys_misaligned_order_decreasing. cbv iota.
    rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_wk_plain_2 st))). cbv beta iota.
    rewrite runmX_bind.
    rewrite (runmX_untilMT_throw _ _ _ _ (st, mem) (st, mem) (inl (Err (Physaddr (bits_of_physaddr paddr), f)))).
    + reflexivity.
    + apply Z.le_ge, Z.le_0_1.
    + cbv beta iota. cbv zeta.
      rewrite runmX_bind.
      rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_assert_t "loop dummy assert" st))). cbv beta iota.
      rewrite !av0.
      rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem Hp)). cbv beta iota.
      unfold bind0. rewrite runmX_bind. cbv beta iota. rewrite ?runmX_bind. rewrite runmX_early. cbv iota. reflexivity.
Qed.

Lemma runm_vmem_write_addr2_deny (vaddr: virtaddr) (data: mword (8 * 2)) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  uint (bits_of_virtaddr vaddr) mod 2 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 2 (Store Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 2 = true ->
  runm (vmem_write_addr vaddr 2 data (Store Data) infoU false false false) (st, mem)
    = Some (Err (trapU st f (zero_extend' 34 (bits_of_virtaddr vaddr)) infoU), (st, mem)).
Proof.
  intros Hal Hp Hm Hw Hpal. unfold vmem_write_addr, catch_early_return.
  rewrite (runm_try_catch_throw _ _ (st, mem) (inl (Err (trapU st f (zero_extend' 34 (bits_of_virtaddr vaddr)) infoU))) (st, mem)).
  - reflexivity.
  - cbv zeta. unfold bind0. rewrite !runmX_bind.
    rewrite (run_to_runmX_liftR (mem := mem) (run_assert_gen "sys/vmem_utils.sail:303.44-303.45" (Bool.eqb false (is_store_conditional (Store Data))) st eq_refl)). cbv beta iota.
    rewrite (run_to_runmX_liftR (mem := mem) (run_read_cp st)). cbv beta iota.
    rewrite runmX_bind. rewrite (run_to_runmX_liftR (mem := mem) (run_mmtb st _ _)). cbv beta iota.
    assert (Hav: is_aligned_vaddr vaddr 2 = true).
    { destruct vaddr as [a]. cbn [bits_of_virtaddr] in Hal. unfold is_aligned_vaddr. unfold tmod_int.
      rewrite Z.rem_mod_nonneg by (try lia; pose proof (uint_range32 a); lia). rewrite Hal. reflexivity. }
    rewrite Hav. cbv [negb not]. cbv iota.
    rewrite runmX_bind. rewrite runmX_retR. cbv beta iota.
    rewrite runmX_bind. rewrite runmX_retR. cbv beta iota.
    rewrite runmX_bind. rewrite (run_to_runmX_liftR (mem := mem) (run_split_page2 st (bits_of_virtaddr vaddr) Hal)). cbv beta iota.
    unfold and_boolM. rewrite runmX_bind. rewrite runmX_bind. cbn [AccessInfo_eff_privilege infoU].
    rewrite (run_to_runmX_liftR (R := result bool ExecutionResult) (mem := mem) (run_is_vmem_active_U st)). cbv beta iota.
    rewrite runmX_ret. cbv beta iota. unfold sys_misaligned_order_decreasing. cbv iota. cbv [andb negb]. cbv iota.
    rewrite runmX_bind. rewrite runmX_retR. cbv beta iota.
    rewrite runmX_bind. rewrite (run_to_runmX_liftR (R := result bool ExecutionResult) (mem := mem) (run_translateAddr_US _ st)). cbv beta iota.
    cbv [andb]. cbv iota.
    rewrite runmX_bind. rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (runm_mem_write_ea2_deny (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) st mem reg f Hp Hm Hw Hpal)). cbv beta iota.
    destruct vaddr as [vb]. cbn [bits_of_virtaddr]. rewrite runmX_bind.
    rewrite (run_to_runmX_liftR (mem := mem) (run_exception_vaddr_U infoU vb _ _ st eq_refl)). cbv beta iota.
    unfold memory_exception. rewrite runmX_bind. rewrite (run_to_runmX_liftR (mem := mem) (run_trap_ctx _ st)). cbv beta iota.
    rewrite ?runmX_bind. rewrite runmX_early. cbv iota. reflexivity.
Qed.

Lemma runm_vmem_write_explicit2_deny (rs: regidx) (off: mword 32) (data: mword (8 * 2)) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  let va := add_vec (sget st (ridx rs)) off in
  uint va mod 2 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 2 (Store Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true ->
  runm (vmem_write_explicit rs off 2 data (Store Data) infoU false false false) (st, mem)
    = Some (Err (with_excinst_offset (trapU st f (zero_extend' 34 va) infoU) (Virtaddr va)), (st, mem)).
Proof.
  intros va Hal Hp Hm Hw Hpal. unfold vmem_write_explicit, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result bool ExecutionResult) (mem := mem) (run_gtda_S_2_U st rs off)). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_vmem_write_addr2_deny (Virtaddr va) data st mem reg f Hal Hp Hm Hw Hpal)). cbv beta iota.
  rewrite runm_retR. reflexivity.
Qed.

Lemma runm_vmem_write2_deny (rs: regidx) (off: mword 32) (data: mword (8 * 2)) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  let va := add_vec (sget st (ridx rs)) off in
  st cur_privilege = User ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint va mod 2 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 2 (Store Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true ->
  runm (vmem_write rs off 2 data (Store Data) false false false) (st, mem)
    = Some (Err (with_excinst_offset (trapU st f (zero_extend' 34 va) infoU) (Virtaddr va)), (st, mem)).
Proof.
  intros va Hc Hmp Hal Hp Hm Hw Hpal. unfold vmem_write.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_default_access_info_US st Hc Hmp)). cbv beta iota.
  exact (runm_vmem_write_explicit2_deny rs off data st mem reg f Hal Hp Hm Hw Hpal).
Qed.

Lemma runm_execute_STORE2_U_deny (imm: mword 12) (rs2 rs1: regidx) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  let off := sign_extend' 32 imm in
  let va := add_vec (sget st (ridx rs1)) off in
  st cur_privilege = User ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint va mod 2 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 2 (Store Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true ->
  runm (execute_STORE imm rs2 rs1 2) (st, mem)
    = Some (with_excinst_offset (trapU st f (zero_extend' 34 va) infoU) (Virtaddr va), (st, mem)).
Proof.
  intros off va Hc Hmp Hal Hp Hm Hw Hpal.
  pose proof (runm_vmem_write2_deny rs1 off (autocast (subrange_vec_dec (sget st (ridx rs2)) (2 * 8 - 1) 0)) st mem reg f Hc Hmp Hal Hp Hm Hw Hpal) as Hv.
  subst off va. unfold execute_STORE. cbv zeta.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_assert_prime (Z.leb 2 xlen_bytes) _ st eq_refl)). cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (rX_bits_run rs2 st)). cbv beta iota.
  rewrite runm_bind. cbv zeta in Hv. rewrite Hv. cbv beta iota. reflexivity.
Qed.
