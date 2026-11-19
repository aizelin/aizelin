(** * Mode U : rangement SW sous une PMP qui accepte l'accès

    Comme [SailMemAccessW.runm_execute_SW] en privilège User : [checked_mem_write], [mem_write_ea], [mem_write_value],
    [vmem_write_addr], [vmem_write_explicit], [vmem_write] puis [execute_STORE] pour un mot aligné, privilège courant User,
    [mstatus.MPRV] = 0, pas de MMU.  À la place des seize [pmpcfg] à A = OFF, l'hypothèse
    [run (pmpCheck (Physaddr a) 4 (Store Data) User) st = Some (None, st)] (accès permis par la PMP), que
    [SailPmpRel2.pmpCheck_user_of_pmp_ok] établit sous [pmp_csr_rel] (réglages des deux processus : [SailPmpSys2.sail_p0_data], [sail_p1_data]).  Hypothèses inchangées : adresse alignée sur
    quatre octets, région PMA inscriptible, [htif_tohost_base = None].

    Axiomes : ceux de [SailMemAccessW] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes
  Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemPmaS
  Aizelin.Sail.SailMemWrite Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemAccess
  Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL Aizelin.Sail.SailMemUserL2.
Import Defs.
Local Open Scope Z_scope.

Lemma run_cpwpp_store_U (paddr: physaddr) (st: sstate) (reg: PMA_Region) :
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 4 = true ->
  run (check_pma_with_pmp_priority (Store Data) PBMT_PMA User paddr 4 false) st =
  Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit; Phys_Mem_Access_Info_granule_size_exp := 0 |}, st).
Proof.
  intros Hm Hr Hal. unfold check_pma_with_pmp_priority. rewrite run_bind.
  rewrite (run_pmaCheck_store paddr 4 st reg Hm Hr Hal). cbv beta iota. apply run_ret.
Qed.

Lemma runm_checked_mem_write4_U (paddr: physaddr) (data: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 4 (Store Data) User) st = Some (None, st) ->
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 4 = true ->
  st htif_tohost_base = None ->
  runm (checked_mem_write paddr 4 data (Store Data) PBMT_PMA User tt false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 4 (uint data))).
Proof.
  intros Hp Hm Hr Hal Hh. unfold checked_mem_write, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_store_U paddr st reg Hm Hr Hal))). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota. cbn [Phys_Mem_Access_Info_granule_size_exp Phys_Mem_Access_Info_splittable].
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_split_cannot paddr st 0))). cbv beta iota.
  unfold misaligned_order, sys_misaligned_order_decreasing. cbv iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_wk_plain st))). cbv beta iota.
  match goal with |- context [@untilMT ?E ?V ?v0 ?m ?c ?b] =>
    assert (Hb: runm (b v0) (st, mem) = Some ((true, 0, true), (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 4 (uint data)))) end.
  { cbv beta iota. cbv zeta.
    rewrite runm_bind.
    rewrite (run_to_runm_liftR (mem := mem) (run_assert_t "loop dummy assert" st)). cbv beta iota.
    rewrite !av0.
    rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) Hp). cbv beta iota.
    unfold bind0. rewrite !runm_bind. rewrite runm_retR. cbv beta iota.
    rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_within_mmio_writable_none _ 4 st Hh)). cbv beta iota.
    destruct paddr as [a]. cbn [bits_of_physaddr].
    rewrite !runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_write_ram4 a _ st mem)). cbv beta iota.
    rewrite !runm_retR. cbv beta iota.
    change (8 * (0 + 1) * 4 - 1) with 31. change (8 * 0 * 4) with 0.
    change (0 =? 1 - 1) with true. cbv iota. rewrite runm_retR. apply (f_equal (fun x => Some (true, 0, true, (st, memwrite mem (bv_unsigned a) 4 x)))). exact (uint_sub32 data). }
  rewrite runm_bind.
  rewrite (runm_untilMT_once _ _ _ _ _ (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 4 (uint data)) (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 4 (uint data)) _ (Z.le_ge _ _ Z.le_0_1) Hb (runm_retR _ _)).
  cbv beta iota. rewrite runm_retR. reflexivity.
Qed.

Lemma runm_mem_write_ea4_U (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 4 (Store Data) User) st = Some (None, st) ->
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 4 = true ->
  st htif_tohost_base = None ->
  runm (mem_write_ea paddr 4 User (Store Data) PBMT_PMA false false false) (st, mem) = Some (Ok tt, (st, mem)).
Proof.
  intros Hp Hm Hr Hal Hh. unfold mem_write_ea, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_store_U paddr st reg Hm Hr Hal))). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota. cbn [Phys_Mem_Access_Info_granule_size_exp Phys_Mem_Access_Info_splittable].
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_split_cannot paddr st 0))). cbv beta iota.
  unfold misaligned_order, sys_misaligned_order_decreasing. cbv iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_wk_plain st))). cbv beta iota.
  match goal with |- context [@untilMT ?E ?V ?v0 ?m ?c ?b] =>
    assert (Hb: runm (b v0) (st, mem) = Some ((true, 0), (st, mem))) end.
  { cbv beta iota. cbv zeta.
    rewrite runm_bind.
    rewrite (run_to_runm_liftR (mem := mem) (run_assert_t "loop dummy assert" st)). cbv beta iota.
    rewrite !av0.
    rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) Hp). cbv beta iota.
    unfold bind0. rewrite !runm_bind.
    rewrite (run_to_runm_liftR (mem := mem) (run_within_mmio_writable_none _ 4 st Hh)). cbv beta iota.
    destruct paddr as [a]. cbn [bits_of_physaddr]. cbv [negb not]. cbv iota.
    rewrite (runm_liftR (R := _) _ _ _ _ (runm_write_ram_ea4 a (st, mem))). cbv beta iota.
    change (0 =? 1 - 1) with true. cbv iota. rewrite runm_retR. reflexivity. }
  rewrite runm_bind.
  rewrite (runm_untilMT_once _ _ _ _ _ (st, mem) (st, mem) _ (Z.le_ge _ _ Z.le_0_1) Hb (runm_retR _ _)).
  cbv beta iota. rewrite runm_retR. reflexivity.
Qed.

Lemma runm_mem_write_value4_U (paddr: physaddr) (data: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 4 (Store Data) User) st = Some (None, st) ->
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 4 = true ->
  st htif_tohost_base = None ->
  runm (mem_write_value paddr 4 data User (Store Data) PBMT_PMA false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 4 (uint data))).
Proof.
  intros Hp Hm Hr Hal Hh. unfold mem_write_value, mem_write_value_priv_meta.
  assert (Hc: runm (checked_mem_write paddr 4 data (Store Data) PBMT_PMA User default_meta false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 4 (uint data)))) by exact (runm_checked_mem_write4_U paddr data st mem reg Hp Hm Hr Hal Hh).
  rewrite runm_bind. rewrite Hc. cbv beta iota. reflexivity.
Qed.

Lemma run_default_access_info_US (st: sstate) :
  st cur_privilege = User ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  run (default_access_info (Store Data)) st =
  Some ({| AccessInfo_eff_privilege := User; AccessInfo_pmlen := 0; AccessInfo_as_guest := false |}, st).
Proof.
  intros Hc Hp. unfold default_access_info.
  rsteps. unfold effectivePrivilege. cbv [is_implicit_access]. cbv iota.
  cbv [negb not andb]. cbv iota. rewrite Hp. cbv iota.
  rewrite Hc. rsteps. unfold get_pmlen, is_pmm_applicable. cbv iota. rsteps. change (xlen =? 64) with false. repeat rewrite Bool.andb_false_r. cbv iota. reflexivity.
Qed.

Lemma run_gtda_SU (st: sstate) base off :
  run (get_transformed_data_addr base off (Store Data) infoU 4) st =
  Some (Ext_DataAddr_OK (Virtaddr (add_vec (sget st (ridx base)) off)), st).
Proof.
  unfold get_transformed_data_addr. cbn [AccessInfo_eff_privilege infoU].
  rewrite run_bind, run_ext_data_get_addr. cbv beta iota.
  rewrite run_bind, run_transform_U. cbv beta iota. apply run_ret.
Qed.

Lemma runm_vmem_write_addr4_U (vaddr: virtaddr) (data: mword (8 * 4)) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  uint (bits_of_virtaddr vaddr) mod 4 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 (Store Data) User) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 = true -> st htif_tohost_base = None ->
  runm (vmem_write_addr vaddr 4 data (Store Data) infoU false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 (uint data))).
Proof.
  intros Hal Hp Hm Hw Hpal Hh. unfold vmem_write_addr, catch_early_return.
  apply runm_try_catch. cbv zeta. unfold bind0. rewrite !runm_bind.
  rewrite (run_to_runm_liftR (mem := mem) (run_assert_gen "sys/vmem_utils.sail:303.44-303.45" (Bool.eqb false (is_store_conditional (Store Data))) st eq_refl)). cbv beta iota.
  rewrite (run_to_runm_liftR (mem := mem) (run_read_cp st)). cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_mmtb st _ _)). cbv beta iota.
  assert (Hav: is_aligned_vaddr vaddr 4 = true).
  { destruct vaddr as [a]. cbn [bits_of_virtaddr] in Hal. unfold is_aligned_vaddr. unfold tmod_int.
    rewrite Z.rem_mod_nonneg by (try lia; pose proof (uint_range32 a); lia). rewrite Hal. reflexivity. }
  rewrite Hav. cbv [negb not]. cbv iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_split_page4 st (bits_of_virtaddr vaddr) Hal)). cbv beta iota.
  unfold and_boolM. rewrite runm_bind. rewrite runm_bind. cbn [AccessInfo_eff_privilege infoU].
  rewrite (run_to_runm_liftR (R := result bool ExecutionResult) (mem := mem) (run_is_vmem_active_U st)). cbv beta iota.
  rewrite runm_ret. cbv beta iota. unfold sys_misaligned_order_decreasing. cbv iota. cbv [andb negb]. cbv iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result bool ExecutionResult) (mem := mem) (run_translateAddr_US _ st)). cbv beta iota.
  cbv [andb]. cbv iota.
  rewrite runm_bind. rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_mem_write_ea4_U (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) st mem reg Hp Hm Hw Hpal Hh)). cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_mem_write_value4_U (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) (autocast (subrange_vec_dec data (8 * 4 - 1) 0)) st mem reg Hp Hm Hw Hpal Hh)). cbv beta iota.
  repeat (first [ rewrite runm_retR | rewrite runm_bind ]; cbv beta iota).
  apply (f_equal (fun x => Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 x)))).
  exact (uint_sub32 data).
Qed.

Lemma runm_vmem_write_explicit4_U (rs: regidx) (off: mword 32) (data: mword (8 * 4)) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let va := add_vec (sget st (ridx rs)) off in
  uint va mod 4 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 (Store Data) User) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
  runm (vmem_write_explicit rs off 4 data (Store Data) infoU false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 4 (uint data))).
Proof.
  intros va Hal Hp Hm Hw Hpal Hh. unfold vmem_write_explicit, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result bool ExecutionResult) (mem := mem) (run_gtda_SU st rs off)). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_vmem_write_addr4_U (Virtaddr va) data st mem reg Hal Hp Hm Hw Hpal Hh)). cbv beta iota.
  rewrite runm_retR. reflexivity.
Qed.

Lemma runm_vmem_write4_U (rs: regidx) (off: mword 32) (data: mword (8 * 4)) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let va := add_vec (sget st (ridx rs)) off in
  st cur_privilege = User ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint va mod 4 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 (Store Data) User) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
  runm (vmem_write rs off 4 data (Store Data) false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 4 (uint data))).
Proof.
  intros va Hc Hmp Hal Hp Hm Hw Hpal Hh. unfold vmem_write.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_default_access_info_US st Hc Hmp)). cbv beta iota.
  exact (runm_vmem_write_explicit4_U rs off data st mem reg Hal Hp Hm Hw Hpal Hh).
Qed.

Lemma runm_execute_SW_U (imm: mword 12) (rs2 rs1: regidx) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let off := sign_extend' 32 imm in
  let va := add_vec (sget st (ridx rs1)) off in
  st cur_privilege = User ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint va mod 4 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 4 (Store Data) User) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
  runm (execute_STORE imm rs2 rs1 4) (st, mem)
    = Some (RETIRE_SUCCESS, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 4 (uint (sget st (ridx rs2))))).
Proof.
  intros off va Hc Hmp Hal Hp Hm Hw Hpal Hh.
  assert (Hv: runm (vmem_write rs1 off 4 (autocast (subrange_vec_dec (sget st (ridx rs2)) (4 * 8 - 1) 0)) (Store Data) false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 4 (uint (sget st (ridx rs2)))))).
  { pose proof (runm_vmem_write4_U rs1 off (autocast (subrange_vec_dec (sget st (ridx rs2)) (4 * 8 - 1) 0)) st mem reg Hc Hmp Hal Hp Hm Hw Hpal Hh) as H.
    cbv zeta in H. rewrite H. apply (f_equal (fun x => Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 4 x)))).
    exact (uint_sub32 (sget st (ridx rs2))). }
  subst off va. unfold execute_STORE. cbv zeta.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_assert_prime (Z.leb 4 xlen_bytes) _ st eq_refl)). cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (rX_bits_run rs2 st)). cbv beta iota.
  rewrite runm_bind. rewrite Hv. cbv beta iota. reflexivity.
Qed.
