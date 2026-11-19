(** * Rangements : de [vmem_write_addr] à [execute_STORE] pour deux octets (SH)

    Chaîne dans [runm] pour la largeur 2 : [runm_vmem_write_addr2], [runm_vmem_write_explicit2], [runm_vmem_write2] et
    le but [runm_execute_STORE2] : [execute_STORE imm rs2 rs1 2] rend [RETIRE_SUCCESS], laisse les registres inchangés
    et remplace dans la mémoire les octets à l'adresse physique de [rs1 + imm] par les octets de poids faible de [rs2]
    (valeur [uint rs2 mod 2^16]).  Mêmes hypothèses et limites que [SailMemAccessW.runm_execute_SW] (mode M, [MPRV] = 0,
    adresse alignée sur la largeur, seize [pmpcfg] à A = OFF, région PMA inscriptible, [htif_tohost_base = None], sans CLINT ;
    ni mode U, ni PMP active, ni mal aligné, ni faute).  Produit par substitution de la largeur depuis [SailMemAccessW].

    Axiomes : seulement [rv32d.plat_term_write] et [rv32d.match_reservation] (liste [axiomes-modele.txt]). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes
  Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemPmaS
  Aizelin.Sail.SailMemWrite Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW
  Aizelin.Sail.SailMemWrite2 Aizelin.Sail.SailMemCheckedW2 Aizelin.Sail.SailMemAccess2 Aizelin.Sail.SailMemChecked2.
Import Defs.
Local Open Scope Z_scope.


Lemma uint_subbig_2 (x: mword 32) : uint (autocast (subrange_vec_dec x (2 * 8 - 1) 0) : mword (8 * 2)) = uint x mod 2 ^ 16.
Proof.
  rewrite (uint_autocast (subrange_vec_dec x (2 * 8 - 1) 0) (eq_refl : 2 * 8 - 1 - 0 + 1 = 8 * 2)).
  rewrite uint_subrange by lia. rewrite Z.shiftr_0_r. reflexivity.
Qed.

Lemma run_gtda_S_2 (st: sstate) base off :
  run (get_transformed_data_addr base off (Store Data) infoM 2) st =
  Some (Ext_DataAddr_OK (Virtaddr (add_vec (sget st (ridx base)) off)), st).
Proof.
  unfold get_transformed_data_addr. cbn [AccessInfo_eff_privilege infoM].
  rewrite run_bind, run_ext_data_get_addr. cbv beta iota.
  rewrite run_bind, run_transform_M. cbv beta iota. apply run_ret.
Qed.


Lemma runm_vmem_write_addr2 (vaddr: virtaddr) (data: mword (8 * 2)) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  uint (bits_of_virtaddr vaddr) mod 2 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 2 = true -> st htif_tohost_base = None ->
  runm (vmem_write_addr vaddr 2 data (Store Data) infoM false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 (bits_of_virtaddr vaddr))) 2 (uint data))).
Proof.
  intros Hal Hp Hm Hw Hpal Hh. unfold vmem_write_addr, catch_early_return.
  apply runm_try_catch. cbv zeta. unfold bind0. rewrite !runm_bind.
  rewrite (run_to_runm_liftR (mem := mem) (run_assert_gen "sys/vmem_utils.sail:303.44-303.45" (Bool.eqb false (is_store_conditional (Store Data))) st eq_refl)). cbv beta iota.
  rewrite (run_to_runm_liftR (mem := mem) (run_read_cp st)). cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_mmtb st _ _)). cbv beta iota.
  assert (Hav: is_aligned_vaddr vaddr 2 = true).
  { destruct vaddr as [a]. cbn [bits_of_virtaddr] in Hal. unfold is_aligned_vaddr. unfold tmod_int.
    rewrite Z.rem_mod_nonneg by (try lia; pose proof (uint_range32 a); lia). rewrite Hal. reflexivity. }
  rewrite Hav. cbv [negb not]. cbv iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_split_page2 st (bits_of_virtaddr vaddr) Hal)). cbv beta iota.
  unfold and_boolM. rewrite runm_bind. rewrite runm_bind. cbn [AccessInfo_eff_privilege infoM].
  rewrite (run_to_runm_liftR (R := result bool ExecutionResult) (mem := mem) (run_is_vmem_active_M st)). cbv beta iota.
  rewrite runm_ret. cbv beta iota. unfold sys_misaligned_order_decreasing. cbv iota. cbv [andb negb]. cbv iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result bool ExecutionResult) (mem := mem) (run_translateAddr_MS _ st)). cbv beta iota.
  cbv [andb]. cbv iota.
  rewrite runm_bind. rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_mem_write_ea2 _ st mem reg Hp Hm Hw Hpal Hh)). cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_mem_write_value2 _ (autocast (subrange_vec_dec data (8 * 2 - 1) 0)) st mem reg Hp Hm Hw Hpal Hh)). cbv beta iota.
  repeat (first [ rewrite runm_retR | rewrite runm_bind ]; cbv beta iota).
  apply (f_equal (fun x => Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 (bits_of_virtaddr vaddr))) 2 x)))).
  exact (uint_sub32_2 data).
Qed.

Lemma runm_vmem_write_explicit2 (rs: regidx) (off: mword 32) (data: mword (8 * 2)) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let va := add_vec (sget st (ridx rs)) off in
  uint va mod 2 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
  runm (vmem_write_explicit rs off 2 data (Store Data) infoM false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 2 (uint data))).
Proof.
  intros va Hal Hp Hm Hw Hpal Hh. unfold vmem_write_explicit, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result bool ExecutionResult) (mem := mem) (run_gtda_S_2 st rs off)). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_vmem_write_addr2 (Virtaddr va) data st mem reg Hal Hp Hm Hw Hpal Hh)). cbv beta iota.
  rewrite runm_retR. reflexivity.
Qed.

Lemma runm_vmem_write2 (rs: regidx) (off: mword 32) (data: mword (8 * 2)) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let va := add_vec (sget st (ridx rs)) off in
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint va mod 2 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
  runm (vmem_write rs off 2 data (Store Data) false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 2 (uint data))).
Proof.
  intros va Hc Hmp Hal Hp Hm Hw Hpal Hh. unfold vmem_write.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_default_access_info_MS st Hc Hmp)). cbv beta iota.
  exact (runm_vmem_write_explicit2 rs off data st mem reg Hal Hp Hm Hw Hpal Hh).
Qed.

Lemma runm_execute_STORE2 (imm: mword 12) (rs2 rs1: regidx) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let off := sign_extend' 32 imm in
  let va := add_vec (sget st (ridx rs1)) off in
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint va mod 2 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
  runm (execute_STORE imm rs2 rs1 2) (st, mem)
    = Some (RETIRE_SUCCESS, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 2 (uint (sget st (ridx rs2)) mod 2 ^ 16))).
Proof.
  intros off va Hc Hmp Hal Hp Hm Hw Hpal Hh.
  assert (Hv: runm (vmem_write rs1 off 2 (autocast (subrange_vec_dec (sget st (ridx rs2)) (2 * 8 - 1) 0)) (Store Data) false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 2 (uint (sget st (ridx rs2)) mod 2 ^ 16)))).
  { pose proof (runm_vmem_write2 rs1 off (autocast (subrange_vec_dec (sget st (ridx rs2)) (2 * 8 - 1) 0)) st mem reg Hc Hmp Hal Hp Hm Hw Hpal Hh) as H.
    cbv zeta in H. rewrite H. apply (f_equal (fun x => Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 2 x)))).
    exact (uint_subbig_2 (sget st (ridx rs2))). }
  subst off va. unfold execute_STORE. cbv zeta.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_assert_prime (Z.leb 2 xlen_bytes) _ st eq_refl)). cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (rX_bits_run rs2 st)). cbv beta iota.
  rewrite runm_bind. rewrite Hv. cbv beta iota. reflexivity.
Qed.
