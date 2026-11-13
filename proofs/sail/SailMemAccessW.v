(** * Rangements : de [vmem_write_addr] à [execute_STORE] pour SW

    Chaîne dans [runm] : [run_default_access_info_MS], [run_gtda_S], [runm_vmem_write_addr4], [runm_vmem_write_explicit4],
    [runm_vmem_write4] et le but [runm_execute_SW] : [execute_STORE imm rs2 rs1 4] (SW) rend [RETIRE_SUCCESS], laisse
    les registres inchangés et remplace dans la mémoire les quatre octets à l'adresse physique de [rs1 + imm] par ceux
    de [rs2] en little-endian.

    Hypothèses exactes : privilège courant Machine, [mstatus.MPRV] = 0 ; adresse alignée sur quatre octets ; seize
    [pmpcfg] à A = OFF ; région PMA inscriptible couvrant l'adresse physique sur quatre octets ; [htif_tohost_base = None] ;
    sans CLINT.  Limites : ni mode U, ni PMP active, ni rangement mal aligné, ni faute ; [MemWrite] réussit toujours
    ([runm] est un choix d'interprétation) ; ce n'est pas encore le cas réel du système.

    Axiomes : seulement [rv32d.plat_term_write] et [rv32d.match_reservation] (liste [axiomes-modele.txt]) ; aucun axiome logique. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes
  Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemPmaS
  Aizelin.Sail.SailMemWrite Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemAccess.
Import Defs.
Local Open Scope Z_scope.

Lemma run_default_access_info_MS (st: sstate) :
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  run (default_access_info (Store Data)) st =
  Some ({| AccessInfo_eff_privilege := Machine; AccessInfo_pmlen := 0; AccessInfo_as_guest := false |}, st).
Proof.
  intros Hc Hp. unfold default_access_info.
  rsteps. unfold effectivePrivilege. cbv [is_implicit_access]. cbv iota.
  cbv [negb not andb]. cbv iota. rewrite Hp. cbv iota.
  rewrite Hc. rsteps. unfold get_pmlen, is_pmm_applicable. cbv iota. rsteps. reflexivity.
Qed.

Lemma run_gtda_S (st: sstate) base off :
  run (get_transformed_data_addr base off (Store Data) infoM 4) st =
  Some (Ext_DataAddr_OK (Virtaddr (add_vec (sget st (ridx base)) off)), st).
Proof.
  unfold get_transformed_data_addr. cbn [AccessInfo_eff_privilege infoM].
  rewrite run_bind, run_ext_data_get_addr. cbv beta iota.
  rewrite run_bind, run_transform_M. cbv beta iota. apply run_ret.
Qed.


Lemma runm_vmem_write_addr4 (vaddr: virtaddr) (data: mword (8 * 4)) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  uint (bits_of_virtaddr vaddr) mod 4 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 = true -> st htif_tohost_base = None ->
  runm (vmem_write_addr vaddr 4 data (Store Data) infoM false false false) (st, mem)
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
  unfold and_boolM. rewrite runm_bind. rewrite runm_bind. cbn [AccessInfo_eff_privilege infoM].
  rewrite (run_to_runm_liftR (R := result bool ExecutionResult) (mem := mem) (run_is_vmem_active_M st)). cbv beta iota.
  rewrite runm_ret. cbv beta iota. unfold sys_misaligned_order_decreasing. cbv iota. cbv [andb negb]. cbv iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result bool ExecutionResult) (mem := mem) (run_translateAddr_MS _ st)). cbv beta iota.
  cbv [andb]. cbv iota.
  rewrite runm_bind. rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_mem_write_ea4 _ st mem reg Hp Hm Hw Hpal Hh)). cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_mem_write_value4 _ (autocast (subrange_vec_dec data (8 * 4 - 1) 0)) st mem reg Hp Hm Hw Hpal Hh)). cbv beta iota.
  repeat (first [ rewrite runm_retR | rewrite runm_bind ]; cbv beta iota).
  apply (f_equal (fun x => Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 x)))).
  exact (uint_sub32 data).
Qed.

Lemma runm_vmem_write_explicit4 (rs: regidx) (off: mword 32) (data: mword (8 * 4)) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let va := add_vec (sget st (ridx rs)) off in
  uint va mod 4 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
  runm (vmem_write_explicit rs off 4 data (Store Data) infoM false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 4 (uint data))).
Proof.
  intros va Hal Hp Hm Hw Hpal Hh. unfold vmem_write_explicit, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result bool ExecutionResult) (mem := mem) (run_gtda_S st rs off)). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_vmem_write_addr4 (Virtaddr va) data st mem reg Hal Hp Hm Hw Hpal Hh)). cbv beta iota.
  rewrite runm_retR. reflexivity.
Qed.

Lemma runm_vmem_write4 (rs: regidx) (off: mword 32) (data: mword (8 * 4)) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let va := add_vec (sget st (ridx rs)) off in
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint va mod 4 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
  runm (vmem_write rs off 4 data (Store Data) false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 4 (uint data))).
Proof.
  intros va Hc Hmp Hal Hp Hm Hw Hpal Hh. unfold vmem_write.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_default_access_info_MS st Hc Hmp)). cbv beta iota.
  exact (runm_vmem_write_explicit4 rs off data st mem reg Hal Hp Hm Hw Hpal Hh).
Qed.

Lemma runm_execute_SW (imm: mword 12) (rs2 rs1: regidx) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let off := sign_extend' 32 imm in
  let va := add_vec (sget st (ridx rs1)) off in
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint va mod 4 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
  runm (execute_STORE imm rs2 rs1 4) (st, mem)
    = Some (RETIRE_SUCCESS, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 4 (uint (sget st (ridx rs2))))).
Proof.
  intros off va Hc Hmp Hal Hp Hm Hw Hpal Hh.
  assert (Hv: runm (vmem_write rs1 off 4 (autocast (subrange_vec_dec (sget st (ridx rs2)) (4 * 8 - 1) 0)) (Store Data) false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 4 (uint (sget st (ridx rs2)))))).
  { pose proof (runm_vmem_write4 rs1 off (autocast (subrange_vec_dec (sget st (ridx rs2)) (4 * 8 - 1) 0)) st mem reg Hc Hmp Hal Hp Hm Hw Hpal Hh) as H.
    cbv zeta in H. rewrite H. apply (f_equal (fun x => Some (Ok true, (st, memwrite mem (bv_unsigned (zero_extend' 34 va)) 4 x)))).
    exact (uint_sub32 (sget st (ridx rs2))). }
  subst off va. unfold execute_STORE. cbv zeta.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_assert_prime (Z.leb 4 xlen_bytes) _ st eq_refl)). cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (rX_bits_run rs2 st)). cbv beta iota.
  rewrite runm_bind. rewrite Hv. cbv beta iota. reflexivity.
Qed.
