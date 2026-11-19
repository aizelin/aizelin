(** * Mode M : chargement LW sous une PMP qui accepte l'accès (engendré par scripts/sail-gen-mach-4.py)

    Comme [SailMemAccess.runm_execute_LW] (privilège courant Machine, [mstatus.MPRV] = 0, pas de MMU), avec, à la place des seize [pmpcfg] à A = OFF, l'hypothèse
    [run (pmpCheck (Physaddr a) 4 (Load Data) Machine) st = Some (None, st)] (accès permis par la PMP), que [SailPmpAllowM.pmpCheck_machine_aligned]
    établit pour un accès aligné.  Hypothèses inchangées : adresse alignée sur quatre octets, région PMA lisible, [htif_tohost_base = None].

    Axiomes : ceux de [SailMemAccess] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec Aizelin.Sail.SailArith
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam
  Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA.
Import Defs.
Local Open Scope Z_scope.

Lemma run_cpwpp_load_P (paddr: physaddr) (st: sstate) (reg: PMA_Region) :
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr paddr 4 = true ->
  run (check_pma_with_pmp_priority (Load Data) PBMT_PMA Machine paddr 4 false) st =
  Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit; Phys_Mem_Access_Info_granule_size_exp := 0 |}, st).
Proof.
  intros Hm Hr Hal. unfold check_pma_with_pmp_priority. rewrite run_bind.
  rewrite (run_pmaCheck_load paddr 4 st reg Hm Hr Hal). cbv beta iota. apply run_ret.
Qed.

Lemma runm_checked_mem_read4_P (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 4 (Load Data) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr paddr 4 = true ->
  st htif_tohost_base = None ->
  exists data: mword (8 * 1 * 4), uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 4 /\ runm (checked_mem_read (Load Data) PBMT_PMA Machine paddr 4 false false false false) (st, mem)
      = Some (Ok (autocast data, default_meta), (st, mem)).
Proof.
  intros Hp Hm Hr Hal Hh. unfold checked_mem_read, catch_early_return.
  lazymatch goal with |- exists _, _ /\ runm (try_catch ?m _) ?ms = _ =>
    assert (HH: exists data: mword (8 * 1 * 4), uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 4 /\ runm m ms = Some (Ok (autocast data, default_meta), ms)) end.
  2: { destruct HH as [data [Hd HH]]. exists data. split; [exact Hd|]. apply runm_try_catch. exact HH. }
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_load_P paddr st reg Hm Hr Hal))). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota. cbn [Phys_Mem_Access_Info_granule_size_exp Phys_Mem_Access_Info_splittable].
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_split_cannot paddr st 0))). cbv beta iota.
  unfold misaligned_order, sys_misaligned_order_decreasing. cbv iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rk_plain st))). cbv beta iota.
  match goal with |- context [@untilMT ?E ?V ?v0 ?m ?c ?b] =>
    assert (Hb: exists data, runm (b v0) (st, mem) = Some ((data, true, 0), (st, mem)) /\ uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 4) end.
  { cbv beta iota.
    rewrite runm_bind.
    rewrite (run_to_runm_liftR (mem := mem) (run_assert_t "loop dummy assert" st)). cbv beta iota.
    rewrite !av0.
    rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) Hp). cbv beta iota.
    unfold bind0. rewrite !runm_bind. rewrite runm_retR. cbv beta iota.
    rewrite (run_to_runm_liftR (mem := mem) (run_within_mmio_readable_none _ 4 st Hh)). cbv beta iota.
    destruct paddr as [a]. cbn [bits_of_physaddr].
    destruct (runm_read_ram4_uint a (st, mem)) as [v [Hv Hu]].
    rewrite !runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ Hv). cbv beta iota.
    rewrite !runm_retR. cbv beta iota.
    eexists. split; [reflexivity|]. rewrite uint_update_sub by lia.
    rewrite (uint_autocast v (eq_refl : 8 * 4 = 8 * (0 + 1) * 4 - 1 - (8 * 0 * 4 - 1))).
    assert (U0: uint (zeros' (8 * 1 * 4)) = 0) by (unfold uint; cbn; reflexivity).
    rewrite U0. cbn [Z.land]. rewrite Hu. cbn [snd].
    change (8 * (0 + 1) * 4 - 1 - 8 * 0 * 4 + 1) with 32. change (8 * 0 * 4) with 0.
    rewrite Z.shiftl_0_r. rewrite Z.lor_0_l. reflexivity. }
  destruct Hb as [data [Hb Hd]].
  rewrite runm_bind.
  rewrite (runm_untilMT_once _ _ _ _ _ (st, mem) (st, mem) _ (Z.le_ge _ _ Z.le_0_1) Hb (runm_retR _ _)).
  cbv beta iota. rewrite runm_retR.
  exists data. split; [exact Hd|]. reflexivity.
Qed.

Lemma runm_mem_read4_P (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 4 (Load Data) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr paddr 4 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 1 * 4), uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 4 /\
    runm (mem_read (Load Data) PBMT_PMA Machine paddr 4 false false false) (st, mem) = Some (Ok (autocast data), (st, mem)).
Proof.
  intros Hp Hm Hr Hal Hh. destruct (runm_checked_mem_read4_P paddr st mem reg Hp Hm Hr Hal Hh) as [data [Hd Hc]].
  exists data. split; [exact Hd|].
  unfold mem_read, mem_read_priv_meta. cbv iota.
  rewrite !runm_bind. rewrite Hc. cbv beta iota.
  reflexivity.
Qed.

Lemma runm_translate_and_read4_P (gva: virtaddr) (info: AccessInfo) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  info.(AccessInfo_eff_privilege) = Machine ->
  run (pmpCheck (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) 4 (Load Data) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) 4 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 1 * 4), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (bits_of_virtaddr gva))) 4 /\
    runm (translate_and_read_value gva 4 (Load Data) info false false false) (st, mem)
      = Some (Ok (Physaddr (zero_extend' 34 (bits_of_virtaddr gva)), autocast data), (st, mem)).
Proof.
  intros He Hp Hm Hr Hal Hh. unfold translate_and_read_value. rewrite He.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_translateAddr_M gva st)). cbv beta iota.
  destruct (runm_mem_read4_P (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) st mem reg Hp Hm Hr Hal Hh) as [data [Hd Hr4]].
  exists data. split; [exact Hd|].
  rewrite runm_bind. rewrite Hr4. cbv beta iota.
  reflexivity.
Qed.

Lemma runm_vmem_read_addr4_P (vaddr: virtaddr) (info: AccessInfo) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  info.(AccessInfo_eff_privilege) = Machine ->
  uint (bits_of_virtaddr vaddr) mod 4 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 (Load Data) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 4), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 /\
    runm (vmem_read_addr vaddr 4 (Load Data) info false false false) (st, mem) = Some (Ok data, (st, mem)).
Proof.
  intros He Hal Hp Hm Hr Hpal Hh. unfold vmem_read_addr, catch_early_return.
  lazymatch goal with |- exists _, _ /\ runm (try_catch ?m _) ?ms = _ =>
    assert (HH: exists data: mword (8 * 4), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (bits_of_virtaddr vaddr))) 4 /\ runm m ms = Some (Ok data, ms)) end.
  2: { destruct HH as [data [Hd HH]]. exists data. split; [exact Hd|]. apply runm_try_catch. exact HH. }
  cbv zeta. unfold bind0. rewrite !runm_bind.
  rewrite (run_to_runm_liftR (mem := mem) (run_assert_gen "sys/vmem_utils.sail:188.40-188.41" (Bool.eqb false (is_load_reserved (Load Data))) st eq_refl)). cbv beta iota.
  rewrite (run_to_runm_liftR (mem := mem) (run_read_cp st)). cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_mmtb st _ _)). cbv beta iota.
  assert (Hav: is_aligned_vaddr vaddr 4 = true).
  { destruct vaddr as [a]. cbn [bits_of_virtaddr] in Hal. unfold is_aligned_vaddr. unfold tmod_int.
    rewrite Z.rem_mod_nonneg by (try lia; pose proof (uint_range32 a); lia). rewrite Hal. reflexivity. }
  rewrite Hav. cbv [negb not]. cbv iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_split_page4 st (bits_of_virtaddr vaddr) Hal)). cbv beta iota.
  unfold and_boolM. rewrite runm_bind. rewrite runm_bind. rewrite He.
  rewrite (run_to_runm_liftR (R := result (mword (8 * 4)) ExecutionResult) (mem := mem) (run_is_vmem_active_M st)). cbv beta iota.
  rewrite runm_ret. cbv beta iota. unfold sys_misaligned_order_decreasing. cbv iota. cbv [andb negb]. cbv iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  destruct (runm_translate_and_read4_P vaddr info st mem reg He Hp Hm Hr Hpal Hh) as [d0 [Hd0 Ht]].
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ Ht). cbv beta iota.
  repeat (first [ rewrite runm_retR | rewrite runm_bind ]; cbv beta iota).
  rewrite (run_to_runm_liftR (R := result (mword (8 * 4)) ExecutionResult) (mem := mem) (run_read_cp st)). cbv beta iota.
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result (mword (8 * 4)) ExecutionResult) (mem := mem) (run_mmta st _ _)). cbv beta iota.
  rewrite runm_retR.
  eexists. split; [|reflexivity].
  rewrite uint_update_sub by lia.
  rewrite (uint_autocast (autocast d0 : mword (8 * 4)) (eq_refl : 8 * 4 = 8 * 4 - 1 - (0 - 1))).
  rewrite (uint_autocast d0 (eq_refl : 8 * 1 * 4 = 8 * 4)).
  exact Hd0.
Qed.

Lemma run_gtda_P (st: sstate) base off :
  run (get_transformed_data_addr base off (Load Data) infoM 4) st =
  Some (Ext_DataAddr_OK (Virtaddr (add_vec (sget st (ridx base)) off)), st).
Proof.
  unfold get_transformed_data_addr. cbn [AccessInfo_eff_privilege infoM].
  rewrite run_bind, run_ext_data_get_addr. cbv beta iota.
  rewrite run_bind, run_transform_M. cbv beta iota. apply run_ret.
Qed.

Lemma runm_vmem_read_explicit4_P (rs: regidx) (off: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let va := Virtaddr (add_vec (sget st (ridx rs)) off) in
  uint (add_vec (sget st (ridx rs)) off) mod 4 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 (Load Data) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 4), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 /\
    runm (vmem_read_explicit rs off 4 (Load Data) infoM false false false) (st, mem) = Some (Ok data, (st, mem)).
Proof.
  intros va Hal Hp Hm Hr Hpal Hh. unfold vmem_read_explicit, catch_early_return.
  lazymatch goal with |- exists _, _ /\ runm (try_catch ?m _) ?ms = _ =>
    assert (HH: exists data: mword (8 * 4), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 /\ runm m ms = Some (Ok data, ms)) end.
  2: { destruct HH as [data [Hd HH]]. exists data. split; [exact Hd|]. apply runm_try_catch. exact HH. }
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result (mword (8 * 4)) ExecutionResult) (mem := mem) (run_gtda_P st rs off)). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  destruct (runm_vmem_read_addr4_P va infoM st mem reg eq_refl Hal Hp Hm Hr Hpal Hh) as [d [Hd Hv]].
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ Hv). cbv beta iota.
  exists d. split; [exact Hd|]. reflexivity.
Qed.

Lemma runm_vmem_read4_P (rs: regidx) (off: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint (add_vec (sget st (ridx rs)) off) mod 4 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 (Load Data) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 4), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 /\
    runm (vmem_read rs off 4 (Load Data) false false false) (st, mem) = Some (Ok data, (st, mem)).
Proof.
  intros Hc Hmp Hal Hp Hm Hr Hpal Hh. unfold vmem_read.
  destruct (runm_vmem_read_explicit4_P rs off st mem reg Hal Hp Hm Hr Hpal Hh) as [d [Hd Hv]].
  exists d. split; [exact Hd|].
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_default_access_info_M st Hc Hmp)). cbv beta iota.
  exact Hv.
Qed.

Lemma runm_execute_LW_P (imm: mword 12) (rs1 rd: regidx) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let off := sign_extend' 32 imm in
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint (add_vec (sget st (ridx rs1)) off) mod 4 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 4 (Load Data) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 4 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 4), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 4 /\
    runm (execute_LOAD imm rs1 rd false 4) (st, mem) = Some (RETIRE_SUCCESS, (sset st (ridx rd) data, mem)).
Proof.
  intros off Hc Hmp Hal Hp Hm Hr Hpal Hh.
  destruct (runm_vmem_read4_P rs1 off st mem reg Hc Hmp Hal Hp Hm Hr Hpal Hh) as [d [Hd Hv]].
  exists d. split; [exact Hd|].
  subst off. unfold execute_LOAD. cbv zeta.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_assert_prime (Z.leb 4 xlen_bytes) _ st eq_refl)). cbv beta iota.
  rewrite runm_bind. rewrite Hv. cbv beta iota.
  unfold bind0. rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (wX_bits_run rd _ st)). cbv beta iota.
  unfold extend_value. cbv iota. rewrite sext32. reflexivity.
Qed.
