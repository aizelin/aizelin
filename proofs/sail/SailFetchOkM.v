(** * Mode M : fetch de 2 octets accepté, côté Sail

    Sous une PMP qui accepte l'accès [InstructionFetch] (hypothèse [pmpCheck ... = Some (None, st)]), une région PMA exécutable et alignée,
    [checked_mem_read], [mem_read], puis [fetch_bytes] sur 2 octets, enfin [fetch] rendent les octets de la mémoire sans changer l'état.

    Axiomes : ceux de [SailFetchOk]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans
  Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemChecked2 Aizelin.Sail.SailMemAccess2 Aizelin.Sail.SailMemLoad2 Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemRam2 Aizelin.Sail.SailMemUserLd2 Aizelin.Sail.SailFetchDeny Aizelin.Sail.SailMret Aizelin.Sail.SailFetchOk.
Import Defs.
Local Open Scope Z_scope.

Lemma run_svukte_M (st: sstate) (acc: MemoryAccessType mem_payload) :
  run (is_svukte_qualified acc Machine Bare) st = Some (false, st).
Proof.
  unfold is_svukte_qualified, and_boolM. rsteps.
  try ifc. rsteps. try ifc.
  try (destruct (run_senvcfg_ok st) as [v Hv]; rewrite Hv; rsteps).
  try (assert (E: generic_neq Bare Bare = false) by reflexivity; rewrite E).
  reflexivity.
Qed.

Lemma run_cpwpp_fetch_2_M (paddr: physaddr) (st: sstate) (reg: PMA_Region) :
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr paddr 2 = true ->
  run (check_pma_with_pmp_priority (InstructionFetch tt) PBMT_PMA Machine paddr 2 false) st =
  Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit; Phys_Mem_Access_Info_granule_size_exp := 0 |}, st).
Proof.
  intros Hm Hr Hal. unfold check_pma_with_pmp_priority. rewrite run_bind.
  rewrite (run_pmaCheck_fetch paddr 2 st reg Hm Hr Hal). cbv beta iota. apply run_ret.
Qed.

Lemma run_tvs_MF gva (st: sstate) :
  run (translate_vs_stage gva (InstructionFetch tt) Machine) st = Some (Ok (zero_extend' 34 (bits_of_virtaddr gva), PBMT_PMA, init_ext_ptw), st).
Proof. reflexivity. Qed.

Lemma run_translateAddr_MF gva (st: sstate) :
  run (translateAddr gva (InstructionFetch tt) Machine) st = Some (Ok (Physaddr (zero_extend' 34 (bits_of_virtaddr gva)), PBMT_PMA, init_ext_ptw), st).
Proof.
  rewrite run_runG. unfold translateAddr, catch_early_return. apply runG_try_catch.
  cbv zeta. ifc. rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (satp_mode Machine) st Bare st (run_satp_mode_any Machine st)). cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (is_shadow_stack_access (InstructionFetch tt)) st false st eq_refl). cbv beta iota.
  unfold bind0, and_boolM. rewrite runG_bind. rewrite runG_bind. rewrite runG_retR. cbv beta iota.
  rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (is_svukte_qualified (InstructionFetch tt) Machine Bare) st false st (run_svukte_M st _)). cbv beta iota.
  rewrite runG_ret. cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (translate_vs_stage gva (InstructionFetch tt) Machine) st _ st (run_tvs_MF gva st)). cbv beta iota.
  ifc. apply runG_retR.
Qed.

Lemma run_effpriv_fetch (m: mword 64) (st: sstate) :
  run (effectivePrivilege (InstructionFetch tt) m Machine) st = Some (Machine, st).
Proof. reflexivity. Qed.

Lemma runm_checked_mem_read2_fetch_ok (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 2 (InstructionFetch tt) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr paddr 2 = true ->
  st htif_tohost_base = None ->
  exists data: mword (8 * 1 * 2), uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 2 /\ runm (checked_mem_read (InstructionFetch tt) PBMT_PMA Machine paddr 2 false false false false) (st, mem)
      = Some (Ok (autocast data, default_meta), (st, mem)).
Proof.
  intros Hp Hm Hr Hal Hh. unfold checked_mem_read, catch_early_return.
  lazymatch goal with |- exists _, _ /\ runm (try_catch ?m _) ?ms = _ =>
    assert (HH: exists data: mword (8 * 1 * 2), uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 2 /\ runm m ms = Some (Ok (autocast data, default_meta), ms)) end.
  2: { destruct HH as [data [Hd HH]]. exists data. split; [exact Hd|]. apply runm_try_catch. exact HH. }
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_fetch_2_M paddr st reg Hm Hr Hal))). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR_2. cbv beta iota. cbn [Phys_Mem_Access_Info_granule_size_exp Phys_Mem_Access_Info_splittable].
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_split_cannot_2 paddr st 0))). cbv beta iota.
  unfold misaligned_order, sys_misaligned_order_decreasing. cbv iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rk_plain_2 st))). cbv beta iota.
  match goal with |- context [@untilMT ?E ?V ?v0 ?m ?c ?b] =>
    assert (Hb: exists data, runm (b v0) (st, mem) = Some ((data, true, 0), (st, mem)) /\ uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 2) end.
  { cbv beta iota.
    rewrite runm_bind.
    rewrite (run_to_runm_liftR_2 (mem := mem) (run_assert_t_2 "loop dummy assert" st)). cbv beta iota.
    rewrite !av0_2.
    rewrite runm_bind. rewrite (run_to_runm_liftR_2 (mem := mem) Hp). cbv beta iota.
    unfold bind0. rewrite !runm_bind. rewrite runm_retR_2. cbv beta iota.
    rewrite (run_to_runm_liftR_2 (mem := mem) (run_within_mmio_readable_none _ 2 st Hh)). cbv beta iota.
    destruct paddr as [a]. cbn [bits_of_physaddr].
    destruct (runm_read_ram2_uint_F a (st, mem)) as [v [Hv Hu]].
    rewrite !runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ Hv). cbv beta iota.
    rewrite !runm_retR_2. cbv beta iota.
    eexists. split; [reflexivity|]. rewrite uint_update_sub by lia.
    rewrite (uint_autocast v (eq_refl : 8 * 2 = 8 * (0 + 1) * 2 - 1 - (8 * 0 * 2 - 1))).
    assert (U0: uint (zeros' (8 * 1 * 2)) = 0) by (unfold uint; cbn; reflexivity).
    rewrite U0. cbn [Z.land]. rewrite Hu. cbn [snd].
    change (8 * (0 + 1) * 2 - 1 - 8 * 0 * 2 + 1) with 16. change (8 * 0 * 2) with 0.
    rewrite Z.shiftl_0_r. rewrite Z.lor_0_l. reflexivity. }
  destruct Hb as [data [Hb Hd]].
  rewrite runm_bind.
  rewrite (runm_untilMT_once _ _ _ _ _ (st, mem) (st, mem) _ (Z.le_ge _ _ Z.le_0_1) Hb (runm_retR_2 _ _)).
  cbv beta iota. rewrite runm_retR_2.
  exists data. split; [exact Hd|]. reflexivity.
Qed.

Lemma runm_mem_read2_fetch_ok (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 2 (InstructionFetch tt) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr paddr 2 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 1 * 2), uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 2 /\
    runm (mem_read (InstructionFetch tt) PBMT_PMA Machine paddr 2 false false false) (st, mem) = Some (Ok (autocast data), (st, mem)).
Proof.
  intros Hp Hm Hr Hal Hh. destruct (runm_checked_mem_read2_fetch_ok paddr st mem reg Hp Hm Hr Hal Hh) as [data [Hd Hc]].
  exists data. split; [exact Hd|].
  unfold mem_read, mem_read_priv_meta. cbv iota.
  rewrite !runm_bind. rewrite Hc. cbv beta iota.
  reflexivity.
Qed.

Lemma runm_fetch_bytes2_ok (fs gs: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  st cur_privilege = Machine ->
  run (pmpCheck (Physaddr (zero_extend' 34 gs)) 2 (InstructionFetch tt) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 gs)) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 gs)) 2 = true ->
  st htif_tohost_base = None ->
  exists d: mword (8 * 2), uint d = memval_nat mem (bv_unsigned (zero_extend' 34 gs)) 2 /\
    runm (fetch_bytes fs gs 2) (st, mem) = Some (@FetchBytes_Success 2 d, (st, mem)).
Proof.
  intros Hc Hp Hm Hr Hal Hh.
  destruct (runm_mem_read2_fetch_ok (Physaddr (zero_extend' 34 gs)) st mem reg Hp Hm Hr Hal Hh) as [data [Hd Hrd]].
  exists (autocast data). split.
  - rewrite (uint_autocast data (eq_refl : 8 * 1 * 2 = 8 * 2)). exact Hd.
  - unfold fetch_bytes, catch_early_return. apply runm_try_catch.
    unfold ext_fetch_check_pc. cbv iota. unfold bind0.
    rewrite runm_bind. rewrite runm_retR. cbv beta iota.
    rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rd mstatus st))). cbv beta iota.
    rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rd cur_privilege st))). cbv beta iota. rewrite Hc.
    rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_effpriv_fetch (st mstatus) st))). cbv beta iota.
    rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_translateAddr_MF (Virtaddr gs) st))). cbv beta iota.
    cbn [bits_of_virtaddr]. rewrite runm_bind. rewrite runm_retR. cbv beta iota.
    rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ Hrd). cbv beta iota.
    rewrite runm_retR. reflexivity.
Qed.

Lemma runm_fetch_M_ok (st: sstate) (mem: pmem) (reg1 reg2: PMA_Region) :
  st cur_privilege = Machine ->
  uint (st PC) mod 4 = 0 ->
  st htif_tohost_base = None ->
  run (pmpCheck (Physaddr (zero_extend' 34 (st PC))) 2 (InstructionFetch tt) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (st PC))) 2 = Some reg1 ->
  (reg1.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (st PC))) 2 = true ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 (InstructionFetch tt) Machine) st = Some (None, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 = Some reg2 ->
  (reg2.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 = true ->
  exists ilo ihi: mword (8 * 2),
    uint ilo = memval_nat mem (bv_unsigned (zero_extend' 34 (st PC))) 2 /\
    uint ihi = memval_nat mem (bv_unsigned (zero_extend' 34 (add_vec_int (st PC) 2))) 2 /\
    runm (fetch tt) (st, mem) = Some ((if isRVC ilo then F_RVC ilo else F_Base (concat_vec ihi ilo)), (st, mem)).
Proof.
  intros Hc Ha Hh Hp1 Hm1 Hr1 Hal1 Hp2 Hm2 Hr2 Hal2.
  destruct (runm_fetch_bytes2_ok (st PC) (st PC) st mem reg1 Hc Hp1 Hm1 Hr1 Hal1 Hh) as [ilo [Hu1 Hf1]].
  destruct (runm_fetch_bytes2_ok (st PC) (add_vec_int (st PC) 2) st mem reg2 Hc Hp2 Hm2 Hr2 Hal2 Hh) as [ihi [Hu2 Hf2]].
  exists ilo, ihi. split; [exact Hu1|]. split; [exact Hu2|].
  unfold fetch, catch_early_return. apply runm_try_catch.
  assert (E3: get_config_rvfi tt = false) by reflexivity. rewrite E3. cbv iota.
  assert (B0: access_vec_dec (st PC) 0 = ('b"0" : mword 1)) by (apply acc_zero; [lia | apply align_bit; [lia | exact Ha] | rewrite uint_bv'; reflexivity]).
  assert (B1: access_vec_dec (st PC) 1 = ('b"0" : mword 1)) by (apply acc_zero; [lia | apply align_bit; [lia | exact Ha] | rewrite uint_bv'; reflexivity]).
  assert (Hav: is_aligned_vaddr (Virtaddr (st PC)) 4 = true).
  { unfold is_aligned_vaddr, tmod_int. rewrite Z.rem_mod_nonneg by (try lia; pose proof (uint_range32 (st PC)); lia). cbn [bits_of_virtaddr]. rewrite Ha. reflexivity. }
  assert (N0: neq_vec (('b"0") : mword 1) (('b"0") : mword 1) = false) by reflexivity.
  assert (Rt: forall {E} (a: bool) (ms: mstate), runm (returnm a : monad E bool) ms = Some (a, ms)) by (intros; reflexivity).
  unfold ext_fetch_check_pc. cbv iota. unfold bind0, or_boolM, and_boolM.
  destruct (isRVC ilo) eqn:ER.
  - repeat (first [ rewrite runm_bind | rewrite runm_retR | rewrite Rt | rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rd PC st)))
                | rewrite B0 | rewrite B1 | rewrite N0 | rewrite Hav | rewrite ce_ziccif
                | rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_ret false st)))
                | rewrite (runm_liftR (R := _) _ _ _ _ Hf1) | rewrite ER
                | cbv beta iota ]).
    reflexivity.
  - repeat (first [ rewrite runm_bind | rewrite runm_retR | rewrite Rt | rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rd PC st)))
                | rewrite B0 | rewrite B1 | rewrite N0 | rewrite Hav | rewrite ce_ziccif
                | rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_ret false st)))
                | rewrite (runm_liftR (R := _) _ _ _ _ Hf1) | rewrite (runm_liftR (R := _) _ _ _ _ Hf2) | rewrite ER
                | cbv beta iota ]).
    reflexivity.
Qed.
