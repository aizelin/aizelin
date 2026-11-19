(** * Mode U : fetch refusé par la PMP, côté Sail

    Le cœur n'a ni Zca ni Ziccif : [fetch] lit l'instruction par [fetch_bytes] sur deux octets.  Ce fichier traite le niveau
    mémoire pour [InstructionFetch] : [pmaCheck] (attribut exécutable), [check_pma_with_pmp_priority], [checked_mem_read] et
    [mem_read] rendent [Err (paddr, f)] quand [pmpCheck] refuse l'accès de deux octets, sans changer l'état ni la mémoire ;
    puis [translateAddr] en mode U sans MMU pour [InstructionFetch].

    Axiomes : ceux de [SailMemChecked2] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam
  Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemUserL Aizelin.Sail.SailRunMemX Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL2
  Aizelin.Sail.SailMret Aizelin.Sail.SailMemAccess Aizelin.Sail.SailArith Aizelin.Sail.SailExec Aizelin.Sail.SailDecode
  Aizelin.Sail.SailMemChecked2 Aizelin.Sail.SailMemAccess2 Aizelin.Sail.SailMemLoad2 Aizelin.Sail.SailMemUserLd2
  Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemUser Aizelin.Sail.SailTrap Aizelin.Sail.SailMemAccessW
  Aizelin.Sail.SailMemUserFault.
Import Defs.
Local Open Scope Z_scope.

Lemma run_mag_aligned_F (pma: PMA) (paddr: physaddr) (width: Z) (st: sstate) :
  is_aligned_paddr paddr width = true ->
  run (mag_pma_check pma (InstructionFetch tt) paddr width) st = Some (Ok (CannotSplit, 0), st).
Proof.
  intros Hal. unfold mag_pma_check. rsteps.
  rewrite Hal. cbv [orb]. cbv iota. rsteps. reflexivity.
Qed.

Lemma run_pmaCheck_fetch (paddr: physaddr) (width: Z) (st: sstate) (reg: PMA_Region) :
  matching_pma_region (st pma_regions) paddr width = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr paddr width = true ->
  run (pmaCheck paddr width (InstructionFetch tt) PBMT_PMA false) st =
  Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit; Phys_Mem_Access_Info_granule_size_exp := 0 |}, st).
Proof.
  intros Hm Hr Hal. rewrite run_runG. unfold pmaCheck, catch_early_return. apply runG_try_catch.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (read_reg pma_regions) st (st pma_regions) st eq_refl). cbv beta iota.
  rewrite Hm. destruct reg as [attrs sz inc base]. cbn [PMA_Region_attributes] in Hr. cbv iota.
  rewrite runG_bind. rewrite runG_retR. cbv beta iota. unfold override_PMA. cbv iota.
  rewrite runG_bind. rewrite runG_retR. cbv beta iota. rewrite Hr. ifc.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (mag_pma_check inc (InstructionFetch tt) paddr width) st (Ok (CannotSplit, 0)) st (run_mag_aligned_F inc paddr width st Hal)). cbv beta iota.
  apply runG_retR.
Qed.

Lemma run_cpwpp_fetch_2_U (paddr: physaddr) (st: sstate) (reg: PMA_Region) :
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr paddr 2 = true ->
  run (check_pma_with_pmp_priority (InstructionFetch tt) PBMT_PMA User paddr 2 false) st =
  Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit; Phys_Mem_Access_Info_granule_size_exp := 0 |}, st).
Proof.
  intros Hm Hr Hal. unfold check_pma_with_pmp_priority. rewrite run_bind.
  rewrite (run_pmaCheck_fetch paddr 2 st reg Hm Hr Hal). cbv beta iota. apply run_ret.
Qed.

Lemma runm_checked_mem_read2_fetch_deny (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 2 (InstructionFetch tt) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr paddr 2 = true ->
  runm (checked_mem_read (InstructionFetch tt) PBMT_PMA User paddr 2 false false false false) (st, mem)
    = Some (Err (Physaddr (bits_of_physaddr paddr), f), (st, mem)).
Proof.
  intros Hp Hm Hr Hal. unfold checked_mem_read, catch_early_return.
  rewrite (runm_try_catch_throw _ _ (st, mem) (inl (Err (Physaddr (bits_of_physaddr paddr), f))) (st, mem)).
  - reflexivity.
  - rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_fetch_2_U paddr st reg Hm Hr Hal))). cbv beta iota.
    rewrite runmX_bind. rewrite runmX_retR. cbv beta iota. cbn [Phys_Mem_Access_Info_granule_size_exp Phys_Mem_Access_Info_splittable].
    rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_split_cannot_2 paddr st 0))). cbv beta iota.
    unfold misaligned_order, sys_misaligned_order_decreasing. cbv iota.
    rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_rk_plain_2 st))). cbv beta iota.
    rewrite runmX_bind.
    rewrite (runmX_untilMT_throw _ _ _ _ (st, mem) (st, mem) (inl (Err (Physaddr (bits_of_physaddr paddr), f)))).
    + reflexivity.
    + apply Z.le_ge, Z.le_0_1.
    + cbv beta iota.
      rewrite runmX_bind.
      rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_assert_t_2 "loop dummy assert" st))). cbv beta iota.
      rewrite !av0_2.
      rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem Hp)). cbv beta iota.
      unfold bind0. rewrite runmX_bind. cbv beta iota. rewrite runmX_bind, runmX_early. cbv iota. reflexivity.
Qed.

Lemma runm_mem_read2_fetch_deny (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 2 (InstructionFetch tt) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr paddr 2 = true ->
  runm (mem_read (InstructionFetch tt) PBMT_PMA User paddr 2 false false false) (st, mem)
    = Some (Err (Physaddr (bits_of_physaddr paddr), f), (st, mem)).
Proof.
  intros Hp Hm Hr Hal. pose proof (runm_checked_mem_read2_fetch_deny paddr st mem reg f Hp Hm Hr Hal) as Hc.
  unfold mem_read, mem_read_priv_meta. cbv iota.
  rewrite !runm_bind. rewrite Hc. cbv beta iota.
  reflexivity.
Qed.

Lemma run_tvs_UF gva (st: sstate) :
  run (translate_vs_stage gva (InstructionFetch tt) User) st = Some (Ok (zero_extend' 34 (bits_of_virtaddr gva), PBMT_PMA, init_ext_ptw), st).
Proof. reflexivity. Qed.

Lemma run_translateAddr_UF gva (st: sstate) :
  run (translateAddr gva (InstructionFetch tt) User) st = Some (Ok (Physaddr (zero_extend' 34 (bits_of_virtaddr gva)), PBMT_PMA, init_ext_ptw), st).
Proof.
  rewrite run_runG. unfold translateAddr, catch_early_return. apply runG_try_catch.
  cbv zeta. ifc. rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (satp_mode User) st Bare st (run_satp_mode_any User st)). cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (is_shadow_stack_access (InstructionFetch tt)) st false st eq_refl). cbv beta iota.
  unfold bind0, and_boolM. rewrite runG_bind. rewrite runG_bind. rewrite runG_retR. cbv beta iota.
  rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (is_svukte_qualified (InstructionFetch tt) User Bare) st false st (run_svukte_U st _)). cbv beta iota.
  rewrite runG_ret. cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (translate_vs_stage gva (InstructionFetch tt) User) st _ st (run_tvs_UF gva st)). cbv beta iota.
  ifc. apply runG_retR.
Qed.

Lemma run_effpriv_fetch (m: mword 64) (st: sstate) :
  run (effectivePrivilege (InstructionFetch tt) m User) st = Some (User, st).
Proof. reflexivity. Qed.

Lemma run_ivp_U (st: sstate) : st cur_privilege = User -> run (inVirtualPrivilege tt) st = Some (false, st).
Proof. intros H. rewrite SailTrap.run_ivp, H. reflexivity. Qed.

Lemma run_exception_context_U (f: ExceptionType) (pc: mword 32) (st: sstate) :
  st cur_privilege = User -> run (exception_context f pc) st = Some (make_instr_exception_context f pc, st).
Proof.
  intros H. unfold exception_context. rewrite run_bind, (run_ivp_U st H). cbv beta iota. apply run_ret.
Qed.

Lemma runm_fetch_bytes2_deny (pc: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  st cur_privilege = User ->
  run (pmpCheck (Physaddr (zero_extend' 34 pc)) 2 (InstructionFetch tt) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 pc)) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 pc)) 2 = true ->
  runm (fetch_bytes pc pc 2) (st, mem) = Some (FetchBytes_Exception (make_instr_exception_context f pc), (st, mem)).
Proof.
  intros Hc Hp Hm Hr Hal. unfold fetch_bytes, catch_early_return. apply runm_try_catch.
  unfold ext_fetch_check_pc. cbv iota. unfold bind0.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rd mstatus st))). cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rd cur_privilege st))). cbv beta iota. rewrite Hc.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_effpriv_fetch (st mstatus) st))). cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_translateAddr_UF (Virtaddr pc) st))). cbv beta iota.
  cbn [bits_of_virtaddr]. rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_mem_read2_fetch_deny (Physaddr (zero_extend' 34 pc)) st mem reg f Hp Hm Hr Hal)). cbv beta iota.
  rewrite runm_bind. rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_assert_gen "postlude/fetch.sail:47.30-47.31" (generic_eq (Physaddr (bits_of_physaddr (Physaddr (zero_extend' 34 pc)))) (Physaddr (zero_extend' 34 pc))) st
    (ltac:(unfold generic_eq; apply bool_decide_eq_true; reflexivity))))). cbv beta iota.
  rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_exception_context_U f pc st Hc))). cbv beta iota.
  rewrite runm_retR. reflexivity.
Qed.

Lemma ce_ziccif : currentlyEnabled Ext_Ziccif = returnM false.
Proof. reflexivity. Qed.

Lemma runm_fetch_U_deny (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  st cur_privilege = User ->
  uint (st PC) mod 4 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (st PC))) 2 (InstructionFetch tt) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (st PC))) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (st PC))) 2 = true ->
  runm (fetch tt) (st, mem) = Some (F_Error (make_instr_exception_context f (st PC)), (st, mem)).
Proof.
  intros Hc Ha Hp Hm Hr Hal. unfold fetch, catch_early_return. apply runm_try_catch.
  assert (E3: get_config_rvfi tt = false) by reflexivity. rewrite E3. cbv iota.
  assert (B0: access_vec_dec (st PC) 0 = ('b"0" : mword 1)) by (apply acc_zero; [lia | apply align_bit; [lia | exact Ha] | rewrite uint_bv'; reflexivity]).
  assert (B1: access_vec_dec (st PC) 1 = ('b"0" : mword 1)) by (apply acc_zero; [lia | apply align_bit; [lia | exact Ha] | rewrite uint_bv'; reflexivity]).
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rd PC st))). cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rd PC st))). cbv beta iota.
  assert (Hav: is_aligned_vaddr (Virtaddr (st PC)) 4 = true).
  { unfold is_aligned_vaddr, tmod_int. rewrite Z.rem_mod_nonneg by (try lia; pose proof (uint_range32 (st PC)); lia). cbn [bits_of_virtaddr]. rewrite Ha. reflexivity. }
  assert (N0: neq_vec (('b"0") : mword 1) (('b"0") : mword 1) = false) by reflexivity.
  assert (Rt: forall {E} (a: bool) (ms: mstate), runm (returnm a : monad E bool) ms = Some (a, ms)) by (intros; reflexivity).
  unfold ext_fetch_check_pc. cbv iota. unfold bind0, or_boolM, and_boolM.
  repeat (first [ rewrite runm_bind | rewrite runm_retR | rewrite Rt | rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_rd PC st)))
                | rewrite B0 | rewrite B1 | rewrite N0 | rewrite Hav | rewrite ce_ziccif
                | rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_ret false st)))
                | rewrite (runm_liftR (R := _) _ _ _ _ (runm_fetch_bytes2_deny (st PC) st mem reg f Hc Hp Hm Hr Hal))
                | cbv beta iota ]).
  reflexivity.
Qed.
