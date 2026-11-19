(** * Mode U : chargement de 1 octet(s) refusé par la PMP, côté Sail

    Comme [SailMemUserFault] (chargement de quatre octets), pour la largeur 1 : [runm_execute_LOAD1_U_deny] rend le [Trap] de
    la faute d'accès de chargement ([is_unsigned] quelconque).  Fichier engendré par [scripts/sail-gen-user-fault.py 1].

    Axiomes : ceux de [SailMemChecked1], [SailMemAccess1] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam
  Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemUserL Aizelin.Sail.SailRunMemX Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL2
  Aizelin.Sail.SailMret Aizelin.Sail.SailMemAccess Aizelin.Sail.SailArith Aizelin.Sail.SailExec Aizelin.Sail.SailDecode
  Aizelin.Sail.SailMemChecked1 Aizelin.Sail.SailMemAccess1 Aizelin.Sail.SailMemLoad1 Aizelin.Sail.SailMemUserLd1
  Aizelin.Sail.SailMemUserFault.
Import Defs.
Local Open Scope Z_scope.

Lemma runm_checked_mem_read1_deny (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 1 (Load Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) paddr 1 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr paddr 1 = true ->
  runm (checked_mem_read (Load Data) PBMT_PMA User paddr 1 false false false false) (st, mem)
    = Some (Err (Physaddr (bits_of_physaddr paddr), f), (st, mem)).
Proof.
  intros Hp Hm Hr Hal. unfold checked_mem_read, catch_early_return.
  rewrite (runm_try_catch_throw _ _ (st, mem) (inl (Err (Physaddr (bits_of_physaddr paddr), f))) (st, mem)).
  - reflexivity.
  - rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_load_1_U paddr st reg Hm Hr Hal))). cbv beta iota.
    rewrite runmX_bind. rewrite runmX_retR. cbv beta iota. cbn [Phys_Mem_Access_Info_granule_size_exp Phys_Mem_Access_Info_splittable].
    rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_split_cannot_1 paddr st 0))). cbv beta iota.
    unfold misaligned_order, sys_misaligned_order_decreasing. cbv iota.
    rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_rk_plain_1 st))). cbv beta iota.
    rewrite runmX_bind.
    rewrite (runmX_untilMT_throw _ _ _ _ (st, mem) (st, mem) (inl (Err (Physaddr (bits_of_physaddr paddr), f)))).
    + reflexivity.
    + apply Z.le_ge, Z.le_0_1.
    + cbv beta iota.
      rewrite runmX_bind.
      rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem (run_assert_t_1 "loop dummy assert" st))). cbv beta iota.
      rewrite !av0_1.
      rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (run_to_runm _ _ _ _ mem Hp)). cbv beta iota.
      unfold bind0. rewrite runmX_bind. cbv beta iota. rewrite runmX_bind, runmX_early. cbv iota. reflexivity.
Qed.

Lemma runm_mem_read1_deny (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  run (pmpCheck (Physaddr (bits_of_physaddr paddr)) 1 (Load Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) paddr 1 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr paddr 1 = true ->
  runm (mem_read (Load Data) PBMT_PMA User paddr 1 false false false) (st, mem)
    = Some (Err (Physaddr (bits_of_physaddr paddr), f), (st, mem)).
Proof.
  intros Hp Hm Hr Hal. pose proof (runm_checked_mem_read1_deny paddr st mem reg f Hp Hm Hr Hal) as Hc.
  unfold mem_read, mem_read_priv_meta. cbv iota.
  rewrite !runm_bind. rewrite Hc. cbv beta iota.
  reflexivity.
Qed.

Lemma runm_translate_and_read1_deny (gva: virtaddr) (info: AccessInfo) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  info.(AccessInfo_eff_privilege) = User ->
  run (pmpCheck (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) 1 (Load Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) 1 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) 1 = true ->
  runm (translate_and_read_value gva 1 (Load Data) info false false false) (st, mem)
    = Some (Err (Trap (st cur_privilege,
                       mem_exception_context f (subrange_vec_dec (zero_extend' 34 (bits_of_virtaddr gva)) (Z.sub xlen 1) 0) info,
                       st PC)), (st, mem)).
Proof.
  intros He Hp Hm Hr Hal. unfold translate_and_read_value. rewrite He.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_translateAddr_U gva st)). cbv beta iota.
  rewrite runm_bind. rewrite (runm_mem_read1_deny (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) st mem reg f Hp Hm Hr Hal).
  cbv beta iota. destruct gva as [gb]. cbn [bits_of_virtaddr bits_of_physaddr].
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_exception_vaddr_U info gb _ _ st He)). cbv beta iota.
  unfold memory_exception. rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_trap_ctx _ st)). cbv beta iota.
  reflexivity.
Qed.

Lemma runm_vmem_read_addr1_deny (vaddr: virtaddr) (info: AccessInfo) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  info.(AccessInfo_eff_privilege) = User ->
  uint (bits_of_virtaddr vaddr) mod 1 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 1 (Load Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 1 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (bits_of_virtaddr vaddr))) 1 = true ->
  runm (vmem_read_addr vaddr 1 (Load Data) info false false false) (st, mem)
    = Some (Err (Trap (st cur_privilege,
                       mem_exception_context f (subrange_vec_dec (zero_extend' 34 (bits_of_virtaddr vaddr)) (Z.sub xlen 1) 0) info,
                       st PC)), (st, mem)).
Proof.
  intros He Hal Hp Hm Hr Hpal. unfold vmem_read_addr, catch_early_return.
  rewrite (runm_try_catch_throw _ _ (st, mem) (inl (Err (Trap (st cur_privilege,
                       mem_exception_context f (subrange_vec_dec (zero_extend' 34 (bits_of_virtaddr vaddr)) (Z.sub xlen 1) 0) info, st PC)))) (st, mem)).
  - reflexivity.
  - cbv zeta. unfold bind0. rewrite !runmX_bind.
    rewrite (run_to_runmX_liftR (mem := mem) (run_assert_gen "sys/vmem_utils.sail:188.40-188.41" (Bool.eqb false (is_load_reserved (Load Data))) st eq_refl)). cbv beta iota.
    rewrite (run_to_runmX_liftR (mem := mem) (run_read_cp st)). cbv beta iota.
    rewrite runmX_bind. rewrite (run_to_runmX_liftR (mem := mem) (run_mmtb st _ _)). cbv beta iota.
    assert (Hav: is_aligned_vaddr vaddr 1 = true).
    { destruct vaddr as [a]. cbn [bits_of_virtaddr] in Hal. unfold is_aligned_vaddr. unfold tmod_int.
      rewrite Z.rem_mod_nonneg by (try lia; pose proof (uint_range32 a); lia). rewrite Hal. reflexivity. }
    rewrite Hav. cbv [negb not]. cbv iota.
    rewrite runmX_bind. rewrite runmX_retR. cbv beta iota.
    rewrite runmX_bind. rewrite runmX_retR. cbv beta iota.
    rewrite runmX_bind. rewrite (run_to_runmX_liftR (mem := mem) (run_split_page1 st (bits_of_virtaddr vaddr) Hal)). cbv beta iota.
    unfold and_boolM. rewrite runmX_bind. rewrite runmX_bind. rewrite He.
    rewrite (run_to_runmX_liftR (R := result (mword (8 * 1)) ExecutionResult) (mem := mem) (run_is_vmem_active_U st)). cbv beta iota.
    rewrite runmX_ret. cbv beta iota. unfold sys_misaligned_order_decreasing. cbv iota. cbv [andb negb]. cbv iota.
    rewrite runmX_bind. rewrite runmX_retR. cbv beta iota.
    rewrite runmX_bind. rewrite (runmX_liftR _ _ _ _ (runm_translate_and_read1_deny vaddr info st mem reg f He Hp Hm Hr Hpal)). cbv beta iota.
    cbv beta iota. rewrite ?runmX_bind. rewrite runmX_early. cbv iota. reflexivity.
Qed.

Lemma runm_vmem_read_explicit1_deny (rs: regidx) (off: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  let va := Virtaddr (add_vec (sget st (ridx rs)) off) in
  uint (add_vec (sget st (ridx rs)) off) mod 1 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 1 (Load Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 1 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 1 = true ->
  runm (vmem_read_explicit rs off 1 (Load Data) infoU false false false) (st, mem)
    = Some (Err (with_excinst_offset (trapU st f (zero_extend' 34 (add_vec (sget st (ridx rs)) off)) infoU) va), (st, mem)).
Proof.
  intros va Hal Hp Hm Hr Hpal. unfold vmem_read_explicit, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result (mword (8 * 1)) ExecutionResult) (mem := mem) (run_gtda_1_U st rs off)). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_vmem_read_addr1_deny va infoU st mem reg f eq_refl Hal Hp Hm Hr Hpal)). cbv beta iota.
  rewrite runm_retR. reflexivity.
Qed.

Lemma runm_vmem_read1_deny (rs: regidx) (off: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  st cur_privilege = User ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint (add_vec (sget st (ridx rs)) off) mod 1 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 1 (Load Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 1 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 1 = true ->
  runm (vmem_read rs off 1 (Load Data) false false false) (st, mem)
    = Some (Err (with_excinst_offset (trapU st f (zero_extend' 34 (add_vec (sget st (ridx rs)) off)) infoU)
                   (Virtaddr (add_vec (sget st (ridx rs)) off))), (st, mem)).
Proof.
  intros Hc Hmp Hal Hp Hm Hr Hpal. unfold vmem_read.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_default_access_info_U st Hc Hmp)). cbv beta iota.
  exact (runm_vmem_read_explicit1_deny rs off st mem reg f Hal Hp Hm Hr Hpal).
Qed.

Lemma runm_execute_LOAD1_U_deny (imm: mword 12) (u: bool) (rs1 rd: regidx) (st: sstate) (mem: pmem) (reg: PMA_Region) (f: ExceptionType) :
  let off := sign_extend' 32 imm in
  st cur_privilege = User ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint (add_vec (sget st (ridx rs1)) off) mod 1 = 0 ->
  run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 1 (Load Data) User) st = Some (Some f, st) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 1 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 1 = true ->
  runm (execute_LOAD imm rs1 rd u 1) (st, mem)
    = Some (with_excinst_offset (trapU st f (zero_extend' 34 (add_vec (sget st (ridx rs1)) off)) infoU)
              (Virtaddr (add_vec (sget st (ridx rs1)) off)), (st, mem)).
Proof.
  intros off Hc Hmp Hal Hp Hm Hr Hpal.
  pose proof (runm_vmem_read1_deny rs1 off st mem reg f Hc Hmp Hal Hp Hm Hr Hpal) as Hv.
  subst off. unfold execute_LOAD. cbv zeta.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_assert_prime (Z.leb 1 xlen_bytes) _ st eq_refl)). cbv beta iota.
  rewrite runm_bind. rewrite Hv. cbv beta iota. reflexivity.
Qed.
