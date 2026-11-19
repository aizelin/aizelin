From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans.
Import Defs.
Local Open Scope Z_scope.

(** * Chargements : de [checked_mem_read] à [execute_LOAD] pour LW

    Chaîne de lemmes, dans [runm] (lectures en mémoire) ou [run] : [run_default_access_info_M], [run_transform_M],
    [run_gtda] ([get_transformed_data_addr]), [run_split_page4] (un accès de quatre octets aligné ne coupe pas la page),
    [run_is_vmem_active_M], [run_mmtb]/[run_mmta] (Sdtrig absent), [runm_mem_read4], [runm_translate_and_read4],
    [runm_vmem_read_addr4], [runm_vmem_read_explicit4], [runm_vmem_read4] et le but : [runm_execute_LW].

    [runm_execute_LW] : [execute_LOAD imm rs1 rd false 4] (LW) réussit, rend [RETIRE_SUCCESS], laisse la mémoire
    inchangée et ne modifie que le registre [rd] ([sset], valeur = mot little-endian des quatre octets à l'adresse
    [rs1 + imm]).

    Hypothèses exactes : privilège courant Machine, [mstatus.MPRV] = 0 (donc privilège effectif Machine, [satp] Bare) ;
    adresse alignée sur quatre octets ; les seize [pmpcfg] à A = OFF (aucune PMA/PMP active hors PMA) ; une région PMA
    lisible couvre l'adresse physique sur quatre octets ; [htif_tohost_base = None] ; modèle Sail sans CLINT.
    Limites : aucun chargement en mode U, aucun chargement mal aligné, aucune faute ; ce n'est pas encore le cas réel du
    système (mode U, PMP active).

    Axiomes : seulement des fonctions du modèle ([rv32d.plat_term_write], [rv32d.load_reservation], liste exacte de
    [axiomes-modele.txt]) mentionnées par les énoncés ; aucun axiome logique. *)

Lemma run_ce_sdtrig (st: sstate) : run (currentlyEnabled Ext_Sdtrig) st = Some (false, st).
Proof.
  assert (E: currentlyEnabled Ext_Sdtrig = returnM false) by reflexivity. rewrite E. apply run_ret.
Qed.

Lemma run_default_access_info_M (st: sstate) :
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  run (default_access_info (Load Data)) st =
  Some ({| AccessInfo_eff_privilege := Machine; AccessInfo_pmlen := 0; AccessInfo_as_guest := false |}, st).
Proof.
  intros Hc Hp. unfold default_access_info.
  rsteps. unfold effectivePrivilege. cbv [is_implicit_access]. cbv iota.
  cbv [negb not andb]. cbv iota. rewrite Hp. cbv iota.
  rewrite Hc. rsteps. unfold get_pmlen, is_pmm_applicable. cbv iota. rsteps. reflexivity.
Qed.

Lemma run_satp_mode_M (st: sstate) : run (satp_mode Machine) st = Some (Bare, st).
Proof.
  unfold satp_mode. unfold or_boolM. rsteps. reflexivity.
Qed.

Lemma mword_eq_uint {n} (a b: mword n) : uint a = uint b -> a = b.
Proof. intros H. rewrite !uint_bv' in H. apply bv_eq. exact H. Qed.

Lemma uint_zext {a} (v: mword a) n : 0 <= a -> a <= n -> uint (zero_extend v n : mword n) = uint v.
Proof.
  intros H0 H1. rewrite !uint_bv'. unfold zero_extend, extz_vec. cbn.
  unfold MachineWord.MachineWord.zero_extend.
  apply bv_zero_extend_unsigned. zify. lia.
Qed.

Lemma pmpa0 (v: mword 32) : pm_transform_PA (Virtaddr v) 0 = Virtaddr v.
Proof.
  unfold pm_transform_PA. f_equal. apply mword_eq_uint. unfold zero_extend'. change xlen with 32. erewrite uint_zext; [|lia|lia].
  rewrite (uint_subrange v (32 - 0 - 1) 0) by lia. change (32 - 0 - 1 - 0 + 1) with 32. rewrite Z.shiftr_0_r.
  pose proof (bv_unsigned_in_range _ v) as R. rewrite uint_bv'. unfold bv_modulus in R.
  change (Z.of_N (MachineWord.MachineWord.Z_idx 32)) with 32 in R. apply Z.mod_small. exact R.
Qed.

Lemma run_ext_data_get_addr (st: sstate) base off acc w :
  run (ext_data_get_addr base off acc w) st = Some (Ext_DataAddr_OK (Virtaddr (add_vec (sget st (ridx base)) off)), st).
Proof.
  unfold ext_data_get_addr. rewrite run_bind, rX_bits_run. cbv beta iota. apply run_ret.
Qed.

Lemma run_transform_M (st: sstate) (v: virtaddr) :
  run (transform_effective_address v {| AccessInfo_eff_privilege := Machine; AccessInfo_pmlen := 0; AccessInfo_as_guest := false |}) st = Some (v, st).
Proof.
  unfold transform_effective_address. cbn [AccessInfo_eff_privilege AccessInfo_pmlen].
  assert (E1: (generic_eq Machine VirtualSupervisor || generic_eq Machine VirtualUser) = false) by reflexivity.
  rewrite E1. cbv iota. rewrite run_bind, run_satp_mode_M. cbv beta iota.
  assert (E2: generic_eq Bare Bare = true) by reflexivity. rewrite E2. cbv iota.
  destruct v as [w]. rewrite pmpa0. apply run_ret.
Qed.

Lemma uint_page_mask :
  uint (update_subrange_vec_dec (ones 32 : bits 32) (pagesize_bits - 1) 0 (zeros' (12 - 1 - (0 - 1)))) = 4294963200.
Proof. vm_compute. reflexivity. Qed.

Lemma z_page_same (A: Z) : 0 <= A < 2 ^ 32 -> A mod 4 = 0 ->
  Z.land A 4294963200 = Z.land (((A + 4) mod 2 ^ 32 - 1) mod 2 ^ 32) 4294963200.
Proof.
  intros HA H4.
  assert (E: ((A + 4) mod 2 ^ 32 - 1) mod 2 ^ 32 = A + 3).
  { change (2 ^ 32) with 4294967296 in *. lia. }
  rewrite E. apply Z.bits_inj'. intros j Hj. rewrite !Z.land_spec.
  destruct (Z_lt_dec j 12) as [L|L].
  - assert (Hf: Z.testbit 4294963200 j = false).
    { change 4294963200 with (Z.shiftl (Z.ones 20) 12). rewrite Z.shiftl_spec_low by lia. reflexivity. }
    rewrite Hf. rewrite !Bool.andb_false_r. reflexivity.
  - f_equal.
    assert (H1: forall z, Z.testbit z j = Z.testbit (z / 4096) (j - 12)).
    { intros z. change 4096 with (2 ^ 12). rewrite <- Z.shiftr_div_pow2 by lia. rewrite Z.shiftr_spec by lia. f_equal. lia. }
    rewrite (H1 A), (H1 (A + 3)). f_equal. lia.
Qed.

Lemma run_split_page4 (st: sstate) (addr: mword 32) :
  uint addr mod 4 = 0 ->
  run (split_on_page_boundary addr 4) st = Some ((4, 0), st).
Proof.
  intros Ha. unfold split_on_page_boundary.
  assert (E: eq_vec (and_vec addr (update_subrange_vec_dec (ones 32 : bits 32) (pagesize_bits - 1) 0 (zeros' (12 - 1 - (0 - 1)))))
                    (and_vec (sub_vec_int (add_vec_int addr 4) 1) (update_subrange_vec_dec (ones 32 : bits 32) (pagesize_bits - 1) 0 (zeros' (12 - 1 - (0 - 1))))) = true).
  { apply eq_vec_true_iff. apply mword_eq_uint. rewrite !uint_and_vec, uint_page_mask.
    unfold sub_vec_int, add_vec_int. rewrite uint_sub_vec, uint_add_vec.
    rewrite (uint_of_int 32 1) by lia. rewrite (uint_of_int 32 4) by lia.
    pose proof (uint_range32 addr) as R.
    change (1 mod 2 ^ 32) with 1. change (4 mod 2 ^ 32) with 4.
    apply z_page_same; assumption. }
  rewrite E. cbv iota. apply run_ret.
Qed.

Lemma runm_mem_read4 (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr paddr 4 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 1 * 4), uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 4 /\
    runm (mem_read (Load Data) PBMT_PMA Machine paddr 4 false false false) (st, mem) = Some (Ok (autocast data), (st, mem)).
Proof.
  intros Hp Hm Hr Hal Hh. destruct (runm_checked_mem_read4 paddr st mem reg Hp Hm Hr Hal Hh) as [data [Hd Hc]].
  exists data. split; [exact Hd|].
  unfold mem_read, mem_read_priv_meta. cbv iota.
  rewrite !runm_bind. rewrite Hc. cbv beta iota.
  reflexivity.
Qed.

Lemma runm_translate_and_read4 (gva: virtaddr) (info: AccessInfo) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  info.(AccessInfo_eff_privilege) = Machine ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) 4 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 1 * 4), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (bits_of_virtaddr gva))) 4 /\
    runm (translate_and_read_value gva 4 (Load Data) info false false false) (st, mem)
      = Some (Ok (Physaddr (zero_extend' 34 (bits_of_virtaddr gva)), autocast data), (st, mem)).
Proof.
  intros He Hp Hm Hr Hal Hh. unfold translate_and_read_value. rewrite He.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_translateAddr_M gva st)). cbv beta iota.
  destruct (runm_mem_read4 (Physaddr (zero_extend' 34 (bits_of_virtaddr gva))) st mem reg Hp Hm Hr Hal Hh) as [data [Hd Hr4]].
  exists data. split; [exact Hd|].
  rewrite runm_bind. rewrite Hr4. cbv beta iota.
  reflexivity.
Qed.

Lemma run_is_vmem_active_M (st: sstate) : run (is_vmem_active Machine) st = Some (false, st).
Proof.
  unfold is_vmem_active. cbv [privLevel_is_virtual]. cbv iota.
  assert (E1: (generic_eq Machine VirtualSupervisor || generic_eq Machine VirtualUser) = false) by reflexivity.
  rewrite E1. cbv iota. rewrite run_bind, run_satp_mode_M. cbv beta iota.
  assert (E2: generic_neq Bare Bare = false) by reflexivity. rewrite E2. apply run_ret.
Qed.

Lemma run_mmtb (st: sstate) priv payload : run (match_memory_trigger_before priv payload) st = Some (None, st).
Proof.
  unfold match_memory_trigger_before. assert (E: currentlyEnabled Ext_Sdtrig = returnM false) by reflexivity. rewrite E.
  rewrite run_bind0 || rewrite run_bind. cbv beta iota. cbv [negb not]. cbv iota. apply run_ret.
Qed.

Lemma run_mmta (st: sstate) priv payload : run (match_memory_trigger_after priv payload) st = Some (tt, st).
Proof.
  unfold match_memory_trigger_after. assert (E: currentlyEnabled Ext_Sdtrig = returnM false) by reflexivity. rewrite E.
  rewrite run_bind0 || rewrite run_bind. cbv beta iota. cbv [negb not]. cbv iota. apply run_ret.
Qed.


Lemma run_assert_gen s (b: bool) (st: sstate) : b = true -> run (assert_exp b s) st = Some (tt, st).
Proof. intros H. subst. reflexivity. Qed.

Lemma run_read_cp (st: sstate) : run (read_reg cur_privilege) st = Some (st cur_privilege, st).
Proof. reflexivity. Qed.

Lemma runm_vmem_read_addr4 (vaddr: virtaddr) (info: AccessInfo) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  info.(AccessInfo_eff_privilege) = Machine ->
  uint (bits_of_virtaddr vaddr) mod 4 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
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
  destruct (runm_translate_and_read4 vaddr info st mem reg He Hp Hm Hr Hpal Hh) as [d0 [Hd0 Ht]].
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


Definition infoM : AccessInfo := {| AccessInfo_eff_privilege := Machine; AccessInfo_pmlen := 0; AccessInfo_as_guest := false |}.

Lemma run_gtda (st: sstate) base off :
  run (get_transformed_data_addr base off (Load Data) infoM 4) st =
  Some (Ext_DataAddr_OK (Virtaddr (add_vec (sget st (ridx base)) off)), st).
Proof.
  unfold get_transformed_data_addr. cbn [AccessInfo_eff_privilege infoM].
  rewrite run_bind, run_ext_data_get_addr. cbv beta iota.
  rewrite run_bind, run_transform_M. cbv beta iota. apply run_ret.
Qed.

Lemma runm_vmem_read_explicit4 (rs: regidx) (off: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let va := Virtaddr (add_vec (sget st (ridx rs)) off) in
  uint (add_vec (sget st (ridx rs)) off) mod 4 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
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
  rewrite runm_bind. rewrite (run_to_runm_liftR (R := result (mword (8 * 4)) ExecutionResult) (mem := mem) (run_gtda st rs off)). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota.
  destruct (runm_vmem_read_addr4 va infoM st mem reg eq_refl Hal Hp Hm Hr Hpal Hh) as [d [Hd Hv]].
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ Hv). cbv beta iota.
  exists d. split; [exact Hd|]. reflexivity.
Qed.

Lemma runm_vmem_read4 (rs: regidx) (off: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint (add_vec (sget st (ridx rs)) off) mod 4 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 4), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (add_vec (sget st (ridx rs)) off))) 4 /\
    runm (vmem_read rs off 4 (Load Data) false false false) (st, mem) = Some (Ok data, (st, mem)).
Proof.
  intros Hc Hmp Hal Hp Hm Hr Hpal Hh. unfold vmem_read.
  destruct (runm_vmem_read_explicit4 rs off st mem reg Hal Hp Hm Hr Hpal Hh) as [d [Hd Hv]].
  exists d. split; [exact Hd|].
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_default_access_info_M st Hc Hmp)). cbv beta iota.
  exact Hv.
Qed.

Lemma sext32 (d: mword 32) : sign_extend' 32 d = d.
Proof.
  unfold sign_extend', sign_extend, exts_vec. cbn. unfold MachineWord.MachineWord.sign_extend. change (Z.to_N 32) with 32%N. apply bv_sign_extend_idemp.
Qed.

Lemma run_assert_prime (b: bool) s (st: sstate) (H: b = true) : run (assert_exp' b s) st = Some (H, st).
Proof. subst. reflexivity. Qed.

Lemma runm_execute_LW (imm: mword 12) (rs1 rd: regidx) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let off := sign_extend' 32 imm in
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint (add_vec (sget st (ridx rs1)) off) mod 4 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 4 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 4), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 4 /\
    runm (execute_LOAD imm rs1 rd false 4) (st, mem) = Some (RETIRE_SUCCESS, (sset st (ridx rd) data, mem)).
Proof.
  intros off Hc Hmp Hal Hp Hm Hr Hpal Hh.
  destruct (runm_vmem_read4 rs1 off st mem reg Hc Hmp Hal Hp Hm Hr Hpal Hh) as [d [Hd Hv]].
  exists d. split; [exact Hd|].
  subst off. unfold execute_LOAD. cbv zeta.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_assert_prime (Z.leb 4 xlen_bytes) _ st eq_refl)). cbv beta iota.
  rewrite runm_bind. rewrite Hv. cbv beta iota.
  unfold bind0. rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (wX_bits_run rd _ st)). cbv beta iota.
  unfold extend_value. cbv iota. rewrite sext32. reflexivity.
Qed.
