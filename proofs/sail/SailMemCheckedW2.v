(** * Rangements : [checked_mem_write], [mem_write_ea], [mem_write_value] pour 2 octet(s) aligné(s)

    Mêmes énoncés et hypothèses que [SailMemCheckedW] (largeur 2) : [runm_checked_mem_write2], [runm_mem_write_ea2],
    [runm_mem_write_value2].  Produit par substitution de la largeur depuis la version à quatre octets.

    Axiomes : seulement [rv32d.plat_term_write] (fonction du modèle) ; aucun axiome logique. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes
  Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemChecked2 Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemPmaS Aizelin.Sail.SailMemWrite Aizelin.Sail.SailMemWrite2
  Aizelin.Sail.SailArith.
Import Defs.
Local Open Scope Z_scope.

Lemma run_cpwpp_store_2 (paddr: physaddr) (st: sstate) (reg: PMA_Region) :
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 2 = true ->
  run (check_pma_with_pmp_priority (Store Data) PBMT_PMA Machine paddr 2 false) st =
  Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit; Phys_Mem_Access_Info_granule_size_exp := 0 |}, st).
Proof.
  intros Hm Hr Hal. unfold check_pma_with_pmp_priority. rewrite run_bind.
  rewrite (run_pmaCheck_store paddr 2 st reg Hm Hr Hal). cbv beta iota. apply run_ret.
Qed.

Lemma run_wk_plain_2 (st: sstate) : run (write_kind_of_flags false false false) st = Some (Write_plain, st).
Proof. reflexivity. Qed.

Lemma uint_sub32_2 (data: mword 16) : uint (autocast (subrange_vec_dec data 15 0) : mword (8 * 2)) = uint data.
Proof.
  rewrite (uint_autocast (subrange_vec_dec data 15 0) (eq_refl : 15 - 0 + 1 = 8 * 2)).
  rewrite uint_subrange by lia. change (15 - 0 + 1) with 16. rewrite Z.shiftr_0_r.
  pose proof (uint_range data ltac:(cbn; lia)) as R. apply Z.mod_small. cbn in R. lia.
Qed.

Lemma runm_checked_mem_write2 (paddr: physaddr) (data: mword 16) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 2 = true ->
  st htif_tohost_base = None ->
  runm (checked_mem_write paddr 2 data (Store Data) PBMT_PMA Machine tt false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 2 (uint data))).
Proof.
  intros Hp Hm Hr Hal Hh. unfold checked_mem_write, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_store_2 paddr st reg Hm Hr Hal))). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota. cbn [Phys_Mem_Access_Info_granule_size_exp Phys_Mem_Access_Info_splittable].
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_split_cannot_2 paddr st 0))). cbv beta iota.
  unfold misaligned_order, sys_misaligned_order_decreasing. cbv iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_wk_plain_2 st))). cbv beta iota.
  match goal with |- context [@untilMT ?E ?V ?v0 ?m ?c ?b] =>
    assert (Hb: runm (b v0) (st, mem) = Some ((true, 0, true), (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 2 (uint data)))) end.
  { cbv beta iota. cbv zeta.
    rewrite runm_bind.
    rewrite (run_to_runm_liftR (mem := mem) (run_assert_t "loop dummy assert" st)). cbv beta iota.
    rewrite !av0.
    rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_pmpCheck_off _ _ _ st Hp)). cbv beta iota.
    unfold bind0. rewrite !runm_bind. rewrite runm_retR. cbv beta iota.
    rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_within_mmio_writable_none _ 2 st Hh)). cbv beta iota.
    destruct paddr as [a]. cbn [bits_of_physaddr].
    rewrite !runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (runm_write_ram2 a _ st mem)). cbv beta iota.
    rewrite !runm_retR. cbv beta iota.
    change (8 * (0 + 1) * 2 - 1) with 15. change (8 * 0 * 2) with 0.
    change (0 =? 1 - 1) with true. cbv iota. rewrite runm_retR. apply (f_equal (fun x => Some (true, 0, true, (st, memwrite mem (bv_unsigned a) 2 x)))). exact (uint_sub32_2 data). }
  rewrite runm_bind.
  rewrite (runm_untilMT_once _ _ _ _ _ (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 2 (uint data)) (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 2 (uint data)) _ (Z.le_ge _ _ Z.le_0_1) Hb (runm_retR _ _)).
  cbv beta iota. rewrite runm_retR. reflexivity.
Qed.

Lemma runm_write_ram_ea2 (a: physaddrbits) (ms: mstate) :
  runm (write_ram_ea Write_plain (Store Data) (Physaddr a) 2) ms = Some (tt, ms).
Proof. unfold write_ram_ea. cbn. reflexivity. Qed.

Lemma runm_mem_write_ea2 (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 2 = true ->
  st htif_tohost_base = None ->
  runm (mem_write_ea paddr 2 Machine (Store Data) PBMT_PMA false false false) (st, mem) = Some (Ok tt, (st, mem)).
Proof.
  intros Hp Hm Hr Hal Hh. unfold mem_write_ea, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_store_2 paddr st reg Hm Hr Hal))). cbv beta iota.
  rewrite runm_bind. rewrite runm_retR. cbv beta iota. cbn [Phys_Mem_Access_Info_granule_size_exp Phys_Mem_Access_Info_splittable].
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_split_cannot_2 paddr st 0))). cbv beta iota.
  unfold misaligned_order, sys_misaligned_order_decreasing. cbv iota.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_wk_plain_2 st))). cbv beta iota.
  match goal with |- context [@untilMT ?E ?V ?v0 ?m ?c ?b] =>
    assert (Hb: runm (b v0) (st, mem) = Some ((true, 0), (st, mem))) end.
  { cbv beta iota. cbv zeta.
    rewrite runm_bind.
    rewrite (run_to_runm_liftR (mem := mem) (run_assert_t "loop dummy assert" st)). cbv beta iota.
    rewrite !av0.
    rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_pmpCheck_off _ _ _ st Hp)). cbv beta iota.
    unfold bind0. rewrite !runm_bind.
    rewrite (run_to_runm_liftR (mem := mem) (run_within_mmio_writable_none _ 2 st Hh)). cbv beta iota.
    destruct paddr as [a]. cbn [bits_of_physaddr]. cbv [negb not]. cbv iota.
    rewrite (runm_liftR (R := _) _ _ _ _ (runm_write_ram_ea2 a (st, mem))). cbv beta iota.
    change (0 =? 1 - 1) with true. cbv iota. rewrite runm_retR. reflexivity. }
  rewrite runm_bind.
  rewrite (runm_untilMT_once _ _ _ _ _ (st, mem) (st, mem) _ (Z.le_ge _ _ Z.le_0_1) Hb (runm_retR _ _)).
  cbv beta iota. rewrite runm_retR. reflexivity.
Qed.

Lemma runm_mem_write_value2 (paddr: physaddr) (data: mword 16) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 2 = true ->
  st htif_tohost_base = None ->
  runm (mem_write_value paddr 2 data Machine (Store Data) PBMT_PMA false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 2 (uint data))).
Proof.
  intros Hp Hm Hr Hal Hh. unfold mem_write_value, mem_write_value_priv_meta.
  assert (Hc: runm (checked_mem_write paddr 2 data (Store Data) PBMT_PMA Machine default_meta false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 2 (uint data)))) by exact (runm_checked_mem_write2 paddr data st mem reg Hp Hm Hr Hal Hh).
  rewrite runm_bind. rewrite Hc. cbv beta iota. reflexivity.
Qed.
