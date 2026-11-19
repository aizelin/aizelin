(** * Rangements : [checked_mem_write], [mem_write_ea], [mem_write_value] pour quatre octets alignés

    Dans [runm] : [runm_checked_mem_write4] (écriture réussie, [Ok true], registres inchangés, la mémoire reçoit les quatre
    octets de [data] en little-endian), [runm_mem_write_ea4] ([Ok tt], état inchangé), [runm_mem_write_value4] (comme
    [runm_checked_mem_write4]).

    Hypothèses exactes : [Store Data], privilège Machine, [PBMT_PMA], seize [pmpcfg] à A = OFF, région PMA inscriptible
    couvrant l'adresse sur quatre octets, adresse alignée, [htif_tohost_base = None], sans CLINT.

    Axiomes : seulement [rv32d.plat_term_write] (fonction du modèle de la liste [axiomes-modele.txt], citée par
    l'énoncé de [translateAddr] importé) ; aucun axiome logique. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes
  Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemPmaS Aizelin.Sail.SailMemWrite
  Aizelin.Sail.SailArith.
Import Defs.
Local Open Scope Z_scope.

Lemma run_cpwpp_store (paddr: physaddr) (st: sstate) (reg: PMA_Region) :
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 4 = true ->
  run (check_pma_with_pmp_priority (Store Data) PBMT_PMA Machine paddr 4 false) st =
  Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit; Phys_Mem_Access_Info_granule_size_exp := 0 |}, st).
Proof.
  intros Hm Hr Hal. unfold check_pma_with_pmp_priority. rewrite run_bind.
  rewrite (run_pmaCheck_store paddr 4 st reg Hm Hr Hal). cbv beta iota. apply run_ret.
Qed.

Lemma run_wk_plain (st: sstate) : run (write_kind_of_flags false false false) st = Some (Write_plain, st).
Proof. reflexivity. Qed.

Lemma uint_sub32 (data: mword 32) : uint (autocast (subrange_vec_dec data 31 0) : mword (8 * 4)) = uint data.
Proof.
  rewrite (uint_autocast (subrange_vec_dec data 31 0) (eq_refl : 31 - 0 + 1 = 8 * 4)).
  rewrite uint_subrange by lia. change (31 - 0 + 1) with 32. rewrite Z.shiftr_0_r.
  pose proof (uint_range32 data) as R. apply Z.mod_small. exact R.
Qed.

Lemma runm_checked_mem_write4 (paddr: physaddr) (data: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 4 = true ->
  st htif_tohost_base = None ->
  runm (checked_mem_write paddr 4 data (Store Data) PBMT_PMA Machine tt false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 4 (uint data))).
Proof.
  intros Hp Hm Hr Hal Hh. unfold checked_mem_write, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_store paddr st reg Hm Hr Hal))). cbv beta iota.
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
    rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_pmpCheck_off _ _ _ st Hp)). cbv beta iota.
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

Lemma runm_write_ram_ea4 (a: physaddrbits) (ms: mstate) :
  runm (write_ram_ea Write_plain (Store Data) (Physaddr a) 4) ms = Some (tt, ms).
Proof. unfold write_ram_ea. cbn. reflexivity. Qed.

Lemma runm_mem_write_ea4 (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 4 = true ->
  st htif_tohost_base = None ->
  runm (mem_write_ea paddr 4 Machine (Store Data) PBMT_PMA false false false) (st, mem) = Some (Ok tt, (st, mem)).
Proof.
  intros Hp Hm Hr Hal Hh. unfold mem_write_ea, catch_early_return.
  apply runm_try_catch.
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_store paddr st reg Hm Hr Hal))). cbv beta iota.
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
    rewrite runm_bind. rewrite (run_to_runm_liftR (mem := mem) (run_pmpCheck_off _ _ _ st Hp)). cbv beta iota.
    unfold bind0. rewrite !runm_bind.
    rewrite (run_to_runm_liftR (mem := mem) (run_within_mmio_writable_none _ 4 st Hh)). cbv beta iota.
    destruct paddr as [a]. cbn [bits_of_physaddr]. cbv [negb not]. cbv iota.
    rewrite (runm_liftR (R := _) _ _ _ _ (runm_write_ram_ea4 a (st, mem))). cbv beta iota.
    change (0 =? 1 - 1) with true. cbv iota. rewrite runm_retR. reflexivity. }
  rewrite runm_bind.
  rewrite (runm_untilMT_once _ _ _ _ _ (st, mem) (st, mem) _ (Z.le_ge _ _ Z.le_0_1) Hb (runm_retR _ _)).
  cbv beta iota. rewrite runm_retR. reflexivity.
Qed.

Lemma runm_mem_write_value4 (paddr: physaddr) (data: mword 32) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) paddr 4 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr 4 = true ->
  st htif_tohost_base = None ->
  runm (mem_write_value paddr 4 data Machine (Store Data) PBMT_PMA false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 4 (uint data))).
Proof.
  intros Hp Hm Hr Hal Hh. unfold mem_write_value, mem_write_value_priv_meta.
  assert (Hc: runm (checked_mem_write paddr 4 data (Store Data) PBMT_PMA Machine default_meta false false false) (st, mem)
    = Some (Ok true, (st, memwrite mem (bv_unsigned (bits_of_physaddr paddr)) 4 (uint data)))) by exact (runm_checked_mem_write4 paddr data st mem reg Hp Hm Hr Hal Hh).
  rewrite runm_bind. rewrite Hc. cbv beta iota. reflexivity.
Qed.
