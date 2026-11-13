From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemRam2.
Import Defs.
Local Open Scope Z_scope.

(** * Chargements : [checked_mem_read] pour une lecture alignée de deux octets

    [runm_checked_mem_read2] : comme [SailMemChecked.runm_checked_mem_read4] (même énoncé, largeur 2) : dans [runm],
    [checked_mem_read (Load Data) PBMT_PMA Machine paddr 2 false false false false] réussit, rend
    [Ok (autocast data, default_meta)] et laisse l'état inchangé, avec [uint data] = mot little-endian des octets de la
    mémoire à [paddr] ([memval_nat]).  Hypothèses : seize [pmpcfg] à A = OFF, région PMA lisible, adresse alignée sur la
    largeur, [htif_tohost_base = None].  Les lemmes d'aide sont ceux de [SailMemChecked] pour cette largeur (suffixe
    [_2]).

    Axiomes : ceux de [SailMemPmp], [SailMemPma] et [SailMemRead] (aucun axiome logique). *)

Lemma run_cpwpp_load_2 (paddr: physaddr) (st: sstate) (reg: PMA_Region) :
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr paddr 2 = true ->
  run (check_pma_with_pmp_priority (Load Data) PBMT_PMA Machine paddr 2 false) st =
  Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit; Phys_Mem_Access_Info_granule_size_exp := 0 |}, st).
Proof.
  intros Hm Hr Hal. unfold check_pma_with_pmp_priority. rewrite run_bind.
  rewrite (run_pmaCheck_load paddr 2 st reg Hm Hr Hal). cbv beta iota. apply run_ret.
Qed.

Lemma run_split_cannot_2 (paddr: physaddr) (st: sstate) (g: Z) :
  run (split_misaligned paddr 2 g CannotSplit) st = Some ((1, 2), st).
Proof. destruct paddr as [a]. unfold split_misaligned. reflexivity. Qed.

Lemma run_rk_plain_2 (st: sstate) : run (read_kind_of_flags false false false) st = Some (Read_plain, st).
Proof. reflexivity. Qed.

Lemma runm_retR_2 {E R A} (a: A) ms : runm (returnR R a : monadR R E A) ms = Some (a, ms).
Proof. reflexivity. Qed.

Lemma av0_2 {n} (x: mword n) : add_vec_int x (0*2) = x.
Proof.
  unfold add_vec_int, add_vec, word_binop, mword_of_int.
  change (0*2) with 0. cbn.
  unfold MachineWord.MachineWord.add, MachineWord.MachineWord.Z_to_word.
  apply bv_eq. rewrite bv_add_unsigned. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. rewrite Zmod_0_l. rewrite Z.add_0_r. cbn.
  change (MachineWord.MachineWord.Z_idx n) with (Z.to_N n).
  pose proof (bv_unsigned_in_range (Z.to_N n) x) as R. unfold bv_modulus in R.
  apply Z.mod_small. exact R.
Qed.

Lemma run_assert_t_2 s (st: sstate) : run (assert_exp' true s) st = Some (eq_refl, st).
Proof. reflexivity. Qed.

Lemma run_to_runm_liftR_2 {R A} {m: monad exception A} {st st0: sstate} {a: A} {mem: pmem} :
  run m st = Some (a, st0) -> runm (liftR m : monadR R exception A) (st, mem) = Some (a, (st0, mem)).
Proof. intros H. apply runm_liftR. apply run_to_runm. exact H. Qed.

Lemma runm_checked_mem_read2 (paddr: physaddr) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) paddr 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr paddr 2 = true ->
  st htif_tohost_base = None ->
  exists data: mword (8 * 1 * 2), uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 2 /\ runm (checked_mem_read (Load Data) PBMT_PMA Machine paddr 2 false false false false) (st, mem)
      = Some (Ok (autocast data, default_meta), (st, mem)).
Proof.
  intros Hp Hm Hr Hal Hh. unfold checked_mem_read, catch_early_return.
  lazymatch goal with |- exists _, _ /\ runm (try_catch ?m _) ?ms = _ =>
    assert (HH: exists data: mword (8 * 1 * 2), uint data = memval_nat mem (bv_unsigned (bits_of_physaddr paddr)) 2 /\ runm m ms = Some (Ok (autocast data, default_meta), ms)) end.
  2: { destruct HH as [data [Hd HH]]. exists data. split; [exact Hd|]. apply runm_try_catch. exact HH. }
  rewrite runm_bind. rewrite (runm_liftR (R := _) _ _ _ _ (run_to_runm _ _ _ _ mem (run_cpwpp_load_2 paddr st reg Hm Hr Hal))). cbv beta iota.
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
    rewrite runm_bind. rewrite (run_to_runm_liftR_2 (mem := mem) (run_pmpCheck_off _ _ _ st Hp)). cbv beta iota.
    unfold bind0. rewrite !runm_bind. rewrite runm_retR_2. cbv beta iota.
    rewrite (run_to_runm_liftR_2 (mem := mem) (run_within_mmio_readable_none _ 2 st Hh)). cbv beta iota.
    destruct paddr as [a]. cbn [bits_of_physaddr].
    destruct (runm_read_ram2_uint a (st, mem)) as [v [Hv Hu]].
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
