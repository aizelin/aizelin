(** * Rangements : [pmaCheck] pour un rangement aligné dans une région inscriptible, [within_mmio_writable]

    [run_mag_aligned_S], [run_pmaCheck_store] : comme [SailMemPma] pour [Store Data] (région [PMA_writable]).
    [run_within_mmio_writable_none] : [within_mmio_writable] rend [false] (état inchangé) si [htif_tohost_base = None] ;
    le modèle n'a ni CLINT ni SIG, et [get_config_rvfi] est faux.

    Restrictions : [Store Data], [PBMT_PMA], [res_or_con = false], accès aligné, région inscriptible.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemPma.
Import Defs.
Local Open Scope Z_scope.

Lemma run_mag_aligned_S (pma: PMA) (paddr: physaddr) (width: Z) (st: sstate) :
  is_aligned_paddr paddr width = true ->
  run (mag_pma_check pma (Store Data) paddr width) st = Some (Ok (CannotSplit, 0), st).
Proof.
  intros Hal. unfold mag_pma_check. rsteps.
  rewrite Hal. unfold is_mag_applicable_access. cbv iota. rsteps. cbv [orb]. cbv iota. rsteps. reflexivity.
Qed.

Lemma run_pmaCheck_store (paddr: physaddr) (width: Z) (st: sstate) (reg: PMA_Region) :
  matching_pma_region (st pma_regions) paddr width = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
  is_aligned_paddr paddr width = true ->
  run (pmaCheck paddr width (Store Data) PBMT_PMA false) st =
  Some (Ok {| Phys_Mem_Access_Info_splittable := CannotSplit; Phys_Mem_Access_Info_granule_size_exp := 0 |}, st).
Proof.
  intros Hm Hr Hal. rewrite run_runG. unfold pmaCheck, catch_early_return. apply runG_try_catch.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (read_reg pma_regions) st (st pma_regions) st eq_refl). cbv beta iota.
  rewrite Hm. destruct reg as [attrs sz inc base]. cbn [PMA_Region_attributes] in Hr. cbv iota.
  rewrite runG_bind. rewrite runG_retR. cbv beta iota. unfold override_PMA. cbv iota.
  rewrite runG_bind. unfold assert_exp'. ifc.
  rewrite liftR_ret_bind_p. cbv beta iota.
  rewrite runG_retR. cbv beta iota. rewrite Hr. ifc.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (mag_pma_check inc (Store Data) paddr width) st (Ok (CannotSplit, 0)) st (run_mag_aligned_S inc paddr width st Hal)). cbv beta iota.
  apply runG_retR.
Qed.

Lemma run_within_mmio_writable_none (addr: physaddr) (width: Z) (st: sstate) :
  st htif_tohost_base = None ->
  run (within_mmio_writable addr width) st = Some (false, st).
Proof.
  intros Hn. destruct addr as [a]. unfold within_mmio_writable, within_clint, within_sig, within_htif_readable, within_htif_writable.
  assert (E1: plat_have_clint = false) by reflexivity. assert (E2: plat_have_sig = false) by reflexivity.
  unfold or_boolM, and_boolM. rewrite E1, E2. cbv [negb not]. cbv iota.
  assert (E3: get_config_rvfi tt = false) by reflexivity. rewrite E3. cbv iota. rsteps.
  rewrite Hn. cbv iota. rsteps. reflexivity.
Qed.
