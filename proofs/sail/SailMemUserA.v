(** * Mode U sans MMU : [translateAddr], [is_vmem_active], [transform_effective_address]

    Généralisation à User des lemmes en privilège Machine de [SailMemTrans], [SailMemTransS] et [SailMemAccess], par
    [SailMemUser.run_satp_mode_any] (le modèle compilé n'a pas l'extension S, [satp_mode] rend toujours [Bare]).
    [run_is_vmem_active_P] et [run_transform_P] valent pour tout privilège non virtuel ; les autres sont énoncés pour User.

    Axiomes : les énoncés citant [translateAddr] mentionnent [rv32d.plat_term_write] (liste [axiomes-modele.txt]) sans que
    la preuve s'en serve ; les autres lemmes sont clos. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailMemPmp Aizelin.Sail.SailRegTac
  Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemAccess.
Import Defs.
Local Open Scope Z_scope.

Lemma run_is_vmem_active_P (p: Privilege) (st: sstate) :
  (generic_eq p VirtualSupervisor || generic_eq p VirtualUser) = false ->
  run (is_vmem_active p) st = Some (false, st).
Proof.
  intros Hv. unfold is_vmem_active. cbv [privLevel_is_virtual]. cbv iota. rewrite Hv. cbv iota.
  rewrite run_bind, run_satp_mode_any. cbv beta iota.
  assert (E2: generic_neq Bare Bare = false) by reflexivity. rewrite E2. apply run_ret.
Qed.

Lemma run_transform_P (p: Privilege) (st: sstate) (v: virtaddr) :
  (generic_eq p VirtualSupervisor || generic_eq p VirtualUser) = false ->
  run (transform_effective_address v {| AccessInfo_eff_privilege := p; AccessInfo_pmlen := 0; AccessInfo_as_guest := false |}) st = Some (v, st).
Proof.
  intros Hv. unfold transform_effective_address. cbn [AccessInfo_eff_privilege AccessInfo_pmlen].
  rewrite Hv. cbv iota. rewrite run_bind, run_satp_mode_any. cbv beta iota.
  assert (E2: generic_eq Bare Bare = true) by reflexivity. rewrite E2. cbv iota.
  destruct v as [w]. rewrite pmpa0. apply run_ret.
Qed.

Lemma run_svukte_U (st: sstate) (acc: MemoryAccessType mem_payload) :
  run (is_svukte_qualified acc User Bare) st = Some (false, st).
Proof.
  unfold is_svukte_qualified, and_boolM. rsteps.
  try ifc. rsteps. try ifc.
  destruct (run_senvcfg_ok st) as [v Hv]. rewrite Hv. rsteps.
  assert (E: generic_neq Bare Bare = false) by reflexivity. rewrite E. reflexivity.
Qed.

Lemma run_tvs_U gva (st: sstate) :
  run (translate_vs_stage gva (Load Data) User) st = Some (Ok (zero_extend' 34 (bits_of_virtaddr gva), PBMT_PMA, init_ext_ptw), st).
Proof. reflexivity. Qed.

Lemma run_tvs_US gva (st: sstate) :
  run (translate_vs_stage gva (Store Data) User) st = Some (Ok (zero_extend' 34 (bits_of_virtaddr gva), PBMT_PMA, init_ext_ptw), st).
Proof. reflexivity. Qed.

Lemma run_translateAddr_U gva (st: sstate) :
  run (translateAddr gva (Load Data) User) st = Some (Ok (Physaddr (zero_extend' 34 (bits_of_virtaddr gva)), PBMT_PMA, init_ext_ptw), st).
Proof.
  rewrite run_runG. unfold translateAddr, catch_early_return. apply runG_try_catch.
  cbv zeta. ifc. rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (satp_mode User) st Bare st (run_satp_mode_any User st)). cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (is_shadow_stack_access (Load Data)) st false st eq_refl). cbv beta iota.
  unfold bind0, and_boolM. rewrite runG_bind. rewrite runG_bind. rewrite runG_retR. cbv beta iota.
  rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (is_svukte_qualified (Load Data) User Bare) st false st (run_svukte_U st _)). cbv beta iota.
  rewrite runG_ret. cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (translate_vs_stage gva (Load Data) User) st _ st (run_tvs_U gva st)). cbv beta iota.
  ifc. apply runG_retR.
Qed.

Lemma run_translateAddr_US gva (st: sstate) :
  run (translateAddr gva (Store Data) User) st = Some (Ok (Physaddr (zero_extend' 34 (bits_of_virtaddr gva)), PBMT_PMA, init_ext_ptw), st).
Proof.
  rewrite run_runG. unfold translateAddr, catch_early_return. apply runG_try_catch.
  cbv zeta. ifc. rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (satp_mode User) st Bare st (run_satp_mode_any User st)). cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (is_shadow_stack_access (Store Data)) st false st eq_refl). cbv beta iota.
  unfold bind0, and_boolM. rewrite runG_bind. rewrite runG_bind. rewrite runG_retR. cbv beta iota.
  rewrite runG_bind.
  rewrite (@runG_liftR_run _ _ (is_svukte_qualified (Store Data) User Bare) st false st (run_svukte_U st _)). cbv beta iota.
  rewrite runG_ret. cbv beta iota.
  rewrite runG_bind. rewrite (@runG_liftR_run _ _ (translate_vs_stage gva (Store Data) User) st _ st (run_tvs_US gva st)). cbv beta iota.
  ifc. apply runG_retR.
Qed.

Lemma run_default_access_info_U (st: sstate) :
  st cur_privilege = User ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  run (default_access_info (Load Data)) st =
  Some ({| AccessInfo_eff_privilege := User; AccessInfo_pmlen := 0; AccessInfo_as_guest := false |}, st).
Proof.
  intros Hc Hp. unfold default_access_info.
  rsteps. unfold effectivePrivilege. cbv [is_implicit_access]. cbv iota.
  cbv [negb not andb]. cbv iota. rewrite Hp. cbv iota.
  rewrite Hc. rsteps. unfold get_pmlen, is_pmm_applicable. cbv iota. rsteps.
  change (xlen =? 64) with false. repeat rewrite Bool.andb_false_r. cbv iota. reflexivity.
Qed.
