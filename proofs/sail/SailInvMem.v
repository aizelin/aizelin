(** * Conservation de [InvM] par les chargements et rangements réussis

    [InvM_<X>] pour les théorèmes [equiv_<X>] des chargements (LW en modes M et U, LB, LBU, LH, LHU : variantes à hypothèse [pmpCheck]) et des
    rangements (SW en modes M et U, SB et SH en mode U, variantes [pmpCheck] et [pmp_gate]) : mêmes hypothèses plus [InvM st (mpcsrs s)],
    mêmes conclusions plus [InvM] sur l'état final.  Chargements : l'état de Sail est [sset st rd _] par le lemme [runm_execute_*] et
    l'unicité du résultat de [runm] ; rangements : l'état de Sail ne change pas ; côté spécification, [SailNoCsr] donne [mpcsrs] inchangé.
    Fichier engendré par [scripts/sail-gen-inv-mem.py].

    Axiomes : ceux des équivalences correspondantes. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailBits Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailSpecMem
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailEquivMemU2
  Aizelin.Sail.SailEquivMemUn1 Aizelin.Sail.SailEquivMemUn2 Aizelin.Sail.SailMemUserLd1 Aizelin.Sail.SailMemUserLd2
  Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailNoCsr
  Aizelin.Sail.SailInvNoncsr.
Import Defs.
Local Open Scope Z_scope.

Ltac spec_all H :=
  cbv zeta in H;
  repeat match type of H with
    | ?A -> _ => let X := fresh "X" in assert (X: A) by assumption; specialize (H X); clear X
    end.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Lemma finish_ld (i: InstructionI) (st st1: sstate) (s s1: MPrivMachine) (rd: regidx) (v: mword 32) :
    st1 = sset st (ridx rd) v -> InvM st (mpcsrs s) ->
    exec_free (Execute.execute (IInstruction i)) s = ONormal tt s1 -> InvM st1 (mpcsrs s1).
  Proof. intros H HI E. subst st1. exact (finish_I i st _ s s1 (prot_same_sset st (ridx rd) v) HI E). Qed.

  Lemma finish_st (i: InstructionI) (st: sstate) (s s1: MPrivMachine) :
    InvM st (mpcsrs s) -> exec_free (Execute.execute (IInstruction i)) s = ONormal tt s1 -> InvM st (mpcsrs s1).
  Proof. intros HI E. exact (finish_I i st st s s1 (fun r _ => eq_refl) HI E). Qed.

  Lemma va_addr_eq st (s: MPrivMachine) (imm: mword 12) (rs1: regidx) :
    rel st s -> uint (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm))
      = Zmod.unsigned (Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm))).
  Proof.
    intros Hrel. pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: add_vec (sget st (ridx rs1)) (sign_extend' 32 imm) = to_mw (Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)))).
    { rewrite G1, br_ext, br_add. reflexivity. }
    rewrite Hva, uint_to_mw. reflexivity.
  Qed.

  Lemma hp_load st (s: MPrivMachine) (va: mword 32) (addr: W) (N: Z) :
    0 < N < 2 ^ 32 -> uint va = Zmod.unsigned addr -> s.(mpmode) = Spec.Machine.User ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) N = true ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) N (Load Data) User) st = Some (None, st).
  Proof.
    intros HN Hua Hsm Hcsr Hg.
    assert (Hz: uint (zero_extend' 34 va : mword 34) = uint va).
    { unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. }
    assert (HF: exists f, run (accessFaultFromAccessType (Load Data)) st = Some (f, st)) by (eexists; reflexivity).
    destruct HF as [f HF].
    assert (Hok: PmpSpec.pmp_ok (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) Spec.Machine.User Spec.Machine.Load (uint (zero_extend' 34 va : mword 34)) N = true).
    { rewrite Hz, Hua. unfold pmp_gate, pmp_okR in Hg. rewrite Hsm in Hg. cbn [data_mode ld_access] in Hg. exact Hg. }
    exact (pmpCheck_user_of_pmp_ok st _ _ _ _ _ (zero_extend' 34 va) N (Load Data) Spec.Machine.Load f Hcsr HN ltac:(left; split; reflexivity) HF Hok).
  Qed.

  Theorem InvM_LW st mem (s: MPrivMachine) imm rs1 rd (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 4 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd false 4) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lw (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    pose proof (equiv_LW st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LW imm rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_LW_U st mem (s: MPrivMachine) imm rs1 rd (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Load Data) User) st = Some (None, st) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 4 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd false 4) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lw (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    pose proof (equiv_LW_U st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LW_U imm rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_LB_U st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 1 (Load Data) User) st = Some (None, st) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd false 1) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lb (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    pose proof (equiv_LB_U st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LOAD1_U imm false rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_LBU_U st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 1 (Load Data) User) st = Some (None, st) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd true 1) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lbu (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    pose proof (equiv_LBU_U st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LOAD1_U imm true rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_LH_U st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 2 (Load Data) User) st = Some (None, st) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd false 2) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lh (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    pose proof (equiv_LH_U st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LOAD2_U imm false rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_LHU_U st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 2 (Load Data) User) st = Some (None, st) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd true 2) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lhu (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    pose proof (equiv_LHU_U st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LOAD2_U imm true rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_SW st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 4 = true ->
    Memory.store_bytes 4 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt32 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (execute_STORE imm rs2 rs1 4) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (IInstruction (Sw (ridx rs1) (ridx rs2) (sint imm)))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros.
    pose proof (equiv_SW st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0).
    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.
  Qed.

  Theorem InvM_SW_U st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Store Data) User) st = Some (None, st) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 4 = true ->
    Memory.store_bytes 4 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt32 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (execute_STORE imm rs2 rs1 4) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (IInstruction (Sw (ridx rs1) (ridx rs2) (sint imm)))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros.
    pose proof (equiv_SW_U st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0).
    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.
  Qed.

  Theorem InvM_SW_U2 st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 4 = true ->
    Memory.store_bytes 4 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt32 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (execute_STORE imm rs2 rs1 4) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (IInstruction (Sw (ridx rs1) (ridx rs2) (sint imm)))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros.
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp end.
    pose proof (equiv_SW_U2 st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0).
    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.
  Qed.

  Theorem InvM_LW_U2 st mem (s: MPrivMachine) imm rs1 rd (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 4 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd false 4) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lw (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 4 (Load Data) User) st = Some (None, st)).
    { eapply (hp_load st s _ _ 4); [lia | exact Hvaaddr | assumption | exact Hpmp | assumption]. }
    pose proof (InvM_LW_U st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq.
  Qed.

  Theorem InvM_LB_U2 st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd false 1) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lb (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 1 (Load Data) User) st = Some (None, st)).
    { eapply (hp_load st s _ _ 1); [lia | exact Hvaaddr | assumption | exact Hpmp | assumption]. }
    pose proof (InvM_LB_U st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq.
  Qed.

  Theorem InvM_LBU_U2 st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd true 1) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lbu (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 1 (Load Data) User) st = Some (None, st)).
    { eapply (hp_load st s _ _ 1); [lia | exact Hvaaddr | assumption | exact Hpmp | assumption]. }
    pose proof (InvM_LBU_U st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq.
  Qed.

  Theorem InvM_LH_U2 st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd false 2) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lh (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 2 (Load Data) User) st = Some (None, st)).
    { eapply (hp_load st s _ _ 2); [lia | exact Hvaaddr | assumption | exact Hpmp | assumption]. }
    pose proof (InvM_LH_U st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq.
  Qed.

  Theorem InvM_LHU_U2 st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (execute_LOAD imm rs1 rd true 2) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lhu (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros.
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 2 (Load Data) User) st = Some (None, st)).
    { eapply (hp_load st s _ _ 2); [lia | exact Hvaaddr | assumption | exact Hpmp | assumption]. }
    pose proof (InvM_LHU_U st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq.
  Qed.

  Theorem InvM_SB_U st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 1 (Store Data) User) st = Some (None, st) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 1 = true ->
    Memory.store_bytes 1 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt8 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (execute_STORE imm rs2 rs1 1) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (IInstruction (Sb (ridx rs1) (ridx rs2) (sint imm)))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros.
    pose proof (equiv_SB_U st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0).
    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.
  Qed.

  Theorem InvM_SB_U2 st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 1 = true ->
    Memory.store_bytes 1 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt8 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (execute_STORE imm rs2 rs1 1) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (IInstruction (Sb (ridx rs1) (ridx rs2) (sint imm)))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros.
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp end.
    pose proof (equiv_SB_U2 st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0).
    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.
  Qed.

  Theorem InvM_SH_U st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 2 (Store Data) User) st = Some (None, st) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 2 = true ->
    Memory.store_bytes 2 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt16 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (execute_STORE imm rs2 rs1 2) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (IInstruction (Sh (ridx rs1) (ridx rs2) (sint imm)))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros.
    pose proof (equiv_SH_U st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0).
    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.
  Qed.

  Theorem InvM_SH_U2 st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 2 = true ->
    Memory.store_bytes 2 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt16 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (execute_STORE imm rs2 rs1 2) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (IInstruction (Sh (ridx rs1) (ridx rs2) (sint imm)))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros.
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp end.
    pose proof (equiv_SH_U2 st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0).
    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.
  Qed.
End T.
