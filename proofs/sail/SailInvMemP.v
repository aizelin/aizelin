(** * Conservation de [InvM] par LW et SW en mode M sous une PMP qui accepte l'accès (fichier engendré)

    [InvM_LW_P] et [InvM_SW_P] : [equiv_LW_P] et [equiv_SW_P] (SailEquivMemP) plus [InvM st (mpcsrs s)] et [InvM] sur l'état final.
    [InvM_LW_P2] et [InvM_SW_P2] : l'hypothèse [pmpCheck … Machine = Some (None, st)] est remplacée par [pmp_hi_off st] : [InvM] donne [pmp_csr_rel]
    ([inv_pmp]) et l'absence d'entrée verrouillée ([unlocked4_of_rel]), puis [SailPmpAllowM.pmpCheck_machine_aligned] pour un accès aligné.
    Fichier engendré par [scripts/sail-gen-inv-mem-p.py].

    Axiomes : ceux de [equiv_LW_P] et [equiv_SW_P]. *)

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
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemMachL4 Aizelin.Sail.SailMemMachW4 Aizelin.Sail.SailEquivMemP
  Aizelin.Sail.SailMemMachLd1 Aizelin.Sail.SailMemMachSt1 Aizelin.Sail.SailMemMachLd2 Aizelin.Sail.SailMemMachSt2 Aizelin.Sail.SailEquivMemPn1 Aizelin.Sail.SailEquivMemPn2
  Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailPmpAllowM Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs
  Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailNoCsr Aizelin.Sail.SailInvNoncsr Aizelin.Sail.SailInvMem.
Import Defs.
Local Open Scope Z_scope.

Ltac spec_all H :=
  cbv zeta in H;
  repeat match type of H with
    | ?A -> _ => let X := fresh "X" in assert (X: A) by assumption; specialize (H X); clear X
    end.

Lemma hp_M st (a: mword 34) (N: Z) (access: MemoryAccessType mem_payload) (at_: riscv.Spec.Machine.AccessType) (cfg0 a0 a1 a2 a3: Z) :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (forall i, 0 <= i < 4 -> pmpLocked (vec_access_dec (st pmpcfg_n) i) = false) -> pmp_hi_off st ->
  (N = 1 \/ N = 2 \/ N = 4) -> uint a mod N = 0 -> acc3 access ->
  run (pmpCheck (Physaddr a) N access Machine) st = Some (None, st).
Proof.
  intros R Hun Hhi HN Hm Hacc.
  assert (HF: exists f, run (accessFaultFromAccessType access) st = Some (f, st)) by (destruct Hacc as [-> | [-> | ->]]; eexists; reflexivity).
  destruct HF as [f HF].
  exact (pmpCheck_machine_aligned st cfg0 a0 a1 a2 a3 a N access at_ f R Hun Hhi HN Hm Hacc HF).
Qed.

Lemma uint_zext34 (va: mword 32) : uint (zero_extend' 34 va : mword 34) = uint va.
Proof. unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. Qed.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Theorem InvM_LW_P st mem (s: MPrivMachine) imm rs1 rd (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Load Data) Machine) st = Some (None, st) ->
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
    pose proof (equiv_LW_P st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LW_P imm rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_SW_P st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Store Data) Machine) st = Some (None, st) ->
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
    pose proof (equiv_SW_P st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0).
    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.
  Qed.

  Theorem InvM_LW_P2 st mem (s: MPrivMachine) imm rs1 rd (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    pmp_hi_off st ->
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
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp; pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 4 (Load Data) Machine) st = Some (None, st)).
    { refine (hp_M st _ 4 (Load Data) Spec.Machine.Load _ _ _ _ _ Hpmp Hun _ ltac:(lia) _ ltac:(left; reflexivity)); [assumption | rewrite uint_zext34; first [assumption | apply Z.mod_1_r]]. }
    pose proof (InvM_LW_P st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq.
  Qed.

  Theorem InvM_SW_P2 st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    pmp_hi_off st ->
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
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp; pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 4 (Store Data) Machine) st = Some (None, st)).
    { refine (hp_M st _ 4 (Store Data) Spec.Machine.Store _ _ _ _ _ Hpmp Hun _ ltac:(lia) _ ltac:(right; left; reflexivity)); [assumption | rewrite uint_zext34; first [assumption | apply Z.mod_1_r]]. }
    pose proof (InvM_SW_P st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0 & HIn).
    exists mm, s1. exact (conj R (conj E (conj Hr (conj Hm0 HIn)))).
  Qed.

  Theorem InvM_LB_P st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 1 (Load Data) Machine) st = Some (None, st) ->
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
    pose proof (equiv_LB_P st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LOAD1_P imm false rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_LBU_P st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 1 (Load Data) Machine) st = Some (None, st) ->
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
    pose proof (equiv_LBU_P st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LOAD1_P imm true rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_LH_P st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 2 (Load Data) Machine) st = Some (None, st) ->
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
    pose proof (equiv_LH_P st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LOAD2_P imm false rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_LHU_P st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 2 (Load Data) Machine) st = Some (None, st) ->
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
    pose proof (equiv_LHU_P st mem s imm rs1 rd reg z) as Heq. spec_all Heq.
    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).
    pose proof R as R0.
    pose proof (runm_execute_LOAD2_P imm true rs1 rd st mem reg) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2).
    rewrite R2 in R. injection R as Hst.
    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.
  Qed.

  Theorem InvM_SB_P st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 1 (Store Data) Machine) st = Some (None, st) ->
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
    pose proof (equiv_SB_P st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0).
    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.
  Qed.

  Theorem InvM_SH_P st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) 2 (Store Data) Machine) st = Some (None, st) ->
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
    pose proof (equiv_SH_P st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0).
    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).
    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.
  Qed.

  Theorem InvM_LB_P2 st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    pmp_hi_off st ->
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
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp; pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 1 (Load Data) Machine) st = Some (None, st)).
    { refine (hp_M st _ 1 (Load Data) Spec.Machine.Load _ _ _ _ _ Hpmp Hun _ ltac:(lia) _ ltac:(left; reflexivity)); [assumption | rewrite uint_zext34; first [assumption | apply Z.mod_1_r]]. }
    pose proof (InvM_LB_P st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq.
  Qed.

  Theorem InvM_LBU_P2 st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    pmp_hi_off st ->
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
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp; pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 1 (Load Data) Machine) st = Some (None, st)).
    { refine (hp_M st _ 1 (Load Data) Spec.Machine.Load _ _ _ _ _ Hpmp Hun _ ltac:(lia) _ ltac:(left; reflexivity)); [assumption | rewrite uint_zext34; first [assumption | apply Z.mod_1_r]]. }
    pose proof (InvM_LBU_P st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq.
  Qed.

  Theorem InvM_LH_P2 st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    pmp_hi_off st ->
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
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp; pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 2 (Load Data) Machine) st = Some (None, st)).
    { refine (hp_M st _ 2 (Load Data) Spec.Machine.Load _ _ _ _ _ Hpmp Hun _ ltac:(lia) _ ltac:(left; reflexivity)); [assumption | rewrite uint_zext34; first [assumption | apply Z.mod_1_r]]. }
    pose proof (InvM_LH_P st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq.
  Qed.

  Theorem InvM_LHU_P2 st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    pmp_hi_off st ->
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
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp; pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 2 (Load Data) Machine) st = Some (None, st)).
    { refine (hp_M st _ 2 (Load Data) Spec.Machine.Load _ _ _ _ _ Hpmp Hun _ ltac:(lia) _ ltac:(left; reflexivity)); [assumption | rewrite uint_zext34; first [assumption | apply Z.mod_1_r]]. }
    pose proof (InvM_LHU_P st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq.
  Qed.

  Theorem InvM_SB_P2 st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    pmp_hi_off st ->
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
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp; pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 1 (Store Data) Machine) st = Some (None, st)).
    { refine (hp_M st _ 1 (Store Data) Spec.Machine.Store _ _ _ _ _ Hpmp Hun _ ltac:(lia) _ ltac:(right; left; reflexivity)); [assumption | rewrite uint_zext34; first [assumption | apply Z.mod_1_r]]. }
    pose proof (InvM_SB_P st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0 & HIn).
    exists mm, s1. exact (conj R (conj E (conj Hr (conj Hm0 HIn)))).
  Qed.

  Theorem InvM_SH_P2 st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    pmp_hi_off st ->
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
    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp; pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun end.
    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) 2 (Store Data) Machine) st = Some (None, st)).
    { refine (hp_M st _ 2 (Store Data) Spec.Machine.Store _ _ _ _ _ Hpmp Hun _ ltac:(lia) _ ltac:(right; left; reflexivity)); [assumption | rewrite uint_zext34; first [assumption | apply Z.mod_1_r]]. }
    pose proof (InvM_SH_P st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq.
    destruct Heq as (mm & s1 & R & E & Hr & Hm0 & HIn).
    exists mm, s1. exact (conj R (conj E (conj Hr (conj Hm0 HIn)))).
  Qed.
End T.
