(** * Décodage puis exécution des accès mémoire en mode U (engendré par scripts/sail-gen-full-mem-u.py)

    [full_X_U] et [full_X_U2] pour les huit accès mémoire (LB, LH, LW, LBU, LHU, SB, SH, SW) : comme [SailFullMem.full_X], avec
    les hypothèses de [equiv_X_U] (privilège courant User, mode de la machine de la spécification User, [MPRV] = 0, pas de MMU,
    [pmpCheck] de Sail accepte l'accès) ou de [equiv_X_U2] ([pmp_csr_rel] à la place de l'hypothèse sur [pmpCheck]).
    Restrictions : celles du §4 quinquies du cadrage ; ni refus, ni [MPRV] = 1, ni accès mal aligné.

    Axiomes : ceux de [SailFullMem]. *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform processor.SpecExec.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec Aizelin.Sail.SailArith
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas Aizelin.Sail.SailDecodeBridge
  Aizelin.Sail.SailDecodeZMem Aizelin.Sail.SailRegs Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess
  Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailMemLoad1 Aizelin.Sail.SailMemLoad2
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailEquivLoad1 Aizelin.Sail.SailEquivLoad2 Aizelin.Sail.SailEquivStore1 Aizelin.Sail.SailEquivStore2
  Aizelin.Sail.SailDec_LW Aizelin.Sail.SailDec_LB Aizelin.Sail.SailDec_LH Aizelin.Sail.SailDec_LBU Aizelin.Sail.SailDec_LHU
  Aizelin.Sail.SailDec_SW Aizelin.Sail.SailDec_SB Aizelin.Sail.SailDec_SH Aizelin.Sail.SailFullMem
  Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailEquivMemU2 Aizelin.Sail.SailEquivMemUn1 Aizelin.Sail.SailEquivMemUn2 Aizelin.Sail.SailPmpRel2.
Import Defs.
Local Open Scope Z_scope.

Section Full.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Theorem full_LB_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x3 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LB w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LB_U st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LB (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LH_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x1003 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LH w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LH_U st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LH (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LW_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x2003 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LW w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LW_U st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LW (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LBU_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x4003 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LBU w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LBU_U st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LBU (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LHU_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x5003 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LHU w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LHU_U st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LHU (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_SB_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
    let imm := concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7) in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rs2 := Regidx (subrange_vec_dec w 24 20) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x23 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SB w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (equiv_SB_U st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (mem' & s' & R & E & Rel & M).
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_SB (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem full_SH_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
    let imm := concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7) in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rs2 := Regidx (subrange_vec_dec w 24 20) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x1023 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SH w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (equiv_SH_U st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (mem' & s' & R & E & Rel & M).
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_SH (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem full_SW_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
    let imm := concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7) in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rs2 := Regidx (subrange_vec_dec w 24 20) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x2023 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SW w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (equiv_SW_U st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (mem' & s' & R & E & Rel & M).
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_SW (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem full_LB_U2 (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x3 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LB w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LB_U2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LB (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LH_U2 (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x1003 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LH w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LH_U2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LH (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LW_U2 (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x2003 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 4 = Some z ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LW w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LW_U2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LW (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LBU_U2 (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x4003 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LBU w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LBU_U2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LBU (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LHU_U2 (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x5003 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LHU w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LHU_U2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LHU (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_SB_U2 (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
    let imm := concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7) in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rs2 := Regidx (subrange_vec_dec w 24 20) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x23 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 1 = true ->
    Memory.store_bytes 1 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt8 (sgetr s (ridx rs2))) = Some m2 ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SB w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (equiv_SB_U2 st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (mem' & s' & R & E & Rel & M).
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_SB (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem full_SH_U2 (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
    let imm := concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7) in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rs2 := Regidx (subrange_vec_dec w 24 20) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x1023 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 2 = true ->
    Memory.store_bytes 2 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt16 (sgetr s (ridx rs2))) = Some m2 ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SH w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (equiv_SH_U2 st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (mem' & s' & R & E & Rel & M).
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_SH (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem full_SW_U2 (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
    let imm := concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7) in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rs2 := Regidx (subrange_vec_dec w 24 20) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x2023 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 4 = true ->
    Memory.store_bytes 4 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt32 (sgetr s (ridx rs2))) = Some m2 ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SW w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (equiv_SW_U2 st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (mem' & s' & R & E & Rel & M).
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_SW (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.
End Full.
