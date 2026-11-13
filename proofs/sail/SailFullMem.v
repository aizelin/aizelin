(** * Décodage puis exécution des accès mémoire : modèle Sail et spécification (engendré par scripts/sail-gen-full-mem.py)

    Pour chacun des huit accès mémoire de RV32I (LB, LH, LW, LBU, LHU, SB, SH, SW) et tout mot [w] dont les bits fixes
    valent ceux de l'instruction : [encdec_backwards] puis [execute] du modèle Sail (dans [runm]) et [decode RV32IM] puis
    [exec_free] de la spécification réussissent, avec des états finaux en relation ([rel]) et des mémoires en relation
    ([mrel]).  Les hypothèses sont exactement celles des [equiv_*] correspondants (mode M, [MPRV] = 0, seize [pmpcfg] à
    A = OFF, adresse alignée sur la largeur, région PMA lisible ou inscriptible, [htif_tohost_base = None], [pmp_gate]
    accepté, [load_Z] ou [store_bytes] défini côté spécification) ; ni mode U, ni PMP active, ni accès mal aligné.
    [rel] ne relie pas les CSR : la PMP de Sail et [pmp_gate] sont deux hypothèses indépendantes.

    Axiomes : [functional_extensionality_dep] et des fonctions du modèle ([rv32d.*], liste [axiomes-modele.txt]). *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec Aizelin.Sail.SailArith
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas Aizelin.Sail.SailDecodeBridge
  Aizelin.Sail.SailDecodeZMem Aizelin.Sail.SailRegs Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess
  Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailMemLoad1 Aizelin.Sail.SailMemLoad2
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailEquivLoad1 Aizelin.Sail.SailEquivLoad2 Aizelin.Sail.SailEquivStore1 Aizelin.Sail.SailEquivStore2
  Aizelin.Sail.SailDec_LW Aizelin.Sail.SailDec_LB Aizelin.Sail.SailDec_LH Aizelin.Sail.SailDec_LBU Aizelin.Sail.SailDec_LHU
  Aizelin.Sail.SailDec_SW Aizelin.Sail.SailDec_SB Aizelin.Sail.SailDec_SH.
Import Defs.
Local Open Scope Z_scope.

Lemma execute_LOAD_dispatch imm rs1 rd u w : execute (LOAD (imm, rs1, rd, u, w)) = execute_LOAD imm rs1 rd u w.
Proof. reflexivity. Qed.

Lemma execute_STORE_dispatch imm rs2 rs1 w : execute (STORE (imm, rs2, rs1, w)) = execute_STORE imm rs2 rs1 w.
Proof. reflexivity. Qed.

Lemma sint_st12 (w: mword 32) : sint (concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7)) =
  signExtend 12 (Z.lor (Z.shiftl (bitSlice (uint w) 25 32) 5) (bitSlice (uint w) 7 12)).
Proof.
  rewrite (sint_smod (concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7))) by lia.
  rewrite uint_concat by lia. rewrite !uint_slice by lia. unfold signExtend. reflexivity.
Qed.

Section Full.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Theorem full_LB (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x3 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LB w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LB st mem s imm rs1 rd reg z Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LB (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LH (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x1003 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LH w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LH st mem s imm rs1 rd reg z Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LH (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LW (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x2003 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 4 = Some z ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LW w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LW st mem s imm rs1 rd reg z Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LW (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LBU (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x4003 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LBU w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LBU st mem s imm rs1 rd reg z Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LBU (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_LHU (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x5003 -> rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LHU w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (equiv_LHU st mem s imm rs1 rd reg z Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (st' & s' & R & E & Rel & M).
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_LHU (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem full_SB (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
    let imm := concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7) in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rs2 := Regidx (subrange_vec_dec w 24 20) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x23 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 1 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 1 = true ->
    Memory.store_bytes 1 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt8 (sgetr s (ridx rs2))) = Some m2 ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SB w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (equiv_SB st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (mem' & s' & R & E & Rel & M).
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_SB (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem full_SH (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
    let imm := concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7) in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rs2 := Regidx (subrange_vec_dec w 24 20) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x1023 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 2 = true ->
    Memory.store_bytes 2 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt16 (sgetr s (ridx rs2))) = Some m2 ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SH w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (equiv_SH st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (mem' & s' & R & E & Rel & M).
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_SH (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem full_SW (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
    let imm := concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7) in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rs2 := Regidx (subrange_vec_dec w 24 20) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x2023 -> rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 4 = true ->
    Memory.store_bytes 4 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt32 (sgetr s (ridx rs2))) = Some m2 ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SW w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (equiv_SW st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl) as (mem' & s' & R & E & Rel & M).
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].
    rewrite (rdec_SW (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

End Full.
