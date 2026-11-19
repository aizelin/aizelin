(** * Décodage puis exécution des huit accès mémoire : [InvM] conservé (engendré par scripts/sail-gen-decexec.py D)

    [InvM_decexec_<I>_M] (mode Machine, PMP quelconque : [pmp_hi_off st] et non plus [pmpCheck]) et [InvM_decexec_<I>_U] (mode User) pour LW, LB, LH, LBU, LHU, SW, SB, SH :
    pour tout mot [w] dont les bits fixes sont ceux de l'instruction, [encdec_backwards] puis [execute] du modèle Sail et [decode RV32IM] puis [exec_free] de la spécification
    réussissent, les états finaux sont en relation, la mémoire de la spécification est celle des théorèmes d'accès ([getMem] pour un chargement, [mrel] pour un rangement)
    et [InvM] est conservé.  Hypothèses explicites, celles de [full_<I>_P] / [full_<I>_U2] à ceci près que [pmpCheck] est remplacé par [pmp_hi_off st] (mode M) et que
    [pmp_csr_rel] est supprimée (mode U : elle vient d'[InvM]) : adresse alignée, [MPRV] = 0, [pmp_gate] côté spécification, région PMA lisible ou inscriptible,
    [is_aligned_paddr], [st htif_tohost_base = None], [mrel], [load_Z] ou [store_bytes], privilège et mode.  Un accès refusé ou non aligné n'est pas couvert.

    Ce n'est pas un pas complet : ni fetch, ni avance du PC et retrait, ni entrée en trap ne sont dans l'énoncé.  Il n'y a pas de théorème de famille : les hypothèses
    dépendent de l'instruction (largeur, lecture ou écriture).

    [fam_mem_spec] : tout mot de [fam_mem] est décodé par la spécification en un accès mémoire.  [wit_mem_<I>] : un mot concret de la famille décodé en l'instruction attendue.
    Réciproque non démontrée.

    Axiomes : ceux de [SailInvMemP], [SailInvMem] et des [full_<I>]. *)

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
  Aizelin.Sail.SailEquivMemP Aizelin.Sail.SailEquivMemPn1 Aizelin.Sail.SailEquivMemPn2
  Aizelin.Sail.SailFullMemP Aizelin.Sail.SailFullMemU Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailInvMem Aizelin.Sail.SailInvMemP Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs.
Import Defs.
Local Open Scope Z_scope.

Section D.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Theorem InvM_decexec_LW_M (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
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
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 4 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LW w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (InvM_LW_P2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI) as (st' & s' & R & E & Rel & M & HI').
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_LW (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem InvM_decexec_LB_M (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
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
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LB w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (InvM_LB_P2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI) as (st' & s' & R & E & Rel & M & HI').
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_LB (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem InvM_decexec_LH_M (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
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
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LH w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (InvM_LH_P2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI) as (st' & s' & R & E & Rel & M & HI').
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_LH (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem InvM_decexec_LBU_M (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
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
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LBU w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (InvM_LBU_P2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI) as (st' & s' & R & E & Rel & M & HI').
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_LBU (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem InvM_decexec_LHU_M (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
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
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LHU w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (InvM_LHU_P2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI) as (st' & s' & R & E & Rel & M & HI').
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_LHU (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem InvM_decexec_SW_M (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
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
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 4 = true ->
    Memory.store_bytes 4 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt32 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SW w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (InvM_SW_P2 st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI) as (mem' & s' & R & E & Rel & M & HI').
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_SW (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem InvM_decexec_SB_M (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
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
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 1 = true ->
    Memory.store_bytes 1 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt8 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SB w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (InvM_SB_P2 st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI) as (mem' & s' & R & E & Rel & M & HI').
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_SB (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem InvM_decexec_SH_M (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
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
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 2 = true ->
    Memory.store_bytes 2 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt16 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SH w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (InvM_SH_P2 st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl HI) as (mem' & s' & R & E & Rel & M & HI').
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_SH (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem InvM_decexec_LW_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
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
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 4 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LW w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (InvM_LW_U2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI) as (st' & s' & R & E & Rel & M & HI').
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_LW (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem InvM_decexec_LB_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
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
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LB w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (InvM_LB_U2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI) as (st' & s' & R & E & Rel & M & HI').
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_LB (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem InvM_decexec_LH_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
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
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LH w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (InvM_LH_U2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI) as (st' & s' & R & E & Rel & M & HI').
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_LH (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem InvM_decexec_LBU_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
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
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 1 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LBU w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (InvM_LBU_U2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI) as (st' & s' & R & E & Rel & M & HI').
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_LBU (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem InvM_decexec_LHU_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (z: Z) :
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
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    InvM st (mpcsrs s) ->
    exists st' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine) /\ InvM st' (mpcsrs s').
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LHU w st Hk)). cbv iota beta.
    rewrite execute_LOAD_dispatch.
    destruct (InvM_LHU_U2 st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI) as (st' & s' & R & E & Rel & M & HI').
    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_LHU (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.
  Qed.

  Theorem InvM_decexec_SW_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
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
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 4 = true ->
    Memory.store_bytes 4 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt32 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SW w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (InvM_SW_U2 st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI) as (mem' & s' & R & E & Rel & M & HI').
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_SW (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem InvM_decexec_SB_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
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
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 1 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 1 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 1 = true ->
    Memory.store_bytes 1 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt8 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SB w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (InvM_SB_U2 st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI) as (mem' & s' & R & E & Rel & M & HI').
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_SB (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

  Theorem InvM_decexec_SH_U (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) (m2: Mem) :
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
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 2 = true ->
    Memory.store_bytes 2 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt16 (sgetr s (ridx rs2))) = Some m2 ->
    InvM st (mpcsrs s) ->
    exists mem' s', runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)) /\ InvM st (mpcsrs s').
  Proof.
    intros imm rs1 rs2 off va addr Hk Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI.
    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_SH w st Hk)). cbv iota beta.
    rewrite execute_STORE_dispatch.
    destruct (InvM_SH_U2 st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hsm Hmp Hal Hm Hr Hpal Hh Hg Hl HI) as (mem' & s' & R & E & Rel & M & HI').
    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|split; [exact M|exact HI']]].
    rewrite (rdec_SH (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.
  Qed.

End D.


Definition fam_mem (w: mword 32) : Prop :=
  known w 0x707F 0x2003 \/
  known w 0x707F 0x3 \/
  known w 0x707F 0x1003 \/
  known w 0x707F 0x4003 \/
  known w 0x707F 0x5003 \/
  known w 0x707F 0x2023 \/
  known w 0x707F 0x23 \/
  known w 0x707F 0x1023.


Definition spec_mem_inst (i: Instruction) : Prop :=
  match i with IInstruction (Lw _ _ _) | IInstruction (Lb _ _ _) | IInstruction (Lh _ _ _) | IInstruction (Lbu _ _ _) | IInstruction (Lhu _ _ _)
             | IInstruction (Sw _ _ _) | IInstruction (Sb _ _ _) | IInstruction (Sh _ _ _) => True | _ => False end.

Lemma fam_mem_spec (w: mword 32) : fam_mem w -> spec_mem_inst (decode RV32IM (uint w)).
Proof.
  intros Hw. unfold fam_mem in Hw.

  destruct Hw as [Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]]]].

  - rewrite (rdec_LW (uint w) Hk). exact I.

  - rewrite (rdec_LB (uint w) Hk). exact I.

  - rewrite (rdec_LH (uint w) Hk). exact I.

  - rewrite (rdec_LBU (uint w) Hk). exact I.

  - rewrite (rdec_LHU (uint w) Hk). exact I.

  - rewrite (rdec_SW (uint w) Hk). exact I.

  - rewrite (rdec_SB (uint w) Hk). exact I.

  - rewrite (rdec_SH (uint w) Hk). exact I.

Qed.


(** Témoins : un mot concret de la famille (champs nuls), décodé par la spécification en l'instruction attendue. *)

Lemma wit_mem_LW : fam_mem (Ox"00002003" : mword 32) /\ decode RV32IM (uint (Ox"00002003" : mword 32)) = IInstruction (Lw 0 0 0).
Proof.
  split.
  - unfold fam_mem, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_mem_LB : fam_mem (Ox"00000003" : mword 32) /\ decode RV32IM (uint (Ox"00000003" : mword 32)) = IInstruction (Lb 0 0 0).
Proof.
  split.
  - unfold fam_mem, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_mem_LH : fam_mem (Ox"00001003" : mword 32) /\ decode RV32IM (uint (Ox"00001003" : mword 32)) = IInstruction (Lh 0 0 0).
Proof.
  split.
  - unfold fam_mem, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_mem_LBU : fam_mem (Ox"00004003" : mword 32) /\ decode RV32IM (uint (Ox"00004003" : mword 32)) = IInstruction (Lbu 0 0 0).
Proof.
  split.
  - unfold fam_mem, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_mem_LHU : fam_mem (Ox"00005003" : mword 32) /\ decode RV32IM (uint (Ox"00005003" : mword 32)) = IInstruction (Lhu 0 0 0).
Proof.
  split.
  - unfold fam_mem, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_mem_SW : fam_mem (Ox"00002023" : mword 32) /\ decode RV32IM (uint (Ox"00002023" : mword 32)) = IInstruction (Sw 0 0 0).
Proof.
  split.
  - unfold fam_mem, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_mem_SB : fam_mem (Ox"00000023" : mword 32) /\ decode RV32IM (uint (Ox"00000023" : mword 32)) = IInstruction (Sb 0 0 0).
Proof.
  split.
  - unfold fam_mem, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_mem_SH : fam_mem (Ox"00001023" : mword 32) /\ decode RV32IM (uint (Ox"00001023" : mword 32)) = IInstruction (Sh 0 0 0).
Proof.
  split.
  - unfold fam_mem, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.
