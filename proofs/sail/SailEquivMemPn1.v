(** * Chargements et rangements de 1 octet(s) en mode M sous une PMP qui accepte l'accès : équivalence Sail / spécification (engendré par scripts/sail-gen-equiv-pn.py)

    Comme [SailEquivMemP.equiv_LW_P] / [equiv_SW_P] pour la largeur 1 : [equiv_LOAD1_P] (générique), [equiv_LB_P], [equiv_LBU_P], [equiv_SB_P] ;
    l'hypothèse sur [pmpCheck] de Sail est celle de [SailMemMachLd1] et [SailMemMachSt1].

    Axiomes : ceux de [SailEquivLoad1] et [SailEquivStore1]. *)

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
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemRelW Aizelin.Sail.SailEquivLoad1 Aizelin.Sail.SailEquivStore1
  Aizelin.Sail.SailSpecMem1 Aizelin.Sail.SailSpecStore1 Aizelin.Sail.SailMemLoad1 Aizelin.Sail.SailMemAccessW1
  Aizelin.Sail.SailMemMachLd1 Aizelin.Sail.SailMemMachSt1.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Theorem equiv_LOAD1_P st mem (s: MPrivMachine) (imm: mword 12) (u: bool) (g: w8 -> W) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    (forall d: mword (8 * 1), to_mw (g (Zmod.of_Z (2 ^ (8 * Z.of_nat 1)) (uint d))) = extend_value u d) ->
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
    exists st' s', runm (execute_LOAD imm rs1 rd u 1) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Monads.Bind (getRegister (ridx rs1)) (fun (a: W) =>
           Monads.Bind (Spec.Machine.translate Spec.Machine.Load (ZToReg 1) (Zmod.add a (Zmod.of_Z (2 ^ 32) (sint imm)))) (fun (addr: W) =>
             Monads.Bind (Spec.Machine.loadByte Spec.Machine.Execute addr) (fun (x: w8) => setRegister (ridx rd) (g x))))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros Hgv off va addr Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: va = to_mw addr).
    { subst va addr off. rewrite G1, br_ext, br_add. reflexivity. }
    destruct (runm_execute_LOAD1_P imm u rs1 rd st mem reg Hc Hmp Hal Hp Hm Hr Hpal Hh) as [data [Hd Hrun]].
    destruct (exec_load1 (ridx rd) (ridx rs1) (fun x => Zmod.add x (Zmod.of_Z (2 ^ 32) (sint imm))) g s (Zmod.of_Z (2 ^ (8 * Z.of_nat 1)) z) Hg (f_equal (fun o => match o with Some z0 => Some (Zmod.of_Z (2 ^ (8 * Z.of_nat 1)) z0) | None => None end) Hl)) as [m1 Hex].
    pose proof (uint_range32 va) as Rva.
    assert (Hbv: bv_unsigned (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm))) = Zmod.unsigned addr).
    { rewrite <- uint_bv'. unfold zero_extend'. change 34 with 34. erewrite uint_zext; [|lia|lia]. change (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)) with va. rewrite Hva, uint_to_mw. reflexivity. }
    assert (Hua: uint va = Zmod.unsigned addr) by (rewrite Hva, uint_to_mw; reflexivity).
    assert (Hb4: Zmod.unsigned addr + 1 <= 2 ^ 32).
    { rewrite <- Hua. change (2 ^ 32) with 4294967296 in *. lia. }
    pose proof (load_Z_mem1 mem (getMem (mpbase s)) addr z Hmr Hb4 Hl) as Hv.
    assert (Huz: uint data = z) by (rewrite Hd, Hbv; symmetry; exact Hv).
    assert (Hdv: extend_value u data = to_mw (g (Zmod.of_Z (2 ^ (8 * Z.of_nat 1)) z))).
    { rewrite <- Huz. symmetry. apply Hgv. }
    exists (sset st (ridx rd) (extend_value u data)).
    eexists. split; [exact Hrun|]. split.
    - exact Hex.
    - split.
      + exact (rel_upd st s (ridx rd) (extend_value u data) _ Hrel (ridx_range rd) Hdv).
      + clear -s. destruct (mpbase s) as [m0 mm]. destruct m0. reflexivity.
  Qed.

  Theorem equiv_LB_P st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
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
    exists st' s', runm (execute_LOAD imm rs1 rd false 1) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lb (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    exact (equiv_LOAD1_P st mem s imm false int8ToReg rs1 rd reg z ext_signed1).
  Qed.

  Theorem equiv_LBU_P st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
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
    exists st' s', runm (execute_LOAD imm rs1 rd true 1) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lbu (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    exact (equiv_LOAD1_P st mem s imm true uInt8ToReg rs1 rd reg z ext_unsigned1).
  Qed.

  Theorem equiv_SB_P st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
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
    exists mem' s', runm (execute_STORE imm rs2 rs1 1) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (IInstruction (Sb (ridx rs1) (ridx rs2) (sint imm)))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros off va addr Hrel Hmr Hc Hmp Hal Hp Hm Hw Hpal Hh Hg Hs.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    pose proof (sget_rel st s Hrel _ (ridx_range rs2)) as G2.
    assert (Hva: va = to_mw addr) by (subst va addr off; rewrite G1, br_ext, br_add; reflexivity).
    pose proof (uint_range32 va) as Rva.
    assert (Hua: uint va = Zmod.unsigned addr) by (rewrite Hva, uint_to_mw; reflexivity).
    assert (Hbv: bv_unsigned (zero_extend' 34 va) = Zmod.unsigned addr).
    { rewrite <- uint_bv'. unfold zero_extend'. erewrite uint_zext; [|lia|lia]. exact Hua. }
    assert (HbN: Zmod.unsigned addr + 1 <= 2 ^ 32) by (rewrite <- Hua; change (2 ^ 32) with 4294967296 in *; lia).
    pose proof (runm_execute_STORE1_P imm rs2 rs1 st mem reg Hc Hmp Hal Hp Hm Hw Hpal Hh) as Hrun.
    destruct (exec_storeb (ridx rs1) (ridx rs2) (fun x => Zmod.add x (Zmod.of_Z (2 ^ 32) (sint imm))) (fun x => regToInt8 x) s m2 Hg Hs) as [m1 Hex].
    exists (memwrite mem (bv_unsigned (zero_extend' 34 va)) 1 (uint (sget st (ridx rs2)) mod 2 ^ 8)). eexists.
    split; [exact Hrun|]. split; [exact Hex|]. split.
    - exact (rel_store st s m2 _ m1 Hrel).
    - rewrite Hbv, G2. rewrite uint_to_mw.
      assert (Hv: Zmod.unsigned (regToInt8 (sgetr s (ridx rs2)) : w8) = Zmod.unsigned (sgetr s (ridx rs2)) mod 2 ^ 8).
      { change (regToInt8 (sgetr s (ridx rs2))) with (Zmod.of_Z (2 ^ 8) (Zmod.unsigned (sgetr s (ridx rs2)))).
        apply Zmod.unsigned_of_Z. }
      rewrite <- Hv.
      pose proof (mrel_store1 mem (getMem (mpbase s)) m2 addr (Zmod.unsigned (regToInt8 (sgetr s (ridx rs2)) : w8)) Hmr HbN Hs) as Hst.
      clear -Hst. destruct (mpbase s) as [m0 mm]. destruct m0. exact Hst.
  Qed.
End T.
