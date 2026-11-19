(** * LW et SW en mode U : la PMP de la spécification suffit

    Comme [SailEquivMemU.equiv_LW_U] et [equiv_SW_U], mais l'hypothèse « [pmpCheck] de Sail accepte l'accès » est remplacée par la
    relation [SailPmpRel2.pmp_csr_rel] entre les registres PMP de Sail (entrées 0 à 3) et ceux de la machine de la spécification
    ([pmpcfg0], [pmpaddr0..3] de [mpcsrs]) : [pmp_gate] accepté côté spécification (hypothèse conservée) entraîne, par
    [SailPmpRel2.pmpCheck_user_of_pmp_ok], que [pmpCheck] accepte côté Sail.  Il ne reste donc qu'une hypothèse de PMP, celle de la
    spécification, plus la relation des CSR.  Le refus (faute d'accès des deux côtés) n'est pas traité.

    Axiomes : ceux de [equiv_LW_U] et [equiv_SW_U]. *)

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
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailPmpRel2.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Theorem equiv_LW_U2 st mem (s: MPrivMachine) imm rs1 rd (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists st' s', runm (execute_LOAD imm rs1 rd false 4) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lw (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros off va addr Hrel Hmr Hc Hsm Hmp Hal Hcsr Hm Hr Hpal Hh Hg Hl.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: va = to_mw addr) by (subst va addr off; rewrite G1, br_ext, br_add; reflexivity).
    assert (Hua: uint va = Zmod.unsigned addr) by (rewrite Hva, uint_to_mw; reflexivity).
    assert (Hz: uint (zero_extend' 34 va : mword 34) = uint va).
    { unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. }
    assert (HF: exists f, run (accessFaultFromAccessType (Load Data)) st = Some (f, st)) by (eexists; reflexivity).
    destruct HF as [f HF].
    assert (Hok: PmpSpec.pmp_ok (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) Spec.Machine.User Spec.Machine.Load (uint (zero_extend' 34 va : mword 34)) 4 = true).
    { rewrite Hz, Hua. unfold pmp_gate, pmp_okR in Hg. rewrite Hsm in Hg. cbn [data_mode ld_access] in Hg. exact Hg. }
    pose proof (pmpCheck_user_of_pmp_ok st _ _ _ _ _ (zero_extend' 34 va) 4 (Load Data) Spec.Machine.Load f Hcsr ltac:(lia) ltac:(left; split; reflexivity) HF Hok) as HP.
    exact (equiv_LW_U st mem s imm rs1 rd reg z Hrel Hmr Hc Hsm Hmp Hal HP Hm Hr Hpal Hh Hg Hl).
  Qed.

  Theorem equiv_SW_U2 st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists mem' s', runm (execute_STORE imm rs2 rs1 4) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (IInstruction (Sw (ridx rs1) (ridx rs2) (sint imm)))) s = ONormal tt s'
      /\ rel st s' /\ @Aizelin.Sail.SailMemRel.mrel Mem mem' (getMem s'.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    intros off va addr Hrel Hmr Hc Hsm Hmp Hal Hcsr Hm Hw Hpal Hh Hg Hs.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: va = to_mw addr) by (subst va addr off; rewrite G1, br_ext, br_add; reflexivity).
    assert (Hua: uint va = Zmod.unsigned addr) by (rewrite Hva, uint_to_mw; reflexivity).
    assert (Hz: uint (zero_extend' 34 va : mword 34) = uint va).
    { unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. }
    assert (HF: exists f, run (accessFaultFromAccessType (Store Data)) st = Some (f, st)) by (eexists; reflexivity).
    destruct HF as [f HF].
    assert (Hok: PmpSpec.pmp_ok (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) Spec.Machine.User Spec.Machine.Store (uint (zero_extend' 34 va : mword 34)) 4 = true).
    { rewrite Hz, Hua. unfold pmp_gate, pmp_okR in Hg. rewrite Hsm in Hg. cbn [data_mode ld_access] in Hg. exact Hg. }
    pose proof (pmpCheck_user_of_pmp_ok st _ _ _ _ _ (zero_extend' 34 va) 4 (Store Data) Spec.Machine.Store f Hcsr ltac:(lia) ltac:(right; split; reflexivity) HF Hok) as HP.
    exact (equiv_SW_U st mem s imm rs2 rs1 reg m2 Hrel Hmr Hc Hsm Hmp Hal HP Hm Hw Hpal Hh Hg Hs).
  Qed.
End T.
