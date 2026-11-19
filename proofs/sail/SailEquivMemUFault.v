(** * LW en mode U refusé par la PMP : Sail et la spécification

    Si [pmp_gate] de la spécification refuse l'accès, [execute_LOAD] de Sail rend le [Trap] de la faute d'accès de chargement
    (contexte [mem_exception_context], avec [with_excinst_offset]) sans changer l'état, et la spécification finit par [OEarly]
    dans l'état [exc_final] (cause 5, [mtval] = l'adresse).  Hypothèse en plus de [equiv_LW_U2] : [pmp_hi_off]
    (entrées 4 à 15 de Sail éteintes), nécessaire pour que [pmpCheck] refuse quand aucune entrée 0 à 3 n'apparie.

    Axiomes : ceux de [equiv_LW_U2]. *)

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
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailMemUserFault Aizelin.Sail.SailSpecMemFault Aizelin.Sail.SailInvMsExc.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Theorem equiv_LW_U_fault st mem (s: MPrivMachine) imm rs1 rd (reg: PMA_Region) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = false ->
    exists s', runm (execute_LOAD imm rs1 rd false 4) (st, mem)
        = Some (with_excinst_offset (trapU st (E_Load_Access_Fault tt) (zero_extend' 34 va) infoU) (Virtaddr va), (st, mem))
      /\ exec_free (Execute.execute (IInstruction (Lw (ridx rd) (ridx rs1) (sint imm)))) s = OEarly s'
      /\ exc_final s s' 5 (regToZ_unsigned addr).
  Proof.
    intros off va addr Hrel Hc Hsm Hmp Hal Hcsr Hhi Hm Hr Hpal Hg.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: va = to_mw addr) by (subst va addr off; rewrite G1, br_ext, br_add; reflexivity).
    assert (Hua: uint va = Zmod.unsigned addr) by (rewrite Hva, uint_to_mw; reflexivity).
    assert (Hz: uint (zero_extend' 34 va : mword 34) = uint va).
    { unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. }
    assert (HF: run (accessFaultFromAccessType (Load Data)) st = Some (E_Load_Access_Fault tt, st)) by reflexivity.
    assert (Hok: PmpSpec.pmp_ok (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) Spec.Machine.User Spec.Machine.Load (uint (zero_extend' 34 va : mword 34)) 4 = false).
    { rewrite Hz, Hua. unfold pmp_gate, pmp_okR in Hg. rewrite Hsm in Hg. cbn [data_mode ld_access] in Hg. exact Hg. }
    pose proof (pmpCheck_user_deny st _ _ _ _ _ (zero_extend' 34 va) 4 (Load Data) Spec.Machine.Load (E_Load_Access_Fault tt) Hcsr Hhi ltac:(lia) ltac:(left; split; reflexivity) HF Hok) as HP.
    destruct (exec_loadw_fault (ridx rd) (ridx rs1) (fun x => Zmod.add x (Zmod.of_Z (2 ^ 32) (sint imm))) (fun x => int32ToReg x) s Hg) as (s' & Hex & Hexc).
    exists s'. split; [|split].
    - exact (runm_execute_LW_U_deny imm rs1 rd st mem reg (E_Load_Access_Fault tt) Hc Hmp Hal HP Hm Hr Hpal).
    - exact Hex.
    - exact Hexc.
  Qed.
End T.
