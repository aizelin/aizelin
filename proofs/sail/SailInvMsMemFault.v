(** * Conservation d'[InvM] par un LW en mode U refusé par la PMP

    Les deux côtés refusent ([equiv_LW_U_fault]) ; l'entrée en trap de Sail sur le contexte de la faute ([handle_exception])
    et l'état [exc_final] de la spécification conservent [InvM] ([InvM_exception]).  Hypothèses nommées : [pmp_hi_off] et la
    fonction [step] de Sail (le [Trap] rendu par [execute_LOAD] est passé à [handle_exception]).

    Axiomes : ceux de [equiv_LW_U_fault]. *)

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
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailMemUserFault Aizelin.Sail.SailSpecMemFault Aizelin.Sail.SailInvMsExc Aizelin.Sail.SailEquivMemUFault Aizelin.Sail.SailInvMs Aizelin.Sail.SailInv Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailTrapEq.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Lemma ctx_off_ok (excinfo: mword 32) (o: mword 5) :
    let ctx := {[ mem_exception_context (E_Load_Access_Fault tt) excinfo infoU with ExceptionContext_excinst_offset := o ]} in
    generate_trap_event (Exception ctx) = returnM tt /\ xtval_is_gva ctx = false
    /\ ExceptionContext_excinfo2 ctx = None /\ ExceptionContext_excinst ctx = None
    /\ ExceptionContext_trap ctx = E_Load_Access_Fault tt.
  Proof. intros ctx. repeat split; reflexivity. Qed.

  Theorem InvM_LW_U_fault st mem (s: MPrivMachine) imm rs1 rd (reg: PMA_Region) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    InvM st (mpcsrs s) -> rel st s ->
    st cur_privilege = User -> s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 -> pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = false ->
    exists s' st1,
      runm (execute_LOAD imm rs1 rd false 4) (st, mem)
        = Some (with_excinst_offset (trapU st (E_Load_Access_Fault tt) (zero_extend' 34 va) infoU) (Virtaddr va), (st, mem))
      /\ exec_free (Execute.execute (IInstruction (Lw (ridx rd) (ridx rs1) (sint imm)))) s = OEarly s'
      /\ (exists ctx, run (handle_exception ctx) st = Some (tt, st1)
            /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s'))
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros off va addr Hi Hrel Hc Hsm Hmp Hal Hhi Hm Hr Hpal Hg.
    pose proof Hi as ((H1 & H2 & H3 & H4 & H5 & H6) & _).
    destruct (equiv_LW_U_fault st mem s imm rs1 rd reg Hrel Hc Hsm Hmp Hal (inv_pmp st _ (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6)))))) Hhi Hm Hr Hpal Hg) as (s' & Hrun & Hex & Hexc).
    set (ex0 := subrange_vec_dec (zero_extend' 34 va : mword 34) (Z.sub xlen 1) 0).
    set (o := vector_truncate (sub_vec (ExceptionContext_excinfo (mem_exception_context (E_Load_Access_Fault tt) ex0 infoU)) (bits_of_virtaddr (Virtaddr va))) 5).
    set (ctx := {[ mem_exception_context (E_Load_Access_Fault tt) ex0 infoU with ExceptionContext_excinst_offset := o ]}).
    destruct (ctx_off_ok ex0 o) as (A & B & C & D & E).
    destruct (InvM_exception st s s' User ctx 5 (regToZ_unsigned addr) Hi Hrel (or_intror eq_refl) Hc Hsm A B C D
                ltac:(vm_compute; reflexivity) ltac:(change (2 ^ 31) with 2147483648; lia) Hexc)
      as (st1 & R1 & Hr1 & HI1 & Hp1 & Hm1).
    exists s', st1. refine (conj Hrun (conj Hex (conj _ (conj Hp1 Hm1)))).
    exists ctx. exact (conj R1 (conj Hr1 HI1)).
  Qed.
End T.
