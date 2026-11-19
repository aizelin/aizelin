(** * Chargements de 2 octet(s) en mode U refusés par la PMP : Sail et la spécification, et conservation d'[InvM]

    Comme [SailEquivMemUFault] et [SailInvMsMemFault] (LW), pour la largeur 2.  [equiv_LOAD2_U_fault] : [execute_LOAD] de Sail
    rend le [Trap] de la faute d'accès de chargement, la spécification finit par [OEarly] dans l'état [exc_final] (cause 5) ;
    [InvM_LOAD2_U_fault] : l'entrée en trap conserve [InvM].  Hypothèses nommées : [pmp_hi_off] et la fonction [step] de Sail.
    Fichier engendré par [scripts/sail-gen-fault-eq.py 2].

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
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailPmpRel2
  Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailMemUserFault Aizelin.Sail.SailMemUserFault2 Aizelin.Sail.SailSpecMemFault Aizelin.Sail.SailInvMsExc
  Aizelin.Sail.SailEquivMemUFault Aizelin.Sail.SailInvMs Aizelin.Sail.SailInv Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailTrapEq
  Aizelin.Sail.SailInvMsMemFault.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Theorem equiv_LOAD2_U_fault st mem (s: MPrivMachine) (imm: mword 12) (u: bool) (g: w16 -> W) (rs1 rd: regidx) (reg: PMA_Region) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = false ->
    exists s', runm (execute_LOAD imm rs1 rd u 2) (st, mem)
        = Some (with_excinst_offset (trapU st (E_Load_Access_Fault tt) (zero_extend' 34 va) infoU) (Virtaddr va), (st, mem))
      /\ exec_free (Monads.Bind (getRegister (ridx rs1)) (fun (a: W) =>
           Monads.Bind (Spec.Machine.translate Spec.Machine.Load (ZToReg 2) (Zmod.add a (Zmod.of_Z (2 ^ 32) (sint imm)))) (fun (addr: W) =>
             Monads.Bind (Spec.Machine.loadHalf Spec.Machine.Execute addr) (fun (x: w16) => setRegister (ridx rd) (g x))))) s = OEarly s'
      /\ exc_final s s' 5 (regToZ_unsigned addr).
  Proof.
    intros off va addr Hrel Hc Hsm Hmp Hal Hcsr Hhi Hm Hr Hpal Hg.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: va = to_mw addr) by (subst va addr off; rewrite G1, br_ext, br_add; reflexivity).
    assert (Hua: uint va = Zmod.unsigned addr) by (rewrite Hva, uint_to_mw; reflexivity).
    assert (Hz: uint (zero_extend' 34 va : mword 34) = uint va).
    { unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. }
    assert (HF: run (accessFaultFromAccessType (Load Data)) st = Some (E_Load_Access_Fault tt, st)) by reflexivity.
    assert (Hok: PmpSpec.pmp_ok (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) Spec.Machine.User Spec.Machine.Load (uint (zero_extend' 34 va : mword 34)) 2 = false).
    { rewrite Hz, Hua. unfold pmp_gate, pmp_okR in Hg. rewrite Hsm in Hg. cbn [data_mode ld_access] in Hg. exact Hg. }
    pose proof (pmpCheck_user_deny st _ _ _ _ _ (zero_extend' 34 va) 2 (Load Data) Spec.Machine.Load (E_Load_Access_Fault tt) Hcsr Hhi ltac:(lia) ltac:(left; split; reflexivity) HF Hok) as HP.
    destruct (exec_loadh_fault (ridx rd) (ridx rs1) (fun x => Zmod.add x (Zmod.of_Z (2 ^ 32) (sint imm))) g s Hg) as (s' & Hex & Hexc).
    exists s'. split; [|split].
    - exact (runm_execute_LOAD2_U_deny imm u rs1 rd st mem reg (E_Load_Access_Fault tt) Hc Hmp Hal HP Hm Hr Hpal).
    - exact Hex.
    - exact Hexc.
  Qed.

  Theorem equiv_LH_U_fault st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = false ->
    exists s', runm (execute_LOAD imm rs1 rd false 2) (st, mem)
        = Some (with_excinst_offset (trapU st (E_Load_Access_Fault tt) (zero_extend' 34 va) infoU) (Virtaddr va), (st, mem))
      /\ exec_free (Execute.execute (IInstruction (Lh (ridx rd) (ridx rs1) (sint imm)))) s = OEarly s'
      /\ exc_final s s' 5 (regToZ_unsigned addr).
  Proof.
    exact (equiv_LOAD2_U_fault st mem s imm false int16ToReg rs1 rd reg).
  Qed.

  Theorem equiv_LHU_U_fault st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = false ->
    exists s', runm (execute_LOAD imm rs1 rd true 2) (st, mem)
        = Some (with_excinst_offset (trapU st (E_Load_Access_Fault tt) (zero_extend' 34 va) infoU) (Virtaddr va), (st, mem))
      /\ exec_free (Execute.execute (IInstruction (Lhu (ridx rd) (ridx rs1) (sint imm)))) s = OEarly s'
      /\ exc_final s s' 5 (regToZ_unsigned addr).
  Proof.
    exact (equiv_LOAD2_U_fault st mem s imm true uInt16ToReg rs1 rd reg).
  Qed.

  Lemma ctx_off_ok2 (excinfo: mword 32) (o: mword 5) :
    let ctx := {[ mem_exception_context (E_Load_Access_Fault tt) excinfo infoU with ExceptionContext_excinst_offset := o ]} in
    generate_trap_event (Exception ctx) = returnM tt /\ xtval_is_gva ctx = false
    /\ ExceptionContext_excinfo2 ctx = None /\ ExceptionContext_excinst ctx = None
    /\ ExceptionContext_trap ctx = E_Load_Access_Fault tt.
  Proof. intros ctx. repeat split; reflexivity. Qed.

  Theorem InvM_LOAD2_U_fault st mem (s: MPrivMachine) (imm: mword 12) (u: bool) (g: w16 -> W) (rs1 rd: regidx) (reg: PMA_Region) :
    InvM st (mpcsrs s) ->
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    
    pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = false ->
    exists s' st1,
      runm (execute_LOAD imm rs1 rd u 2) (st, mem)
        = Some (with_excinst_offset (trapU st (E_Load_Access_Fault tt) (zero_extend' 34 va) infoU) (Virtaddr va), (st, mem))
      /\ exec_free (Monads.Bind (getRegister (ridx rs1)) (fun (a: W) =>
           Monads.Bind (Spec.Machine.translate Spec.Machine.Load (ZToReg 2) (Zmod.add a (Zmod.of_Z (2 ^ 32) (sint imm)))) (fun (addr: W) =>
             Monads.Bind (Spec.Machine.loadHalf Spec.Machine.Execute addr) (fun (x: w16) => setRegister (ridx rd) (g x))))) s = OEarly s'
      /\ (exists ctx, run (handle_exception ctx) st = Some (tt, st1)
            /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s'))
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi off va addr Hrel Hc Hsm Hmp Hal Hhi Hm Hr Hpal Hg.
    pose proof Hi as ((H1 & H2 & H3 & H4 & H5 & H6) & _).
    destruct (equiv_LOAD2_U_fault st mem s imm u g rs1 rd reg Hrel Hc Hsm Hmp Hal (inv_pmp st _ (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6)))))) Hhi Hm Hr Hpal Hg) as (s' & Hrun & Hex & Hexc).
    set (ex0 := subrange_vec_dec (zero_extend' 34 va : mword 34) (Z.sub xlen 1) 0).
    set (o := vector_truncate (sub_vec (ExceptionContext_excinfo (mem_exception_context (E_Load_Access_Fault tt) ex0 infoU)) (bits_of_virtaddr (Virtaddr va))) 5).
    set (ctx := {[ mem_exception_context (E_Load_Access_Fault tt) ex0 infoU with ExceptionContext_excinst_offset := o ]}).
    destruct (ctx_off_ok2 ex0 o) as (A & B & C & D & E).
    destruct (InvM_exception st s s' User ctx 5 (regToZ_unsigned addr) Hi Hrel (or_intror eq_refl) Hc Hsm A B C D
                ltac:(vm_compute; reflexivity) ltac:(change (2 ^ 31) with 2147483648; lia) Hexc)
      as (st1 & R1 & Hr1 & HI1 & Hp1 & Hm1).
    exists s', st1. refine (conj Hrun (conj Hex (conj _ (conj Hp1 Hm1)))).
    exists ctx. exact (conj R1 (conj Hr1 HI1)).
  Qed.
End T.
