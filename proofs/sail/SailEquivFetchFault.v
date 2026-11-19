(** * Fetch refusé par la PMP en mode U : Sail et la spécification, et conservation d'[InvM]

    [equiv_fetch_U_fault] : [fetch] de Sail rend [F_Error] du contexte d'accès de fetch ([E_Fetch_Access_Fault], [excinfo] = pc),
    la lecture d'instruction de la spécification finit par [OEarly] dans l'état [exc_final] (cause 1, [mtval] = pc).
    [InvM_fetch_U_fault] : l'entrée en trap qui suit ([handle_exception] du [step] de Sail, hypothèse nommée) conserve [InvM].
    Restrictions : mode User, pc aligné sur 4 (le cœur n'a ni Zca ni Ziccif : [fetch] lit deux octets), région PMA exécutable,
    [pmp_hi_off] ; un accès de 4 octets aligné et un de 2 octets au même pc ont le même verdict PMP (un seul mot).

    Axiomes : ceux de [SailFetchDeny] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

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
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpDeny
  Aizelin.Sail.SailPmpDenyF Aizelin.Sail.SailMemUserFault Aizelin.Sail.SailFetchDeny Aizelin.Sail.SailSpecMemFault Aizelin.Sail.SailInvMs
  Aizelin.Sail.SailInv Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvMsExc Aizelin.Sail.SailTrapEq.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Theorem equiv_fetch_U_fault st mem (s: MPrivMachine) (reg: PMA_Region) :
    rel st s ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    pmp_hi_off st ->
    uint (st PC) mod 4 = 0 ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (st PC))) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 (st PC))) 2 = true ->
    pmp_gate Fetch s.(mpcsrs) s.(mpmode) (ld_access Fetch) (regToZ_unsigned (spc s)) 4 = false ->
    exists s', runm (fetch tt) (st, mem)
        = Some (F_Error (make_instr_exception_context (E_Fetch_Access_Fault tt) (st PC)), (st, mem))
      /\ exec_free (Spec.Machine.loadWord Fetch (spc s)) s = OEarly s'
      /\ exc_final s s' 1 (regToZ_unsigned (spc s)).
  Proof.
    intros Hrel Hc Hsm Hcsr Hhi Hal4 Hm Hr Hpal Hg.
    assert (Hpc: st PC = to_mw (spc s)) by exact (proj2 Hrel).
    assert (Hua: uint (st PC) = regToZ_unsigned (spc s)) by (rewrite Hpc, uint_to_mw; reflexivity).
    assert (Hz: uint (zero_extend' 34 (st PC) : mword 34) = uint (st PC)).
    { unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. }
    assert (HF: run (accessFaultFromAccessType (InstructionFetch tt)) st = Some (E_Fetch_Access_Fault tt, st)) by reflexivity.
    assert (Hok: PmpSpec.pmp_ok (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs))
                  Spec.Machine.User Spec.Machine.Instr (uint (zero_extend' 34 (st PC) : mword 34)) 2 = false).
    { rewrite Hz, Hua. unfold pmp_gate, pmp_okR in Hg. rewrite Hsm in Hg. cbn [ld_access] in Hg.
      assert (H4: regToZ_unsigned (spc s) mod 4 = 0) by (rewrite <- Hua; exact Hal4).
      assert (E2: (regToZ_unsigned (spc s) + 2 - 1) / 4 = regToZ_unsigned (spc s) / 4) by (Z.to_euclidean_division_equations; lia).
      assert (E4: (regToZ_unsigned (spc s) + 4 - 1) / 4 = regToZ_unsigned (spc s) / 4) by (Z.to_euclidean_division_equations; lia).
      unfold PmpSpec.pmp_ok in Hg |- *. cbv zeta in Hg |- *. rewrite E2. rewrite E4 in Hg. exact Hg. }
    pose proof (pmpCheck_user_deny_F st _ _ _ _ _ (zero_extend' 34 (st PC)) 2 (InstructionFetch tt) Spec.Machine.Instr (E_Fetch_Access_Fault tt)
                  Hcsr Hhi ltac:(lia) ltac:(split; reflexivity) HF Hok) as HP.
    destruct (exec_fetch_fault s (spc s) Hg) as (s' & Hex & Hexc).
    exists s'. split; [|split].
    - exact (runm_fetch_U_deny st mem reg (E_Fetch_Access_Fault tt) Hc Hal4 HP Hm Hr Hpal).
    - exact Hex.
    - exact Hexc.
  Qed.

  Theorem InvM_fetch_U_fault st mem (s: MPrivMachine) (reg: PMA_Region) :
    InvM st (mpcsrs s) ->
    rel st s ->
    st cur_privilege = User ->
    s.(mpmode) = Spec.Machine.User ->
    pmp_hi_off st ->
    uint (st PC) mod 4 = 0 ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (st PC))) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_executable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 (st PC))) 2 = true ->
    pmp_gate Fetch s.(mpcsrs) s.(mpmode) (ld_access Fetch) (regToZ_unsigned (spc s)) 4 = false ->
    exists s' st1,
      runm (fetch tt) (st, mem)
        = Some (F_Error (make_instr_exception_context (E_Fetch_Access_Fault tt) (st PC)), (st, mem))
      /\ exec_free (Spec.Machine.loadWord Fetch (spc s)) s = OEarly s'
      /\ run (handle_exception (make_instr_exception_context (E_Fetch_Access_Fault tt) (st PC))) st = Some (tt, st1)
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hc Hsm Hhi Hal4 Hm Hr Hpal Hg.
    pose proof Hi as ((H1 & H2 & H3 & H4 & H5 & H6) & _).
    destruct (equiv_fetch_U_fault st mem s reg Hrel Hc Hsm (inv_pmp st _ (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6)))))) Hhi Hal4 Hm Hr Hpal Hg)
      as (s' & Hrun & Hex & Hexc).
    destruct (InvM_fetch_fault st s s' User (st PC) (regToZ_unsigned (spc s)) Hi Hrel (or_intror eq_refl) Hc Hsm Hexc)
      as (st1 & R1 & Hr1 & HI1 & Hp1 & Hm1).
    exists s', st1. exact (conj Hrun (conj Hex (conj R1 (conj Hr1 (conj HI1 (conj Hp1 Hm1)))))).
  Qed.
End T.
