(** * LW en mode Utilisateur : l'exécution de Sail, état final explicite

    [runm_lw_explicit_U] : comme [SailStepLW.runm_lw_explicit] en mode User.  La PMP de Sail est tirée de [pmp_gate] de la spécification ([pmp_ok] en mode U, [pmpCheck_user_of_pmp_ok]) sous
    [pmp_csr_rel] ([InvM]), comme dans [SailEquivMemU2.InvM_LW_U2] ; l'état final est [sset st (ridx rd) data], mémoire inchangée.

    Axiomes : ceux de [SailMemUserL2] et [SailEquivMemU2]. *)

Set Default Timeout 600.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas
  Aizelin.Sail.SailExec Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailSpecMem Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailEquivMemU2 Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpAllowF Aizelin.Sail.SailPmpDenyF
  Aizelin.Sail.SailDec_LW Aizelin.Sail.SailFullMem Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs.
Import Defs.
Local Open Scope Z_scope.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Lemma runm_lw_explicit_U (w: mword 32) (st: sstate) (mem: pmem) (s: MPrivMachine) (reg: PMA_Region) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x2003 -> rel st s -> st cur_privilege = User -> s.(mpmode) = Spec.Machine.User ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true ->
    exists data: mword (8 * 4), runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (sset st (ridx rd) data, mem)).
  Proof.
    intros imm rs1 rd off va addr Hk Hrel Hc Hsm Hm Hal Hcsr Hma Hr Hpal Hh Hg.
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
    destruct (runm_execute_LW_U imm rs1 rd st mem reg Hc Hm Hal HP Hma Hr Hpal Hh) as (data & _ & R).
    exists data. rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LW w st Hk)). cbv iota beta. rewrite execute_LOAD_dispatch. exact R.
  Qed.
End S.
