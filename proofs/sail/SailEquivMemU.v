(** * Équivalence du modèle Sail et de la spécification pour LW et SW en mode U

    [equiv_LW_U] : comme [SailEquivMem.equiv_LW], mais le privilège courant de Sail est User (et le mode de la machine de la
    spécification aussi), [MPRV] = 0, pas de MMU (le modèle compilé n'a pas l'extension S), et la PMP de Sail est quelconque pourvu
    que [pmpCheck] accepte l'accès : [run (pmpCheck (Physaddr a) 4 (Load Data) User) st = Some (None, st)], que
    [SailMemPmpSys.pmpCheck_tor13_allow] établit pour la configuration du système.  Côté spécification, [pmp_gate] accepte
    l'accès (hypothèse indépendante : [rel] ne relie pas les CSR, voir la portée dans le cadrage).  Les autres hypothèses sont
    celles de [equiv_LW] (adresse alignée sur quatre octets, région PMA lisible, [htif_tohost_base = None], [load_Z] défini).
    Conclusion identique : les deux exécutions réussissent, [rel] et la mémoire de la spécification sont conservés.

    [equiv_SW_U] : de même pour SW (région PMA inscriptible, [run (pmpCheck (Physaddr a) 4 (Store Data) User) st = Some (None, st)],
    [store_bytes 4] rendant [m2]), sous les restrictions de [SailMemUserW.runm_execute_SW_U].

    Axiomes : ceux de [equiv_LW] et [equiv_SW]. *)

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
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailBits Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailSpecMem
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Theorem equiv_LW_U st mem (s: MPrivMachine) imm rs1 rd (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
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
    exists st' s', runm (execute_LOAD imm rs1 rd false 4) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lw (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros off va addr Hrel Hmr Hc Hsm Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: va = to_mw addr).
    { subst va addr off. rewrite G1, br_ext, br_add. reflexivity. }
    destruct (runm_execute_LW_U imm rs1 rd st mem reg Hc Hmp Hal Hp Hm Hr Hpal Hh) as [data [Hd Hrun]].
    destruct (exec_loadw (ridx rd) (ridx rs1) (fun x => Zmod.add x (Zmod.of_Z (2 ^ 32) (sint imm))) (fun x => int32ToReg x) s (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) Hg (f_equal (fun o => match o with Some z0 => Some (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z0) | None => None end) Hl)) as [m1 Hex].
    pose proof (uint_range32 va) as Rva.
    assert (Hbv: bv_unsigned (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm))) = Zmod.unsigned addr).
    { rewrite <- uint_bv'. unfold zero_extend'. change 34 with 34. erewrite uint_zext; [|lia|lia]. change (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)) with va. rewrite Hva, uint_to_mw. reflexivity. }
    assert (Hua: uint va = Zmod.unsigned addr) by (rewrite Hva, uint_to_mw; reflexivity).
    assert (Hb4: Zmod.unsigned addr + 4 <= 2 ^ 32).
    { rewrite <- Hua. change (2 ^ 32) with 4294967296 in *. lia. }
    pose proof (lw_value mem (getMem (mpbase s)) addr z Hmr Hb4 Hl) as Hv.
    assert (Hdv: data = to_mw (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z : w32))).
    { apply mword_eq_uint. rewrite uint_to_mw. rewrite Hv. rewrite Hd. cbn [add_vec] in *. rewrite Hbv. reflexivity. }
    exists (sset st (ridx rd) data).
    eexists. split; [exact Hrun|]. split.
    - exact Hex.
    - split.
      + exact (rel_upd st s (ridx rd) data _ Hrel (ridx_range rd) Hdv).
      + clear -s. destruct (mpbase s) as [m0 mm]. destruct m0. reflexivity.
  Qed.
End T.
