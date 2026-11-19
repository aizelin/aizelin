(** * Équivalence du modèle Sail et de la spécification pour SH

    [equiv_SH] : comme [SailEquivMem.equiv_SW] pour demi-mot : [execute_STORE imm rs2 rs1 2] dans [runm] (sous les restrictions de
    [SailMemAccessW2.runm_execute_STORE2] : privilège Machine, [MPRV] = 0, adresse alignée sur la largeur, seize [pmpcfg] à
    A = OFF, région PMA inscriptible, [htif_tohost_base = None]) et [exec_free (Execute.execute (Sh ...))] côté spécification
    ([pmp_gate] accepté, [store_bytes 2] rendant [m2]) : les deux exécutions réussissent, [rel] est conservée, la mémoire
    écrite par [runm] reste en relation ([mrel_store2]) avec [m2].  L'octet écrit est [uint rs2 mod 2^16] des deux côtés.
    Ni mode U, ni PMP active, ni accès mal aligné.

    Axiomes : [functional_extensionality_dep] et les fonctions du modèle [rv32d.plat_term_write],
    [rv32d.match_reservation] (liste [axiomes-modele.txt]). *)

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
  Aizelin.Sail.SailBits Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailSpecMem Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemRelW Aizelin.Sail.SailMemAccessW2 Aizelin.Sail.SailSpecStore2.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Theorem equiv_SH st mem (s: MPrivMachine) (imm: mword 12) (rs2 rs1: regidx) (reg: PMA_Region) (m2: Mem) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_writable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Spec.Machine.Store (regToZ_unsigned addr) 2 = true ->
    Memory.store_bytes 2 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr (regToInt16 (sgetr s (ridx rs2))) = Some m2 ->
    exists mem' s', runm (execute_STORE imm rs2 rs1 2) (st, mem) = Some (RETIRE_SUCCESS, (st, mem'))
      /\ exec_free (Execute.execute (IInstruction (Sh (ridx rs1) (ridx rs2) (sint imm)))) s = ONormal tt s'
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
    assert (HbN: Zmod.unsigned addr + 2 <= 2 ^ 32) by (rewrite <- Hua; change (2 ^ 32) with 4294967296 in *; lia).
    pose proof (runm_execute_STORE2 imm rs2 rs1 st mem reg Hc Hmp Hal Hp Hm Hw Hpal Hh) as Hrun.
    destruct (exec_storeh (ridx rs1) (ridx rs2) (fun x => Zmod.add x (Zmod.of_Z (2 ^ 32) (sint imm))) (fun x => regToInt16 x) s m2 Hg Hs) as [m1 Hex].
    exists (memwrite mem (bv_unsigned (zero_extend' 34 va)) 2 (uint (sget st (ridx rs2)) mod 2 ^ 16)). eexists.
    split; [exact Hrun|]. split; [exact Hex|]. split.
    - exact (rel_store st s m2 _ m1 Hrel).
    - rewrite Hbv, G2. rewrite uint_to_mw.
      assert (Hv: Zmod.unsigned (regToInt16 (sgetr s (ridx rs2)) : w16) = Zmod.unsigned (sgetr s (ridx rs2)) mod 2 ^ 16).
      { change (regToInt16 (sgetr s (ridx rs2))) with (Zmod.of_Z (2 ^ 16) (Zmod.unsigned (sgetr s (ridx rs2)))).
        apply Zmod.unsigned_of_Z. }
      rewrite <- Hv.
      pose proof (mrel_store2 mem (getMem (mpbase s)) m2 addr (Zmod.unsigned (regToInt16 (sgetr s (ridx rs2)) : w16)) Hmr HbN Hs) as Hst.
      clear -Hst. destruct (mpbase s) as [m0 mm]. destruct m0. exact Hst.
  Qed.
End T.
