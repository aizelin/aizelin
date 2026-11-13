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
  Aizelin.Sail.SailBits Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailSpecMem Aizelin.Sail.SailMemAccess2 Aizelin.Sail.SailMemLoad2 Aizelin.Sail.SailSpecMem2.
Import Defs.
Local Open Scope Z_scope.

(** * Équivalence du modèle Sail et de la spécification pour demi-mot

    [equiv_LOAD2] : pour un chargement d'demi-mot ([execute_LOAD imm rs1 rd u 2] dans [runm]) et la spécification
    ([loadByte]/[loadHalf] puis [g]), si [g] étend la valeur comme [extend_value u] ([Hgv]), sous les restrictions de
    [SailMemLoad2.runm_execute_LOAD2] (privilège Machine, [MPRV] = 0, adresse alignée sur la largeur, seize [pmpcfg] à
    A = OFF, région PMA lisible, [htif_tohost_base = None]) et, côté spécification, [pmp_gate] accepté et [load_Z]
    défini : les deux exécutions réussissent, [rel] est conservée, la mémoire de la spécification est inchangée.
    Les théorèmes LH et LHU en sont les instances ([ext_signed2], [ext_unsigned2] fournissent [Hgv] pour les extensions de
    signe et de zéro) ; la spécification est [Execute.execute] de l'instruction.

    Axiomes : [functional_extensionality_dep] et les fonctions du modèle [rv32d.plat_term_write], [rv32d.load_reservation]
    (liste [axiomes-modele.txt]). *)

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.


  Lemma load_Z_mem2 (mem: pmem) (m: Mem) (a: W) (z: Z) :
    Aizelin.Sail.SailMemRel.mrel mem m -> Zmod.unsigned a + 2 <= 2 ^ 32 -> @coqutil.Map.Memory.load_Z 32 Mem m a 2 = Some z -> z = memval_nat mem (Zmod.unsigned a) 2.
  Proof.
    intros Hr Hb Hl. unfold coqutil.Map.Memory.load_Z in Hl.
    destruct (@coqutil.Map.Memory.load_bytes 32 Mem m a 2) as [bs|] eqn:E; [|discriminate]. injection Hl as <-.
    exact (load_bytes_mem mem m a bs 2 Hr (ltac:(lia)) E).
  Qed.

  Theorem equiv_LOAD2 st mem (s: MPrivMachine) (imm: mword 12) (u: bool) (g: w16 -> W) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    (forall d: mword (8 * 2), to_mw (g (Zmod.of_Z (2 ^ (8 * Z.of_nat 2)) (uint d))) = extend_value u d) ->
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    exists st' s', runm (execute_LOAD imm rs1 rd u 2) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Monads.Bind (getRegister (ridx rs1)) (fun (a: W) =>
           Monads.Bind (Spec.Machine.translate Spec.Machine.Load (ZToReg 2) (Zmod.add a (Zmod.of_Z (2 ^ 32) (sint imm)))) (fun (addr: W) =>
             Monads.Bind (Spec.Machine.loadHalf Spec.Machine.Execute addr) (fun (x: w16) => setRegister (ridx rd) (g x))))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros Hgv off va addr Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: va = to_mw addr).
    { subst va addr off. rewrite G1, br_ext, br_add. reflexivity. }
    destruct (runm_execute_LOAD2 imm u rs1 rd st mem reg Hc Hmp Hal Hp Hm Hr Hpal Hh) as [data [Hd Hrun]].
    destruct (exec_load2 (ridx rd) (ridx rs1) (fun x => Zmod.add x (Zmod.of_Z (2 ^ 32) (sint imm))) g s (Zmod.of_Z (2 ^ (8 * Z.of_nat 2)) z) Hg (f_equal (fun o => match o with Some z0 => Some (Zmod.of_Z (2 ^ (8 * Z.of_nat 2)) z0) | None => None end) Hl)) as [m1 Hex].
    pose proof (uint_range32 va) as Rva.
    assert (Hbv: bv_unsigned (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm))) = Zmod.unsigned addr).
    { rewrite <- uint_bv'. unfold zero_extend'. change 34 with 34. erewrite uint_zext; [|lia|lia]. change (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)) with va. rewrite Hva, uint_to_mw. reflexivity. }
    assert (Hua: uint va = Zmod.unsigned addr) by (rewrite Hva, uint_to_mw; reflexivity).
    assert (Hb4: Zmod.unsigned addr + 2 <= 2 ^ 32).
    { rewrite <- Hua. change (2 ^ 32) with 4294967296 in *. lia. }
    pose proof (load_Z_mem2 mem (getMem (mpbase s)) addr z Hmr Hb4 Hl) as Hv.
    assert (Huz: uint data = z) by (rewrite Hd, Hbv; symmetry; exact Hv).
    assert (Hdv: extend_value u data = to_mw (g (Zmod.of_Z (2 ^ (8 * Z.of_nat 2)) z))).
    { rewrite <- Huz. symmetry. apply Hgv. }
    exists (sset st (ridx rd) (extend_value u data)).
    eexists. split; [exact Hrun|]. split.
    - exact Hex.
    - split.
      + exact (rel_upd st s (ridx rd) (extend_value u data) _ Hrel (ridx_range rd) Hdv).
      + clear -s. destruct (mpbase s) as [m0 mm]. destruct m0. reflexivity.
  Qed.

  Lemma ext_unsigned2 (dd: mword (8 * 2)) :
    to_mw (uInt16ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 2)) (uint dd))) = extend_value true dd.
  Proof.
    unfold extend_value. apply mword_eq_uint. rewrite uint_to_mw. unfold zero_extend'. erewrite uint_zext; [|lia|lia].
    change (uInt16ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 2)) (uint dd))) with (bits.of_Z 32 (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 2)) (uint dd)))).
    rewrite Zmod.unsigned_of_Z. rewrite Zmod.unsigned_of_Z.
    pose proof (bv_unsigned_in_range _ dd) as R. rewrite <- uint_bv' in R. unfold bv_modulus in R. cbn in R.
    rewrite Z2N.id in R by lia. change (Z.of_nat 2) with 2 in *. change (2 ^ (8 * 2)) with 65536 in *.
    change (2 ^ 32) with 4294967296. rewrite !Z.mod_small by lia. reflexivity.
  Qed.

  Lemma ext_signed2 (dd: mword (8 * 2)) :
    to_mw (int16ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 2)) (uint dd))) = extend_value false dd.
  Proof.
    unfold extend_value. cbv iota. rewrite br_ext.
    change (int16ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 2)) (uint dd))) with (bits.of_Z 32 (Zmod.signed (Zmod.of_Z (2 ^ (8 * Z.of_nat 2)) (uint dd)))).
    rewrite Zmod.signed_of_Z.
    unfold sint, to_mw. do 4 f_equal. unfold MachineWord.MachineWord.word_to_Z, bv_signed. rewrite uint_bv'. unfold bv_modulus. cbn. reflexivity.
  Qed.

  Theorem equiv_LH st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    exists st' s', runm (execute_LOAD imm rs1 rd false 2) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lh (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    exact (equiv_LOAD2 st mem s imm false int16ToReg rs1 rd reg z ext_signed2).
  Qed.

  Theorem equiv_LHU st mem (s: MPrivMachine) (imm: mword 12) (rs1 rd: regidx) (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> Aizelin.Sail.SailMemRel.mrel mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 2 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 2 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 2 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 2 = Some z ->
    exists st' s', runm (execute_LOAD imm rs1 rd true 2) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lhu (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    exact (equiv_LOAD2 st mem s imm true uInt16ToReg rs1 rd reg z ext_unsigned2).
  Qed.

End T.
