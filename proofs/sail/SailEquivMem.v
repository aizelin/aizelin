(** * Équivalence du modèle Sail et de la spécification pour LW

    [equiv_LW] : pour un état Sail [st] avec mémoire d'octets [mem] et un état [s] de la spécification, en relation
    ([rel] : registres et pc ; [mrel] : mémoire), si le chargement du modèle Sail est dans le cas couvert par
    [SailMemAccess.runm_execute_LW] (privilège Machine, [MPRV] = 0, adresse alignée sur 4 octets, seize [pmpcfg] à
    A = OFF, région PMA lisible, [htif_tohost_base = None]) et si, côté spécification, la garde [pmp_gate Execute]
    accepte l'adresse sur 4 octets et [load_Z] rend [z] :

    - l'exécution de Sail ([execute_LOAD imm rs1 rd false 4] dans [runm]) réussit, mémoire inchangée ;
    - l'exécution de la spécification ([exec_free (Execute.execute (Lw rd rs1 imm))]) est normale ;
    - les états finaux sont en relation ([rel]) et la mémoire de la spécification est inchangée.

    L'adresse est celle de la spécification, [rs1 + imm] ; le lien [rel] donne celle de Sail.  [lw_value] : le mot lu
    par la spécification, étendu en signe sur 32 bits, vaut [memval_nat] (la valeur lue par [runm]).

    Restrictions : celles de [runm_execute_LW] et de [exec_loadw] ; ni mode U, ni PMP active, ni accès mal aligné.
    Le décodage (mot vers instruction) est dans [SailDec_LW].

    Axiomes : [functional_extensionality_dep] (comme les autres équivalences) et les fonctions du modèle
    [rv32d.plat_term_write], [rv32d.load_reservation] (liste [axiomes-modele.txt]). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailBits Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess Aizelin.Sail.SailSpecMem.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Lemma load_Z_mem (mem: pmem) (m: Mem) (a: W) (z: Z) :
    @Aizelin.Sail.SailMemRel.mrel Mem mem m -> Zmod.unsigned a + 4 <= 2 ^ 32 -> @coqutil.Map.Memory.load_Z 32 Mem m a 4 = Some z -> z = memval_nat mem (Zmod.unsigned a) 4.
  Proof.
    intros Hr Hb Hl. unfold coqutil.Map.Memory.load_Z in Hl.
    destruct (@coqutil.Map.Memory.load_bytes 32 Mem m a 4) as [bs|] eqn:E; [|discriminate]. injection Hl as <-.
    exact (load_bytes_mem mem m a bs 4 Hr (ltac:(lia)) E).
  Qed.

  Lemma lw_value (mem: pmem) (m: Mem) (a: W) (z: Z) :
    @Aizelin.Sail.SailMemRel.mrel Mem mem m -> Zmod.unsigned a + 4 <= 2 ^ 32 -> @coqutil.Map.Memory.load_Z 32 Mem m a 4 = Some z ->
    Zmod.unsigned (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z : w32) : W) = memval_nat mem (Zmod.unsigned a) 4.
  Proof.
    intros Hr Hb Hl. rewrite <- (load_Z_mem mem m a z Hr Hb Hl).
    pose proof (load_Z_bound m a 4 z Hl) as B.
    change (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) with (bits.of_Z 32 (Zmod.signed (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))).
    rewrite Zmod.signed_of_Z. rewrite Zmod.unsigned_of_Z.
    unfold Z.smodulo, Z.omodulo. change (2 ^ (8 * Z.of_nat 4)) with 4294967296 in *. change (2 ^ 32) with 4294967296. cbn [Z.quot]. change (4294967296 ÷ 2) with 2147483648. lia.
  Qed.

  Theorem equiv_LW st mem (s: MPrivMachine) imm rs1 rd (reg: PMA_Region) (z: Z) :
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    rel st s -> @Aizelin.Sail.SailMemRel.mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 ->
    (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 4 = Some z ->
    exists st' s', runm (execute_LOAD imm rs1 rd false 4) (st, mem) = Some (RETIRE_SUCCESS, (st', mem))
      /\ exec_free (Execute.execute (IInstruction (Lw (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s'
      /\ rel st' s' /\ getMem s'.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros off va addr Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: va = to_mw addr).
    { subst va addr off. rewrite G1, br_ext, br_add. reflexivity. }
    destruct (runm_execute_LW imm rs1 rd st mem reg Hc Hmp Hal Hp Hm Hr Hpal Hh) as [data [Hd Hrun]].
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
