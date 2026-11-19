From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans.
Require Import Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemPmaS Aizelin.Sail.SailMemWrite Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemRam2 Aizelin.Sail.SailMemChecked2 Aizelin.Sail.SailMemAccess2.
Import Defs.
Local Open Scope Z_scope.
Local Open Scope Z_scope.

(** * Chargements : [execute_LOAD] pour deux octets (LH, LHU)

    [runm_execute_LOAD2] : [execute_LOAD imm rs1 rd u 2] réussit dans [runm] ([RETIRE_SUCCESS]), laisse la mémoire
    inchangée et ne modifie que [rd], qui reçoit [extend_value u data] (extension de zéro si [u], de signe sinon), où
    [uint data] est le mot little-endian des octets de la mémoire à l'adresse [rs1 + imm].  Hypothèses : celles de
    [SailMemAccess2.runm_vmem_read2] (privilège Machine, [MPRV] = 0, adresse alignée sur la largeur, seize [pmpcfg] à
    A = OFF, région PMA lisible, [htif_tohost_base = None]).

    Axiomes : seulement [rv32d.plat_term_write] (liste [axiomes-modele.txt]). *)

Lemma runm_execute_LOAD2 (imm: mword 12) (u: bool) (rs1 rd: regidx) (st: sstate) (mem: pmem) (reg: PMA_Region) :
  let off := sign_extend' 32 imm in
  st cur_privilege = Machine ->
  eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
  uint (add_vec (sget st (ridx rs1)) off) mod 2 = 0 ->
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 2 = Some reg ->
  (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
  is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 2 = true -> st htif_tohost_base = None ->
  exists data: mword (8 * 2), uint data = memval_nat mem (bv_unsigned (zero_extend' 34 (add_vec (sget st (ridx rs1)) off))) 2 /\
    runm (execute_LOAD imm rs1 rd u 2) (st, mem) = Some (RETIRE_SUCCESS, (sset st (ridx rd) (extend_value u data), mem)).
Proof.
  intros off Hc Hmp Hal Hp Hm Hr Hpal Hh.
  destruct (runm_vmem_read2 rs1 off st mem reg Hc Hmp Hal Hp Hm Hr Hpal Hh) as [d [Hd Hv]].
  exists d. split; [exact Hd|].
  subst off. unfold execute_LOAD. cbv zeta.
  rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (run_assert_prime (Z.leb 2 xlen_bytes) _ st eq_refl)). cbv beta iota.
  rewrite runm_bind. rewrite Hv. cbv beta iota.
  unfold bind0. rewrite runm_bind. rewrite (run_to_runm _ _ _ _ mem (wX_bits_run rd _ st)). cbv beta iota.
  reflexivity.
Qed.
