(** * Conservation de [InvM] par les instructions de calcul, de branchement et de saut

    Pour chaque classe sans CSR dont l'équivalence est démontrée ([RTYPE], [ITYPE], [SHIFTIOP], [UTYPE], [MUL], [DIV], [REM], [BTYPE],
    [JAL], [JALR]) : mêmes hypothèses que l'équivalence plus [InvM st (mpcsrs s)] ; Sail et la spécification réussissent, les états
    finaux sont en relation et [InvM] est conservé.  Côté Sail, [nw] ([SailFrame]) donne [prot_same] ; côté spécification,
    [SailNoCsr] donne [mpcsrs s' = mpcsrs s].

    Axiomes : ceux de [SailEquiv], [SailEquivJump2] et [SailNoCsr]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailJump Aizelin.Sail.SailEquivJump Aizelin.Sail.SailEquivJump2
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailNoCsr.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).
  Local Notation rel2 := (@rel2 Mem Registers).

  Lemma finish_I (i: InstructionI) (st st': sstate) (s s': MPrivMachine) :
    prot_same st st' -> InvM st (mpcsrs s) ->
    exec_free (Execute.execute (IInstruction i)) s = ONormal tt s' -> InvM st' (mpcsrs s').
  Proof.
    intros Hs HI E. destruct (exec_free_I_csrs i s s' tt E) as [H _]. rewrite H. exact (invM_noncsr st st' _ Hs HI).
  Qed.

  Lemma finish_M (i: InstructionM) (st st': sstate) (s s': MPrivMachine) :
    prot_same st st' -> InvM st (mpcsrs s) ->
    exec_free (Execute.execute (MInstruction i)) s = ONormal tt s' -> InvM st' (mpcsrs s').
  Proof.
    intros Hs HI E. destruct (exec_free_M_csrs i s s' tt E) as [H _]. rewrite H. exact (invM_noncsr st st' _ Hs HI).
  Qed.

  Theorem InvM_RTYPE st s r2 r1 rd op : InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (execute_RTYPE r2 r1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (spec_rtype op (ridx rd) (ridx r1) (ridx r2))) s = ONormal tt s' /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros HI Hrel. destruct (equiv_RTYPE st s r2 r1 rd op Hrel) as (st' & s' & R & E & Hr).
    exists st', s'. refine (conj R (conj E (conj Hr _))).
    exact (finish_I _ st st' s s' (nw_run _ st st' _ (nw_RTYPE r2 r1 rd op) R) HI E).
  Qed.

  Theorem InvM_ITYPE st s imm r1 rd op : InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (execute_ITYPE imm r1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (spec_itype op (ridx rd) (ridx r1) (sint imm))) s = ONormal tt s' /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros HI Hrel. destruct (equiv_ITYPE st s imm r1 rd op Hrel) as (st' & s' & R & E & Hr).
    exists st', s'. refine (conj R (conj E (conj Hr _))).
    exact (finish_I _ st st' s s' (nw_run _ st st' _ (nw_ITYPE imm r1 rd op) R) HI E).
  Qed.

  Theorem InvM_SHIFTIOP st s sh r1 rd op : InvM st (mpcsrs s) -> rel st s -> uint sh < 32 ->
    exists st' s', run (execute_SHIFTIOP sh r1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (spec_stype op (ridx rd) (ridx r1) (uint sh))) s = ONormal tt s' /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros HI Hrel Hsh. destruct (equiv_SHIFTIOP st s sh r1 rd op Hrel Hsh) as (st' & s' & R & E & Hr).
    exists st', s'. refine (conj R (conj E (conj Hr _))).
    exact (finish_I _ st st' s s' (nw_run _ st st' _ (nw_SHIFTIOP sh r1 rd op) R) HI E).
  Qed.

  Theorem InvM_UTYPE st s imm rd op : InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (execute_UTYPE imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (spec_utype op (ridx rd) (uimm imm))) s = ONormal tt s' /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros HI Hrel. destruct (equiv_UTYPE st s imm rd op Hrel) as (st' & s' & R & E & Hr).
    exists st', s'. refine (conj R (conj E (conj Hr _))).
    exact (finish_I _ st st' s s' (nw_run _ st st' _ (nw_UTYPE imm rd op) R) HI E).
  Qed.

  Theorem InvM_MUL st s r2 r1 rd k : InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (execute_MUL r2 r1 rd (sail_mo k)) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (spec_mul k (ridx rd) (ridx r1) (ridx r2))) s = ONormal tt s' /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros HI Hrel. destruct (equiv_MUL st s r2 r1 rd k Hrel) as (st' & s' & R & E & Hr).
    exists st', s'. refine (conj R (conj E (conj Hr _))).
    exact (finish_M _ st st' s s' (nw_run _ st st' _ (nw_MUL r2 r1 rd (sail_mo k)) R) HI E).
  Qed.

  Theorem InvM_DIV st s r2 r1 rd u : InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (execute_DIV r2 r1 rd u) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (spec_div_i u (ridx rd) (ridx r1) (ridx r2))) s = ONormal tt s' /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros HI Hrel. destruct (equiv_DIV st s r2 r1 rd u Hrel) as (st' & s' & R & E & Hr).
    exists st', s'. refine (conj R (conj E (conj Hr _))).
    exact (finish_M _ st st' s s' (nw_run _ st st' _ (nw_DIV r2 r1 rd u) R) HI E).
  Qed.

  Theorem InvM_REM st s r2 r1 rd u : InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (execute_REM r2 r1 rd u) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (spec_rem_i u (ridx rd) (ridx r1) (ridx r2))) s = ONormal tt s' /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros HI Hrel. destruct (equiv_REM st s r2 r1 rd u Hrel) as (st' & s' & R & E & Hr).
    exists st', s'. refine (conj R (conj E (conj Hr _))).
    exact (finish_M _ st st' s s' (nw_run _ st st' _ (nw_REM r2 r1 rd u) R) HI E).
  Qed.

  Theorem InvM_BTYPE st s imm rs2 rs1 op : InvM st (mpcsrs s) -> rel2 st s ->
    (sail_bop op (sget st (ridx rs1)) (sget st (ridx rs2)) = true ->
     uint (add_vec (st PC) (sign_extend' 32 imm)) mod 4 = 0) ->
    exists st' s', run (execute_BTYPE imm rs2 rs1 op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (spec_btype op (ridx rs1) (ridx rs2) (sint imm))) s = ONormal tt s' /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros HI Hrel Hal. destruct (equiv_BTYPE st s imm rs2 rs1 op Hrel Hal) as (st' & s' & R & E & Hr).
    exists st', s'. refine (conj R (conj E (conj Hr _))).
    exact (finish_I _ st st' s s' (nw_run _ st st' _ (nw_BTYPE imm rs2 rs1 op) R) HI E).
  Qed.

  Local Open Scope alu_scope.
  Theorem InvM_JAL st s imm rd : InvM st (mpcsrs s) -> rel2 st s -> snpc s = spc s + ZToReg 4 ->
    (uint (add_vec (st PC) (sign_extend' 32 imm)) mod 4 = 0)%Z ->
    exists st' s', run (execute_JAL imm rd) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (IInstruction (Jal (ridx rd) (sint imm)))) s = ONormal tt s' /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros HI Hrel Hn Hal. destruct (equiv_JAL st s imm rd Hrel Hn Hal) as (st' & s' & R & E & Hr).
    exists st', s'. refine (conj R (conj E (conj Hr _))).
    exact (finish_I _ st st' s s' (nw_run _ st st' _ (nw_JAL imm rd) R) HI E).
  Qed.

  Theorem InvM_JALR st s imm rs1 rd : InvM st (mpcsrs s) -> rel2 st s -> snpc s = spc s + ZToReg 4 ->
    (uint (jalr_target (sget st (ridx rs1)) imm) mod 4 = 0)%Z ->
    exists st' s', run (execute_JALR imm rs1 rd) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (IInstruction (Jalr (ridx rd) (ridx rs1) (sint imm)))) s = ONormal tt s' /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros HI Hrel Hn Hal. destruct (equiv_JALR st s imm rs1 rd Hrel Hn Hal) as (st' & s' & R & E & Hr).
    exists st', s'. refine (conj R (conj E (conj Hr _))).
    exact (finish_I _ st st' s s' (nw_run _ st st' _ (nw_JALR imm rs1 rd) R) HI E).
  Qed.
End T.
