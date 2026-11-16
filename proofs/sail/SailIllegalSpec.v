(** * Écriture d'un CSR en lecture seule : côté spécification

    Les six instructions Zicsr qui écrivent un CSR dont les bits 11 et 10 valent 11 lèvent l'exception 2 (instruction
    illégale, [mtval] 0) : [OEarly], trap finalisé ([trap_result], [SailTrapSpec.v]). *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Utility.FreeMonad riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailSpec Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailMretSpec Aizelin.Sail.SailTrapSpec.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

  Lemma exec_perm_ro (c: Z) {A} (k: unit -> free _ _ A) (s: MPrivMachine) :
    bitSlice c 10 12 = 3 ->
    exists s', exec_free (Monads.Bind (checkPermissions true c) k) s = OEarly s' /\ trap_result s s' 2.
  Proof.
    intros H. cbv [checkPermissions]. rewrite exec_free_bind, exec_free_bind, ef_getPrivMode. cbv beta iota.
    rewrite H. cbv [Monads.when].
    assert (E : orb (orb (PrivMode_ltb (mpmode s) (decodePrivMode (bitSlice c 8 10))) (andb (Z.eqb 3 3) true))
                    (negb (ExecuteCSR.csr_exists c)) = true).
    { rewrite Bool.orb_true_iff. left. rewrite Bool.orb_true_iff. right. reflexivity. }
    rewrite E. cbv iota.
    destruct (exec_raise 2 s ltac:(lia) (trap_okb_raised 2 (regToZ_unsigned (spc s)) (mpcsrs s) ltac:(tauto))) as (s' & E1 & R).
    rewrite E1. exists s'. split; [reflexivity | exact R].
  Qed.

  Lemma exec_Csrrw_ro rd rs1 c (s: MPrivMachine) : bitSlice c 10 12 = 3 ->
    exists s', exec_free (Execute.execute (CSRInstruction (Csrrw rd rs1 c))) s = OEarly s' /\ trap_result s s' 2.
  Proof.
    intros H. change (Execute.execute (CSRInstruction (Csrrw rd rs1 c))) with (ExecuteCSR.execute (Csrrw rd rs1 c)).
    cbv [ExecuteCSR.execute]. apply exec_perm_ro. exact H.
  Qed.

  Lemma exec_Csrrwi_ro rd z c (s: MPrivMachine) : bitSlice c 10 12 = 3 ->
    exists s', exec_free (Execute.execute (CSRInstruction (Csrrwi rd z c))) s = OEarly s' /\ trap_result s s' 2.
  Proof.
    intros H. change (Execute.execute (CSRInstruction (Csrrwi rd z c))) with (ExecuteCSR.execute (Csrrwi rd z c)).
    cbv [ExecuteCSR.execute]. apply exec_perm_ro. exact H.
  Qed.

  Lemma exec_Csrrs_ro rd rs1 c (s: MPrivMachine) : bitSlice c 10 12 = 3 -> Z.eqb rs1 0 = false ->
    exists s', exec_free (Execute.execute (CSRInstruction (Csrrs rd rs1 c))) s = OEarly s' /\ trap_result s s' 2.
  Proof.
    intros H Hr. change (Execute.execute (CSRInstruction (Csrrs rd rs1 c))) with (ExecuteCSR.execute (Csrrs rd rs1 c)).
    cbv [ExecuteCSR.execute]. rewrite Hr. cbn [negb]. apply exec_perm_ro. exact H.
  Qed.

  Lemma exec_Csrrc_ro rd rs1 c (s: MPrivMachine) : bitSlice c 10 12 = 3 -> Z.eqb rs1 0 = false ->
    exists s', exec_free (Execute.execute (CSRInstruction (Csrrc rd rs1 c))) s = OEarly s' /\ trap_result s s' 2.
  Proof.
    intros H Hr. change (Execute.execute (CSRInstruction (Csrrc rd rs1 c))) with (ExecuteCSR.execute (Csrrc rd rs1 c)).
    cbv [ExecuteCSR.execute]. rewrite Hr. cbn [negb]. apply exec_perm_ro. exact H.
  Qed.

  Lemma exec_Csrrsi_ro rd z c (s: MPrivMachine) : bitSlice c 10 12 = 3 -> Z.eqb z 0 = false ->
    exists s', exec_free (Execute.execute (CSRInstruction (Csrrsi rd z c))) s = OEarly s' /\ trap_result s s' 2.
  Proof.
    intros H Hr. change (Execute.execute (CSRInstruction (Csrrsi rd z c))) with (ExecuteCSR.execute (Csrrsi rd z c)).
    cbv [ExecuteCSR.execute]. rewrite Hr. cbn [negb]. apply exec_perm_ro. exact H.
  Qed.

  Lemma exec_Csrrci_ro rd z c (s: MPrivMachine) : bitSlice c 10 12 = 3 -> Z.eqb z 0 = false ->
    exists s', exec_free (Execute.execute (CSRInstruction (Csrrci rd z c))) s = OEarly s' /\ trap_result s s' 2.
  Proof.
    intros H Hr. change (Execute.execute (CSRInstruction (Csrrci rd z c))) with (ExecuteCSR.execute (Csrrci rd z c)).
    cbv [ExecuteCSR.execute]. rewrite Hr. cbn [negb]. apply exec_perm_ro. exact H.
  Qed.
End T.
