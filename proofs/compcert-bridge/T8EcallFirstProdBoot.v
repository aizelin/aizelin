(** * T8 : transfert de [Rm] à la machine [m] de la trappe de [phaseS], sans [nextPc]

    [Rm_of_trap] : si [u] est la machine atteinte par le segment ([Rpm Dom cs User (start s) u]), si [TrapState h u t] et
    [TrapState h m t] (la machine [m] de [phaseS] / [ecall_exec] a la même trappe) et si les deux [pc] sont alignés, alors
    [Rm Dom (mkst (regs s) (pc s) (getNextPc m)) m] : mêmes registres, même [pc], même mémoire et domaine ; le [nextPc]
    de [m] n'est pas contraint par la trappe, on l'impose à l'état réduit. *)
From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Byte coqutil.Word.Bitwidth.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MinimalMMIO.
Require Import riscv.Spec.CSRField riscv.Spec.Machine.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelPhase.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8Kernel t8.T8TrapUniq t8.T8LinkPriv6.
Local Open Scope Z_scope.

Section Boot.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.

  Theorem Rm_of_trap Dom cs h s (u m t : MPrivMachine) :
    TrapState h u t -> TrapState h m t ->
    Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase u))) mod 4 = 0 ->
    Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase m))) mod 4 = 0 ->
    Rpm Dom cs User (start s) u ->
    Rm Dom (mkst (regs s) (pc s) (RiscvMachine.getNextPc (getMachine (mpbase m)))) (getMachine (mpbase m)).
  Proof.
    intros TU TM Hau Ham R.
    destruct R as ((R1 & R2 & R3 & R4 & R5) & _ & _).
    destruct (trapstate_same h u m t TU TM) as (Er & Em & Ex & El & Epc).
    assert (Epc' : RiscvMachine.getPc (getMachine (mpbase u)) = RiscvMachine.getPc (getMachine (mpbase m))).
    { apply Zmod.unsigned_inj.
      exact (eq_trans (eq_sym (land_m4 _ Hau)) (eq_trans Epc (land_m4 _ Ham))). }
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - intros r Hr. rewrite <- Er. exact (R1 r Hr).
    - rewrite <- Epc'. exact R2.
    - reflexivity.
    - rewrite <- Em. exact R4.
    - rewrite <- Em. exact R5.
  Qed.
End Boot.

Print Assumptions Rm_of_trap.
