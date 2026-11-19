(** * WFI : retour de l'instruction, Sail contre spécification

    [equiv_WFI] : en privilège Machine, [execute_WFI] de Sail rend [Enter_Wait WAIT_WFI] sans toucher aucun registre,
    et la spécification ([Wfi] de riscv-coq) retire l'instruction sans effet.  Écart nommé : Sail met le cœur en
    attente d'une interruption ([Enter_Wait], puis [hart_state] au pas suivant), la spécification continue aussitôt ;
    l'ISA permet les deux (WFI peut se terminer immédiatement).  Ce fichier ne traite ni le mode U ni le mode S, ni
    l'état d'attente de Sail.

    Axiomes : aucun. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailEquivCsr
  Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailVecLemmas Aizelin.Sail.SailCsrPmpAddr Aizelin.Sail.SailCsrPmpLock
  Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailCsrPmpCfg Aizelin.Sail.SailCsrPmpCfgZ Aizelin.Sail.SailCsrPmpCfgReg
  Aizelin.Sail.SailCsrInst.
Import Defs.
Local Open Scope Z_scope.

Section Wfi.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma run_execute_WFI_M (st: sstate) : st cur_privilege = Machine ->
    run (execute_WFI tt) st = Some (Enter_Wait WAIT_WFI, st).
  Proof.
    intros Hp. unfold execute_WFI.
    assert (R: run (read_reg cur_privilege) st = Some (st cur_privilege, st)) by reflexivity.
    rewrite run_bind, R, Hp. reflexivity.
  Qed.

  Lemma exec_Wfi_M (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
    exec_free (Execute.execute (CSRInstruction Wfi)) s = ONormal tt s.
  Proof.
    intros Hm. destruct s as [b cs md]. destruct b as [m mt]. cbn in Hm. subst md. vm_compute. reflexivity.
  Qed.

  Theorem equiv_WFI (st: sstate) (s: MPrivMachine) : rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    run (execute_WFI tt) st = Some (Enter_Wait WAIT_WFI, st)
    /\ exec_free (Execute.execute (CSRInstruction Wfi)) s = ONormal tt s /\ rel st s.
  Proof.
    intros Hr Hp Hm. split; [exact (run_execute_WFI_M st Hp) | split; [exact (exec_Wfi_M s Hm) | exact Hr]].
  Qed.
End Wfi.
