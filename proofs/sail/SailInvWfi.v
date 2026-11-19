(** * WFI : [InvM] conservé

    [InvM_WFI] : en privilège Machine, [execute_WFI] de Sail rend [Enter_Wait WAIT_WFI] sans toucher aucun registre et la spécification retire
    l'instruction sans effet : [InvM] est conservé trivialement.  Ce que fait le pas de Sail après [Enter_Wait] (écriture de [hart_state],
    registre non protégé ; sortie de l'attente) n'est pas traité ici : voir le §5 bis du cadrage.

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
  Aizelin.Sail.SailCsrInst Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailWfi.
Import Defs.
Local Open Scope Z_scope.

Section InvWfi.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_WFI (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    run (execute_WFI tt) st = Some (Enter_Wait WAIT_WFI, st)
    /\ exec_free (Execute.execute (CSRInstruction Wfi)) s = ONormal tt s /\ InvM st (mpcsrs s).
  Proof.
    intros HI Hp Hm. split; [exact (run_execute_WFI_M st Hp) | split; [exact (exec_Wfi_M s Hm) | exact HI]].
  Qed.
End InvWfi.
