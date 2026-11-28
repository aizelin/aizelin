(** * Zicsr sur mscratch avec cadre (pas complet) : [InvM_CSR_340_reg_fr]

    [InvM_CSR_340_reg] et, en plus, le cadre : [PC], [nextPC], [minstret], [minstret_increment] inchangés côté Sail ; pc, pc suivant, mode, mémoire et adresses exécutables inchangés côté
    spécification.  Instance de [SailInvTbl.inv_CSR_reg_fr].

    Axiomes : ceux de [SailInvTbl] et [SailCsrInst]. *)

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
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrCause Aizelin.Sail.SailVecLemmas Aizelin.Sail.SailCsrPmpAddr Aizelin.Sail.SailCsrPmpLock
  Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailCsrPmpCfg Aizelin.Sail.SailCsrPmpCfgZ Aizelin.Sail.SailCsrPmpCfgReg
  Aizelin.Sail.SailCsrInst Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs
  Aizelin.Sail.SailInvTbl.
Import Defs.
Local Open Scope Z_scope.

Section InstI.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_340_reg_fr (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"340") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 832))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm. exact (inv_CSR_reg_fr (fun st : sstate => st mscratch) (fun (st: sstate) (v: mword 32) => supd st mscratch v)
      r_mscratch set_mscratch (fun _ _ => True) m340_hR (fun st cs v H _ => m340_hW st cs v H) m340_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"340") (fun (_: sstate) (v: mword 32) => v)
      m340_hRead (fun st v _ => m340_hWrite st v) m340_check m340_ext csr340_write_cb' csr340_read_cb' e340_344 e340_144
      832 Spec.CSR.MScratch m340_lookup m340_hGet m340_hSet m340_perm (fun st v => ltac:(cbv beta; repeat split; apply supd_other; discriminate)) op rs1 rd st s HI Hr Hp Hm (fun _ => I)).
  Qed.
End InstI.
