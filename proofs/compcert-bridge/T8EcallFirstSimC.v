(** * T8 : le contrat de l'[ecall] du consommateur côté simulation, à l'état [s'] du segment réel

    Pendant de [T8EcallFirstSim] : [cons_ecall_sim_real] (pour [UEnv c … h] au [pc] 0x3000, l'état réduit
    [fold_left redS cons11 (reduce b)] vérifie [Rz] et, sous [ecall_contract_at] avec la valeur [ZToReg nn] rendue par
    [sys_recv], le retour de [recv_code] mène à l'état de CompCert [PostC nn]) et [cons_first_round_sim] (la mémoire [mC m0] est
    [Confined] : [T8Cons.Vinv_C], [T8Conf.confined_prod]/[confined_cons] ; le contrat du noyau [ecall_contract_conf] donne donc le
    retour du segment). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import processor.KernelProgs processor.KernelUProd processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUSysR.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Run2 t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8ExtConf t8.T8RzRun2.
Require Import t8.T8StepsRed t8.T8SegI t8.T8FirstSegC t8.T8LinkStart3 t8.T8Conf t8.T8End.
Require Import t8.T8Consumer t8.T8Cons.
Require Import compcert.lib.Integers compcert.common.Globalenvs compcert.common.Memory.
Import ListNotations.
Local Open Scope Z_scope.

Section Real.
  Context {mmio_spec : MMIOSpec}.

  Theorem cons_ecall_sim_real (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0)
    (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hpc : RiscvMachine.getPc b = pcZ 0x3000) (nn : Int.int) :
    Rz (fredS cons11 (reduce b)) /\
    forall s1, ecall_contract_at (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) (T8Cons.mC m0)
                 (fredS cons11 (reduce b)) (ZToReg (Int.unsigned nn)) s1 ->
      T8Sim.step (Addi 10 11 0) s1 (fun s2 => T8Sim.step (Jalr 0 1 0) s2 (PostC Hp m0 nn)).
  Proof.
    destruct (start_rm b c xa h HU) as (_ & Hz).
    assert (Hpcs : pc (reduce b) = ZToReg 12288) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    exact (cons_ecall_sim_from_reset Hp m0 Hm0 nn (reduce b) Hpcs Hz).
  Qed.

  Print Assumptions cons_ecall_sim_real.

  Theorem cons_first_round_sim (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0)
    (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hpc : RiscvMachine.getPc b = pcZ 0x3000) (nn : Int.int) (w : W) (s2 : st)
    (Hw : w = ZToReg (Int.unsigned nn))
    (Hk : ecall_contract_conf (Confined (fun a => OwnSt cfgP1 a \/ CodeReg a)
                                 (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr))
            (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr)
            (fredS cons11 (reduce b)) w s2) :
    T8Sim.step (Addi 10 11 0) s2 (fun s3 => T8Sim.step (Jalr 0 1 0) s3 (PostC Hp m0 nn)).
  Proof.
    destruct (cons_ecall_sim_real Hp m0 Hm0 b c xa h HU Hpc nn) as (_ & Hs).
    apply Hs. rewrite <- Hw.
    exact (ecall_contract_at_of_conf _ _ _ _ _ _ (T8Conf.confined_cons Hp (T8Cons.mC m0) (T8Cons.Vinv_C Hp m0 Hm0)) Hk).
  Qed.

  Print Assumptions cons_first_round_sim.
End Real.
