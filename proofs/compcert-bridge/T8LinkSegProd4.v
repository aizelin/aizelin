(** * T8 (point (c) d'EcallLink) : le crt0 du producteur sur la machine privilégiée, depuis [UEnv]

    [prod_crt0_priv] : pour une machine réelle [b] d'environnement utilisateur [UEnv c (getMem b) xa h] ([c = cfgP0]), de
    [pc] = 0x2000 et de début de cycle ([npc = pc + 4]), la machine privilégiée à métriques [G0 b mc h] ([mkMPrivMachine
    (mkMetricRiscvMachine b mc) (of_hw h) User]) exécute les trois pas du crt0 ([runN 3]) de façon déterministe ; son unique
    résultat a la même mémoire et les mêmes xaddrs que [b] et est en relation [Rpm DomU] avec un état réduit dont [pc],
    [npc], [ra], [sp] et les autres registres sont ceux de [crt0_steps] (ceux de [T8Prod.s0], par [prod_crt0]).
    Appuis : [start_rm] (T8LinkStart3), [uenv_prod_crt0] (T8LinkSegProd3), [segment_crt0_free] (T8LinkSegProd2). *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.MetricLogging riscv.Platform.Run riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.PrivPlatform processor.PmpSpec processor.CsrSpec
  processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Arguments det_run : simpl never.

Section Prod.
  Context {mmio_spec : MMIOSpec}.

  Theorem prod_crt0_priv (b : RiscvMachine.RiscvMachine) c h mc
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP0)
    (Hpc : RiscvMachine.getPc b = pcZ 0x2000) (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4)) :
    exists mp', det_run interp_action_priv (runN 3)
        (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) tt mp' /\
      same_base (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) mp' /\
      exists s', Rpm DomU (of_hw h) User (start s') mp' /\
        (pc s' = ZToReg (8192 + 8 + 16) /\ npc s' = ZToReg (8192 + 8 + 16) /\
         regs s' 1 = ZToReg (8192 + 12) /\ regs s' 2 = ZToReg (8192 + 16384) /\
         forall x, x <> 1 -> x <> 2 -> regs s' x = regs (reduce b) x).
  Proof.
    destruct (start_rm b c (RiscvMachine.getXAddrs b) h HU) as (Rm0 & _).
    destruct (uenv_prod_crt0 b c (RiscvMachine.getXAddrs b) h HU Hc) as (w0 & w1 & w2 & D0 & D1 & D2 & L0 & L1 & L2 & X0 & X1 & X2 & G0 & G1 & G2).
    assert (Hst : start (reduce b) = reduce b).
    { unfold start, reduce. cbn [pc]. rewrite <- Hnpc. reflexivity. }
    assert (Rp : Rpm DomU (of_hw h) User (start (reduce b)) (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User)).
    { rewrite Hst. refine (conj Rm0 (conj eq_refl eq_refl)). }
    assert (Hpcs : pc (reduce b) = ZToReg 8192) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    exact (segment_crt0_free DomU (of_hw h) User 8192 16384 16 ltac:(lia) ltac:(vm_compute; reflexivity) ltac:(lia)
             ltac:(vm_compute; reflexivity) ltac:(lia) (reduce b) (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) Hpcs Rp w0 w1 w2 D0 D1 D2 L0 L1 L2 X0 X1 X2 G0 G1 G2).
  Qed.
End Prod.

Print Assumptions prod_crt0_priv.
