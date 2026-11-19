(** * T8 (point (c) d'EcallLink) : le premier [ecall] du consommateur (de [sys_recv]), du reset utilisateur à [Rm]/[Rz]

    [ecall1_link_core_cons] : comme [T8EcallFirstProd.ecall1_link_core] avec [segment_main_cons] (11 pas, [pc] 0x3000 à 0x3064),
    [UEnv c … h] avec [c = cfgP1] et [UT (G0 b mc h) Q].  Mêmes conclusions : [Q t], [TrapState h (sP mu mcu …) t],
    [Rm DomU (start s') mu] et [Rz s']. *)
From Coq Require Import ZArith List Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad riscv.Utility.runsToNonDet.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.CSRField.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.FE310ExtSpec.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelPhase processor.KernelUT processor.KernelUProd processor.KernelProgs processor.KernelPmpProc processor.PmpSpec.
Require Import KCompile KHwInv.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8RunsToDet t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11
  t8.T8TrapEntry t8.T8EcallStep t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain5 t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallFirstProd t8.T8LinkConsB t8.T8LinkConsC1 t8.T8LinkConsC2 t8.T8LinkConsC3.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Section FirstC.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Theorem ecall1_link_core_cons (b : RiscvMachine.RiscvMachine) c h mc (Q : MPrivMachine -> Prop)
    (Hok : @hw_ok 32 h)
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP1)
    (Hpc : RiscvMachine.getPc b = pcZ 0x3000)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4))
    (HUT : UT (sP b mc (of_hw h) User) Q) (HQm : forall v, Q v -> mpmode v = Machine) :
    exists s' mu mcu t,
      DetSteps KHwInv.XS 11 (sP b mc (of_hw h) User) (sP mu mcu (of_hw h) User) /\
      Q t /\ TrapState h (sP mu mcu (of_hw h) User) t /\ Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (start s') mu /\ Rz s' /\
      RiscvMachine.getPc mu = ZToReg 0x3064.
  Proof.
    destruct (segment_main_cons b c h mc HU Hc Hpc Hnpc) as (mp' & s' & Hd & HMC & Hinv & R & Hpc' & _ & Hz & _).
    destruct (mp_as_sP DomU h _ mp' R) as (mu & mcu & Hmp). subst mp'.
    pose proof (detsteps_runN 11 _ _ Hd) as DS.
    pose proof (modeRun_of_chain User 11 _ _ Hd HMC) as HU11.
    assert (Hpcm : RiscvMachine.getPc (getMachine (mpbase (sP mu mcu (of_hw h) User))) = ZToReg 0x3064).
    { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp & _). cbn [pc start] in Hpp. exact (eq_trans (eq_sym Hpp) Hpc'). }
    destruct (ufetchable_ecall_cons b c h _ HU Hc Hinv Hpcm) as (Hf & Hal).
    cbn in Hf, Hal.
    destruct (ecall_step (width := 32) (Hw := eq_refl) mu mcu h Hok Hf) as (t & Hstep & TSu).
    assert (HUs : forall post, UStep (sP mu mcu (of_hw h) User) post <-> post t).
    { intros post. exact (ustep_of_xs_det (sP mu mcu (of_hw h) User) t post eq_refl Hstep). }
    assert (Hmt : mpmode t = Machine).
    { destruct TSu as (c0 & i0 & m1 & mc1 & _ & _ & _ & _ & _ & Ht & _). rewrite Ht. reflexivity. }
    assert (DU : DetSteps UStep 11 (sP b mc (of_hw h) User) (sP mu mcu (of_hw h) User)).
    { exact (ustep_of_xs 11 _ _ DS HU11). }
    pose proof (trap_entry_phase Q 11 _ _ t HUT DU HUs Hmt HQm) as Qt.
    exists s', mu, mcu, t. refine (conj DS (conj Qt (conj TSu _))).
    destruct R as (Rm0 & _). exact (conj Rm0 (conj Hz Hpcm)).
  Qed.
End FirstC.

Print Assumptions ecall1_link_core_cons.
