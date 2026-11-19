(** * T8 : [DetSteps UStep] (phase utilisateur de [KernelPhase]) depuis [DetSteps XS] et le mode User

    [ustep_of_xs] : une suite déterministe de pas [XS] dont chaque état intermédiaire (avant le dernier pas) est en mode
    utilisateur est une suite déterministe de pas [KernelPhase.UStep].
    [detsteps_runN_ustep] : [det_run interp_action_priv (runN n) mp tt mp'] + mode User de chaque état intermédiaire
    donne [DetSteps UStep n mp mp'] (se compose avec [runsTo_det_exact]). *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec.
Require Import KCompile KHwInv.
Require Import riscv.Platform.FE310ExtSpec.
Require Import processor.KernelPhase.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPrivG t8.T8LinkPriv6 t8.T8LinkPriv7 t8.T8LinkPriv10 t8.T8RunsToDet.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Section U.
  Lemma ustep_of_xs n (a b : MPrivMachine) :
    DetSteps KHwInv.XS n a b ->
    (forall k m, (k < n)%nat -> DetSteps KHwInv.XS k a m -> mpmode m = User) ->
    DetSteps (KernelPhase.UStep) n a b.
  Proof.
    intros D. induction D as [s | n s s' s'' Hd D IH]; intros Hu.
    - apply DS0.
    - assert (Hm : mpmode s = User) by (apply (Hu 0%nat s); [lia | apply DS0]).
      refine (DSS _ n s s' s'' _ (IH _)).
      + intros post. split.
        * intros [_ H]. apply (proj1 (Hd post)). exact H.
        * intros H. split; [exact Hm | exact (proj2 (Hd post) H)].
      + intros k m Hk Dk. apply (Hu (S k) m); [lia|].
        refine (DSS _ k s s' m Hd Dk).
  Qed.

  Lemma detsteps_runN_ustep n (mp mp' : MPrivMachine) :
    det_run interp_action_priv (runN n) mp tt mp' ->
    (forall k m, (k < n)%nat -> DetSteps KHwInv.XS k mp m -> mpmode m = User) ->
    DetSteps (KernelPhase.UStep) n mp mp'.
  Proof.
    intros H Hu. apply ustep_of_xs; [exact (detsteps_runN n mp mp' H) | exact Hu].
  Qed.
End U.

Print Assumptions ustep_of_xs.
Print Assumptions detsteps_runN_ustep.
