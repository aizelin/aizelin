(** * T8 : de [ModeChain] à l'hypothèse « états [DetSteps XS] en mode utilisateur » d'[ecall_link_prod]

    [modeRun_of_chain] : [det_run (runN n) mp tt mp'] et [ModeChain md n mp] donnent :
    pour tout [k < n] et tout [m] avec [DetSteps XS k mp m], [mpmode m = md]. *)
From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.FE310ExtSpec.
Require Import processor.PrivPlatform.
Require Import KCompile KHwInv.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8RunsToDet t8.T8LinkSegModes.
Import ListNotations.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Lemma modeRun_of_chain md n (mp mp' : MPrivMachine) :
  det_run interp_action_priv (runN n) mp tt mp' -> ModeChain md n mp ->
  forall k m, (k < n)%nat -> DetSteps KHwInv.XS k mp m -> mpmode m = md.
Proof.
  intros D H k m Hk Dk.
  replace n with (k + (n - k))%nat in D by lia.
  destruct (runN_split k (n - k) mp mp' D) as (b & D1 & _).
  pose proof (detsteps_runN k mp b D1) as DS.
  pose proof (DetSteps_fun _ _ _ _ _ Dk DS) as E. subst m.
  exact (H k b Hk D1).
Qed.

Print Assumptions modeRun_of_chain.
