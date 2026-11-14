(** * T8 (point (c) d'EcallLink) : un cycle privilégié à métriques est déterministe

    [det_cycle_priv] : [execute i] puis [endCycleNormal], dans la monade à métriques, sur la machine privilégiée.  Sous
    [Rpm] (début de cycle : [start s]) et le pas réduit [execute i] gardé (gardes [iaG] et PMP [GrdP]), l'exécution est
    déterministe ([det_run] pour [interp_action_priv]) et son unique résultat est en relation avec [fin s1] pour un
    état réduit [s'] qui vérifie la postcondition.  Appuis : [det_run_restriction_priv_metric] (T8LinkPriv2.v),
    [det_act_priv] (T8LinkPriv.v), [rc_fin] (T8LinkDetR.v). *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkDetM t8.T8LinkDetR t8.T8LinkPriv t8.T8LinkPriv2.
Import ListNotations.
Local Open Scope Z_scope.

Section DetP3.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation RM := (@RiscvMachine 32 Regs Mem _).
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Theorem det_cycle_priv Dom cs md i s (mp: MPrivMachine) P :
    Rpm Dom cs md (start s) mp ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (@ExecuteI.execute Mt W _ _ _ _ i) (start s) (fun _ s1 => P (fin s1)) ->
    exists mp', det_run interp_action_priv
      (free.bind (@ExecuteI.execute Mt W _ _ _ _ i) (fun _ => (Machine.endCycleNormal : Mt unit))) mp tt mp' /\
      exists s', Rpm Dom cs md (start s') mp' /\ P s'.
  Proof.
    intros R H.
    destruct (det_run_restriction_priv_metric Dom cs md _ _ (start s) mp _ R H) as (r & s1 & mp1 & Hd & R1 & HP).
    pose proof R1 as R1c. destruct R1c as (R1m & Hcs1 & Hmd1).
    eexists. split.
    - apply det_run_bind. exists r, mp1. split; [exact Hd|].
      cbn [Machine.endCycleNormal det_run].
      eexists. eexists. split.
      + eapply det_act_priv; [exact I | cbn; exact I | apply det_endcycle].
      + split; reflexivity.
    - exists (fin s1). split; [|exact HP].
      unfold Rpm. cbn. refine (conj _ (conj Hcs1 Hmd1)).
      exact (rc_fin Dom s1 _ R1m).
  Qed.
End DetP3.

Print Assumptions det_cycle_priv.
