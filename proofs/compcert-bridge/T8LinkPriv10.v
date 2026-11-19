(** * T8 (point (c) d'EcallLink) : [xs_runN_unique_s] (conservation dépendant de l'état) et [DetSteps XS]

    [xs_runN_unique_s] : comme [T8LinkPriv6.xs_runN_unique], mais la conservation de l'invariant [Hcons] reçoit, pour chaque
    pas, l'état réduit courant [s], la relation [Rpm (start s)], la fuite [LeakOKP] et le pas réduit gardé [stepGP] : c'est ce
    que les lemmes à écriture ([T8LinkPriv9.det_run1_priv_sw] ; [T8LinkSegMain4.code_inv_sw]) exigent.

    [detsteps_runN] : [det_run interp_action_priv (runN n) mp tt mp'] donne [DetSteps XS n mp mp'] pour le système de pas
    [KHwInv.XS] (la relation de pas de [ecall_exec_img]) : chaque [run1] est un pas [XS] déterministe, c'est
    [T8RunsToDet.DetSteps] ; il se compose avec [runsTo_det_exact] / [runsTo_det_exact_next]. *)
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
Require Import KCompile KHwInv.
Require Import riscv.Platform.FE310ExtSpec.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPrivG t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8RunsToDet.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section Unique_s.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Theorem xs_runN_unique_s Dom cs md (Inv: MPrivMachine -> Prop)
    (Hcons: forall i s mp mp1 P', Rpm Dom cs md (start s) mp -> Inv mp -> CodeAtP cs md mp i ->
       LeakOKP Dom cs md i (start s) -> stepGP Dom cs md i s P' ->
       det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp1 -> Inv mp1) l :
    forall s mp P, Rpm Dom cs md (start s) mp -> Inv mp -> segP Dom cs md l s mp P ->
    exists mp', det_run interp_action_priv (runN (length l)) mp tt mp' /\ Inv mp' /\
      exists s', Rpm Dom cs md (start s') mp' /\ P s' mp'.
  Proof.
    induction l as [|ins r IH]; intros s mp P R HI H.
    - exists mp. split; [|split; [exact HI | exists s; split; [exact R | exact H]]].
      cbn [length runN]. unfold det_run. cbn. split; reflexivity.
    - destruct ins; try (cbn [segP] in H; contradiction).
      match goal with x : InstructionI |- _ => rename x into i end.
      cbn [segP] in H. destruct H as (HC & Hleak & Hstep).
      destruct HC as (w & Hdec & HL & HX & Hg).
      destruct (det_run1_priv Dom cs md i w s mp _ R Hdec HL HX Hg Hleak Hstep) as (mp1 & Hd & s1 & R1 & Hnext).
      assert (HCP : CodeAtP cs md mp i) by (exact (ex_intro _ w (conj Hdec (conj HL (conj HX Hg))))).
      destruct (IH s1 mp1 P R1 (Hcons i s mp mp1 _ R HI HCP Hleak Hstep Hd) (Hnext mp1 Hd R1)) as (mp' & Hd' & HI' & s' & R' & HP).
      exists mp'. split; [|split; [exact HI' | exists s'; split; assumption]].
      cbn [length runN]. apply det_run_bind. exists tt, mp1. split; assumption.
  Qed.
End Unique_s.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Existing Instance FE310ExtSpec.FE310_mmio.

Section Steps.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Lemma detsteps_runN n : forall (mp mp' : MPrivMachine),
    det_run interp_action_priv (runN n) mp tt mp' -> DetSteps KHwInv.XS n mp mp'.
  Proof.
    induction n as [|n IH]; intros mp mp' H.
    - unfold det_run in H. cbn in H. destruct H as [_ <-]. apply DS0.
    - cbn [runN] in H. destruct (det_run_inv _ _ mp tt mp' H) as ([] & mp1 & Hd1 & H2).
      refine (DSS KHwInv.XS n mp mp1 mp' _ (IH mp1 mp' H2)).
      intros post. unfold KHwInv.XS, sat_step, mcomp_sat_priv.
      exact (det_interpret interp_action_priv _ mp tt mp1 Hd1 (fun _ => post) post).
  Qed.
End Steps.

Print Assumptions xs_runN_unique_s.
Print Assumptions detsteps_runN.
