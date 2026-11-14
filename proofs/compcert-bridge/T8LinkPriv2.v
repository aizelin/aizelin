(** * T8 (point (c) d'EcallLink) : récurrence sur les programmes de la monade à métriques, machine privilégiée

    [det_run_restriction_priv_metric] : analogue, pour [interp_action_priv] sur [MPrivMachine], de
    [T8LinkDetR.det_run_restriction] : tout calcul de la monade libre à métriques qui réussit dans [ia] (avec les gardes
    de [iaG] et la garde PMP [GrdP] à chaque pas) est déterministe sur la machine privilégiée à métriques : il existe UN
    résultat et UN état d'arrivée, en relation [Rpm] avec l'état réduit, avec les mêmes CSR et le même mode.
    Appuis : [T8LinkDetR.detp] (la base) et [T8LinkPriv.det_act_priv] (la couche privilégiée). *)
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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkDetM t8.T8LinkDetR t8.T8LinkPriv.
Import ListNotations.
Local Open Scope Z_scope.

Section DetP2.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation RM := (@RiscvMachine 32 Regs Mem _).
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  (** Les six primitives de [ia] sont des primitives gardées de [prim_ok] ; leur garde PMP est [GrdP]. *)
  Lemma ia_prim_ok (a: @riscv_primitive 32 _) s P : ia a s P -> prim_ok a.
  Proof. destruct a; cbn [ia prim_ok]; intros H; try exact I; contradiction. Qed.

  Lemma grdp_gatep cs md (a: @riscv_primitive 32 _) s P : ia a s P -> GrdP cs md a -> GateP cs md a.
  Proof. destruct a; cbn [ia GrdP GateP]; intros H G; try exact G; try exact I; contradiction. Qed.

  Theorem det_run_restriction_priv_metric Dom cs md T (m: Mt T) :
    forall s (mp: MPrivMachine) P, Rpm Dom cs md s mp ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a)) m s P ->
    exists r s' mp', det_run interp_action_priv m mp r mp' /\ Rpm Dom cs md s' mp' /\ P r s'.
  Proof.
    induction m as [a k IH | x]; intros s mp P R Hi.
    - rewrite free.interp_act in Hi. destruct Hi as ((G & H) & GP).
      destruct R as (R & Hcs & Hmd).
      destruct (detp Dom (snd a) s (getMachine (mpbase mp)) _ R G H) as (r1 & s1 & b1 & Hd & R1 & HP).
      assert (Hg : GateP (mpcsrs mp) (mpmode mp) (snd a)) by (rewrite Hcs, Hmd; exact (grdp_gatep cs md _ _ _ H GP)).
      assert (Hdp := det_act_priv a mp r1 b1 (ia_prim_ok _ _ _ H) Hg Hd).
      set (mp1 := rewrap a mp (withBase b1 (mkPrivMachine (getMachine (mpbase mp)) (mpcsrs mp) (mpmode mp)))).
      assert (R2 : Rpm Dom cs md s1 mp1).
      { unfold Rpm, mp1, rewrap. cbn. exact (conj R1 (conj Hcs Hmd)). }
      destruct (IH r1 s1 mp1 P R2 HP) as (r & s' & mp' & Hr & R' & HP').
      exists r, s', mp'. split; [|split; assumption].
      cbn [det_run]. exists r1, mp1. split; assumption.
    - rewrite free.interp_ret in Hi. exists x, s, mp. cbn [det_run].
      split; [split; reflexivity | split; [exact R | exact Hi]].
  Qed.
End DetP2.

Print Assumptions det_run_restriction_priv_metric.
