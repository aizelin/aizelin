(** * T8 (point (c) d'EcallLink) : [det_run1_priv] pour une instruction sans écriture : mémoire et xaddrs conservés

    [det_run1_priv_ns] : les hypothèses et la conclusion de [T8LinkPriv4.det_run1_priv], plus [uses_nostore] pour le programme
    de fuite et le pas [execute i] (aucune primitive d'écriture), et en conclusion [same_base mp mp'] : l'unique machine
    d'arrivée a la même mémoire et les mêmes xaddrs que la machine de départ (T8LinkPriv7.v). *)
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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkDetM t8.T8LinkDetR t8.T8LinkPriv t8.T8LinkPriv2
  t8.T8LinkPriv3 t8.T8LinkPriv4 t8.T8LinkPriv7.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section DetP8.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Theorem det_run1_priv_ns Dom cs md i (w: W) s (mp: MPrivMachine) P :
    Rpm Dom cs md (start s) mp ->
    decode RV32IM (Zmod.unsigned w) = IInstruction i ->
    coqutil.Map.Memory.load_Z (getMem (getMachine (mpbase mp))) (getPc (getMachine (mpbase mp))) 4 = Some (Zmod.unsigned w) ->
    isXAddr4 (getPc (getMachine (mpbase mp))) (getXAddrs (getMachine (mpbase mp))) ->
    pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned (getPc (getMachine (mpbase mp)))) 4 = true ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction i)) (start s) (fun _ s1 => s1 = start s) ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (@ExecuteI.execute Mt W _ _ _ _ i) (start s) (fun _ s1 => P (fin s1)) ->
    uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction i)) ->
    uses_nostore (@ExecuteI.execute Mt W _ _ _ _ i) ->
    exists mp', det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp' /\ same_base mp mp' /\
      exists s', Rpm Dom cs md (start s') mp' /\ P s'.
  Proof.
    intros R Hdec HL HX Hgate Hleak Hstep HNL HNS.
    pose proof R as R0. destruct R0 as (Rb & Hcs & Hmd).
    enough (Hmain : exists r mp', det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp r mp' /\
                (fun (_: unit) mp' => same_base mp mp' /\ exists s', Rpm Dom cs md (start s') mp' /\ P s') r mp').
    { destruct Hmain as ([] & mp' & Hd & Hs). exists mp'. split; [exact Hd | exact Hs]. }
    destruct mp as [mm csrs mode]. destruct mm as [b metrics]. cbn [mpbase mpcsrs mpmode getMachine] in *.
    subst csrs mode.
    destruct b as [bregs bpc bnpc bmem bxa blog btr].
    cbn [getRegs getPc getNextPc getMem getXAddrs getLog getMachine getMetrics] in HL, HX, Hgate, Rb.
    unfold riscv.Platform.Run.run1. cbn [free.bind].
    eapply dea; [eapply det_act_priv; [exact I | exact I | apply det_getpc] |]. cbn.
    eapply dea; [eapply det_act_priv; [exact I | exact I | apply det_leak] |]. cbn.
    eapply dea.
    { eapply det_act_priv; [exact I | exact Hgate | ].
      apply det_loadword; [intros _; exact HX | ].
      cbn. rewrite HL. cbn. rewrite Zmod.of_Z_unsigned. reflexivity. }
    cbn [free.bind]. cbv beta zeta.
    match goal with |- context [decode RV32IM ?z] =>
      let E := fresh "E" in assert (E: decode RV32IM z = IInstruction i) by exact Hdec; rewrite E end.
    eapply deb.
    lazymatch goal with |- exists r1 mp1, det_run _ _ ?m _ _ /\ _ => set (mp3 := m) end.
    assert (R3 : Rpm Dom cs md (start s) mp3).
    { unfold Rpm, mp3. cbn. refine (conj _ (conj eq_refl eq_refl)). exact (Rm_leak Dom (start s) _ (Some (fetchInstr bpc)) Rb). }
    destruct (det_run_restriction_priv_metric Dom cs md _ _ (start s) mp3 _ R3 Hleak) as (ev & s1 & mp4 & Hdl & R4 & ->).
    exists ev, mp4. split; [exact Hdl|].
    eapply dea; [eapply det_act_priv; [exact I | exact I | apply det_leak] |]. cbn.
    lazymatch goal with |- exists r mp', det_run _ _ ?m _ _ /\ _ => set (mp5 := m) end.
    destruct R4 as (R4m & Hc4 & Hm4).
    assert (R5 : Rpm Dom cs md (start s) mp5).
    { unfold Rpm, mp5. cbn. refine (conj _ (conj Hc4 Hm4)). exact (Rm_leak Dom (start s) _ ev R4m). }
    destruct (det_cycle_priv Dom cs md i s mp5 P R5 Hstep) as (mpf & Hdc & s' & R' & HP).
    assert (Hb3 : same_base (mkMPrivMachine (mkMetricRiscvMachine
      {| getRegs := bregs; getPc := bpc; getNextPc := bnpc; getMem := bmem; getXAddrs := bxa; getLog := blog; getTrace := btr |} metrics) cs md) mp3).
    { unfold same_base, mp3. cbn. split; reflexivity. }
    assert (Hb34 : same_base mp3 mp4) by exact (pres_run _ mp3 ev mp4 HNL Hdl).
    assert (Hb45 : same_base mp4 mp5).
    { unfold same_base, mp5. cbn. split; [apply mem_leak | apply xa_leak]. }
    assert (Hb5f : same_base mp5 mpf).
    { refine (pres_run _ mp5 tt mpf _ Hdc).
      apply uses_nostore_bind; [exact HNS|]. intros _. cbn [Machine.endCycleNormal uses_nostore nostore snd].
      split; [exact I | intros r; exact I]. }
    exists tt, mpf. split; [exact Hdc|].
    split.
    - exact (same_base_trans _ _ _ Hb3 (same_base_trans _ _ _ Hb34 (same_base_trans _ _ _ Hb45 Hb5f))).
    - exists s'. split; assumption.
  Qed.
End DetP8.

Print Assumptions det_run1_priv_ns.
