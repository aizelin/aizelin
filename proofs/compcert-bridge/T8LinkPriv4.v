(** * T8 (point (c) d'EcallLink) : [run1] sur la machine privilégiée à métriques est déterministe

    [det_run1_priv] : version « un cycle priv » de [T8LinkDetR.det_run1] : pour une machine privilégiée à métriques [mp]
    en relation [Rpm] avec l'état réduit [start s], dont le mot au [pc] est l'encodage d'une instruction entière [i]
    (adresse exécutable, PMP qui laisse passer la lecture de fetch du mot), avec le programme de fuite qui ne lit que des
    registres et le pas réduit [execute i] gardé (gardes [iaG] et PMP [GrdP] de chaque accès), le programme [run1] est
    déterministe sur la machine privilégiée ([det_run] pour [interp_action_priv]) et son unique résultat est en relation
    [Rpm] avec un état réduit [start s'] qui vérifie [P]. *)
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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkDetM t8.T8LinkDetR t8.T8LinkPriv t8.T8LinkPriv2 t8.T8LinkPriv3.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section DetP4.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation RM := (@RiscvMachine 32 Regs Mem _).
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  (** Composition : une action déterministe puis la suite. *)
  Lemma dea (Q: unit -> MPrivMachine -> Prop) (a: @action 32 _) (k: result a -> Mt unit) mp r1 mp1 :
    DetAct interp_action_priv a mp r1 mp1 ->
    (exists r mp', det_run interp_action_priv (k r1) mp1 r mp' /\ Q r mp') ->
    exists r mp', det_run interp_action_priv (free.act a k) mp r mp' /\ Q r mp'.
  Proof.
    intros Hd (r & mp' & Hr & HQ). exists r, mp'. split; [|exact HQ].
    cbn [det_run]. exists r1, mp1. split; assumption.
  Qed.

  (** Composition : un programme déterministe puis la suite. *)
  Lemma deb {A} (Q: unit -> MPrivMachine -> Prop) (p: Mt A) (f: A -> Mt unit) mp :
    (exists r1 mp1, det_run interp_action_priv p mp r1 mp1 /\
       exists r mp', det_run interp_action_priv (f r1) mp1 r mp' /\ Q r mp') ->
    exists r mp', det_run interp_action_priv (free.bind p f) mp r mp' /\ Q r mp'.
  Proof.
    intros (r1 & mp1 & Hp & r & mp' & Hf & HQ). exists r, mp'. split; [|exact HQ].
    apply det_run_bind. exists r1, mp1. split; assumption.
  Qed.

  Theorem det_run1_priv Dom cs md i (w: W) s (mp: MPrivMachine) P :
    Rpm Dom cs md (start s) mp ->
    decode RV32IM (Zmod.unsigned w) = IInstruction i ->
    coqutil.Map.Memory.load_Z (getMem (getMachine (mpbase mp))) (getPc (getMachine (mpbase mp))) 4 = Some (Zmod.unsigned w) ->
    isXAddr4 (getPc (getMachine (mpbase mp))) (getXAddrs (getMachine (mpbase mp))) ->
    pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned (getPc (getMachine (mpbase mp)))) 4 = true ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction i)) (start s) (fun _ s1 => s1 = start s) ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (@ExecuteI.execute Mt W _ _ _ _ i) (start s) (fun _ s1 => P (fin s1)) ->
    exists mp', det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp' /\
      exists s', Rpm Dom cs md (start s') mp' /\ P s'.
  Proof.
    intros R Hdec HL HX Hgate Hleak Hstep.
    pose proof R as R0. destruct R0 as (Rb & Hcs & Hmd).
    enough (Hmain : exists r mp', det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp r mp' /\
                (fun (_: unit) mp' => exists s', Rpm Dom cs md (start s') mp' /\ P s') r mp').
    { destruct Hmain as ([] & mp' & Hd & Hs). exists mp'. split; assumption. }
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
    exists tt, mpf. split; [exact Hdc|]. exists s'. split; assumption.
  Qed.
End DetP4.

Print Assumptions det_run1_priv.
