(** * T8 (point (c) d'EcallLink) : [run1] d'un [sw] sur la machine privilégiée : ce qui change en mémoire

    [det_run1_priv_sw] : pour [i = Sw a b imm], sous les hypothèses de [T8LinkPriv8.det_run1_priv_ns] (sauf [uses_nostore]
    du pas) et en plus : les quatre octets de l'adresse [x = getr (start s) a + imm] sont dans le domaine [Dom], leur
    garde PMP d'écriture passe : le programme [run1] est déterministe sur la machine privilégiée et son unique résultat
    ne change la mémoire et les xaddrs de la machine qu'aux quatre adresses [x + i]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.Memory coqutil.Map.OfListWord coqutil.Word.LittleEndianList coqutil.Word.Bitwidth coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkDetM t8.T8LinkDetR t8.T8LinkPriv t8.T8LinkPriv2
  t8.T8LinkPriv3 t8.T8LinkPriv4 t8.T8LinkPriv7 t8.T8StoreOther t8.T8LinkSeg.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section DetP9.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Lemma gm_wm (m: Mem) (b: RiscvMachine) : getMem (withMem m b) = m. Proof. destruct b; reflexivity. Qed.
  Lemma gx_wx x (b: RiscvMachine) : getXAddrs (withXAddrs x b) = x. Proof. destruct b; reflexivity. Qed.
  Lemma gm_wx x (b: RiscvMachine) : getMem (withXAddrs x b) = getMem b. Proof. destruct b; reflexivity. Qed.
  Lemma gx_wm m (b: RiscvMachine) : getXAddrs (withMem m b) = getXAddrs b. Proof. destruct b; reflexivity. Qed.
  Lemma gm_up (b: RiscvMachine) : getMem (MinimalMMIO.updatePc b) = getMem b. Proof. destruct b; reflexivity. Qed.
  Lemma gx_up (b: RiscvMachine) : getXAddrs (MinimalMMIO.updatePc b) = getXAddrs b. Proof. destruct b; reflexivity. Qed.

  Lemma det_run_unique {T} (p: Mt T) : forall mp r1 m1 r2 m2,
    det_run interp_action_priv p mp r1 m1 -> det_run interp_action_priv p mp r2 m2 -> r1 = r2 /\ m1 = m2.
  Proof.
    induction p as [a k IH | x]; intros mp r1 m1 r2 m2 H1 H2.
    - unfold det_run in H1, H2. cbn in H1, H2. destruct H1 as (ra & ma & Da & H1). destruct H2 as (rb & mb & Db & H2).
      destruct (DetAct_unique _ _ _ _ _ _ _ Da Db) as [<- <-]. exact (IH ra ma r1 m1 r2 m2 H1 H2).
    - unfold det_run in H1, H2. cbn in H1, H2. destruct H1 as [-> <-]. destruct H2 as [<- <-]. split; reflexivity.
  Qed.

  Theorem det_run1_priv_sw Dom cs md ra rb imm (w: W) s (mp: MPrivMachine) P :
    Rpm Dom cs md (start s) mp ->
    decode RV32IM (Zmod.unsigned w) = IInstruction (Sw ra rb imm) ->
    coqutil.Map.Memory.load_Z (getMem (getMachine (mpbase mp))) (getPc (getMachine (mpbase mp))) 4 = Some (Zmod.unsigned w) ->
    isXAddr4 (getPc (getMachine (mpbase mp))) (getXAddrs (getMachine (mpbase mp))) ->
    pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned (getPc (getMachine (mpbase mp)))) 4 = true ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Sw ra rb imm))) (start s) (fun _ s1 => s1 = start s) ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a))
      (@ExecuteI.execute Mt W _ _ _ _ (Sw ra rb imm)) (start s) (fun _ s1 => P (fin s1)) ->
    uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Sw ra rb imm))) ->
    (forall i, (i < 4)%nat -> Dom (Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i)))) ->
    pmp_gate Execute cs md Store (regToZ_unsigned (Utility.add (getr (start s) ra) (ZToReg imm))) 4 = true ->
    0 <= ra < 32 -> 0 <= rb < 32 ->
    exists mp', det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp' /\
      (forall a, (forall i, (i < 4)%nat -> a <> Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i))) ->
         map.get (getMem (getMachine (mpbase mp'))) a = map.get (getMem (getMachine (mpbase mp))) a) /\
      (forall a, In a (getXAddrs (getMachine (mpbase mp))) ->
         (forall i, (i < 4)%nat -> a <> Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i))) ->
         In a (getXAddrs (getMachine (mpbase mp')))) /\
      exists s', Rpm Dom cs md (start s') mp' /\ P s'.
  Proof.
    intros R Hdec HL HX Hgate Hleak Hstep HNL Hdom Hgs Hra Hrb.
    pose proof R as R0. destruct R0 as (Rb & Hcs & Hmd).
    enough (Hmain : exists r mp', det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp r mp' /\
        (fun (_: unit) mp' =>
           (forall a, (forall i, (i < 4)%nat -> a <> Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i))) ->
              map.get (getMem (getMachine (mpbase mp'))) a = map.get (getMem (getMachine (mpbase mp))) a) /\
           (forall a, In a (getXAddrs (getMachine (mpbase mp))) ->
              (forall i, (i < 4)%nat -> a <> Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i))) ->
              In a (getXAddrs (getMachine (mpbase mp')))) /\
           exists s', Rpm Dom cs md (start s') mp' /\ P s') r mp').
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
      let E := fresh "E" in assert (E: decode RV32IM z = IInstruction (Sw ra rb imm)) by exact Hdec; rewrite E end.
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
    destruct (det_cycle_priv Dom cs md (Sw ra rb imm) s mp5 P R5 Hstep) as (mpf & Hdc & s' & R' & HP).
    (* la mémoire et les xaddrs de [mp5] sont ceux de [mp] *)
    assert (Hb3 : same_base (mkMPrivMachine (mkMetricRiscvMachine
      {| getRegs := bregs; getPc := bpc; getNextPc := bnpc; getMem := bmem; getXAddrs := bxa; getLog := blog; getTrace := btr |} metrics) cs md) mp3).
    { unfold same_base, mp3. cbn. split; reflexivity. }
    assert (Hb34 : same_base mp3 mp4) by exact (pres_run _ mp3 ev mp4 HNL Hdl).
    assert (Hb45 : same_base mp4 mp5).
    { unfold same_base, mp5. cbn. split; [apply mem_leak | apply xa_leak]. }
    destruct (same_base_trans _ _ _ Hb3 (same_base_trans _ _ _ Hb34 Hb45)) as [Hm5 Hx5].
    set (b5 := getMachine (mpbase mp5)) in *.
    (* l'adresse et la valeur du store *)
    assert (R5c := R5). destruct R5c as ((R51 & R52 & R53 & R54 & R55) & _ & _).
    assert (Hxr : MinimalMMIO.getReg (getRegs b5) ra = getr (start s) ra) by (symmetry; exact (R51 ra (conj (proj1 Hra) (proj2 Hra)))).
    set (xx := Utility.add (MinimalMMIO.getReg (getRegs b5) ra) (ZToReg imm)).
    set (vv := Zmod.of_Z 4294967296 (Zmod.unsigned (MinimalMMIO.getReg (getRegs b5) rb)) : Zmod 4294967296).
    assert (Hdom' : forall i, (i < 4)%nat -> Dom (Zmod.add xx (bits.of_Z 32 (Z.of_nat i)))).
    { intros i Hi. unfold xx. rewrite Hxr. exact (Hdom i Hi). }
    assert (HGS' : pmp_gate Execute (mpcsrs mp4) (mpmode mp4) Store (regToZ_unsigned xx) 4 = true) by (rewrite Hc4, Hm4; unfold xx; rewrite Hxr; exact Hgs).
    assert (HSex : exists M', riscv.Platform.Memory.store_bytes 4 (getMem b5) xx vv = Some M').
    { set (M' := map.putmany (getMem b5) (map.of_list_word_at xx (le_split 4 (Zmod.unsigned vv)))).
      assert (HLB: exists bs, coqutil.Map.Memory.load_bytes (getMem b5) xx (length (le_split 4 (Zmod.unsigned vv))) = Some bs).
      { rewrite length_le_split. apply coqutil.Map.Memory.load_bytes_all. intros i Hi. exact (R55 _ (Hdom' i Hi)). }
      destruct HLB as (bs & HLB). exists M'.
      unfold riscv.Platform.Memory.store_bytes, store_Z, coqutil.Map.Memory.store_bytes.
      match goal with |- context [coqutil.Map.Memory.load_bytes ?m ?a ?n] => assert (Eld: coqutil.Map.Memory.load_bytes m a n = Some bs) by exact HLB; rewrite Eld end. reflexivity. }
    destruct HSex as (M' & HS).
    assert (Hexp : exists r mp6, det_run interp_action_priv
        (free.bind (@ExecuteI.execute Mt W _ _ _ _ (Sw ra rb imm)) (fun _ => (Machine.endCycleNormal : Mt unit))) mp5 r mp6 /\
        (fun (_: unit) mp6 =>
           (forall a, (forall i, (i < 4)%nat -> a <> Zmod.add xx (bits.of_Z 32 (Z.of_nat i))) ->
              map.get (getMem (getMachine (mpbase mp6))) a = map.get (getMem b5) a) /\
           (forall a, In a (getXAddrs b5) -> (forall i, (i < 4)%nat -> a <> Zmod.add xx (bits.of_Z 32 (Z.of_nat i))) ->
              In a (getXAddrs (getMachine (mpbase mp6))))) r mp6).
    { cbv [ExecuteI.execute]. cbn [free.bind].
      eapply dea; [eapply det_act_priv; [exact I | exact I | apply det_getreg] |]. cbn.
      eapply dea; [eapply det_act_priv; [exact I | exact I | apply det_getreg] |]. cbn.
      eapply dea.
      { eapply det_act_priv; [exact I | exact HGS' | eapply det_storeword; exact HS]. }
      cbn.
      eapply dea; [eapply det_act_priv; [exact I | exact I | apply det_endcycle] |]. cbn.
      exists tt. eexists. split; [unfold det_run; cbn; split; reflexivity|].
      cbn. split.
      - intros a Ha. rewrite gm_up, gm_wx, gm_wm. exact (store_bytes_other _ _ _ _ _ HS Ha).
      - intros a Hin Ha. rewrite gx_up, gx_wx. exact (invalidate_keep a _ 4 xx Hin Ha). }
    destruct Hexp as ([] & mp6 & Hd6 & Hmem & Hxa).
    destruct (det_run_unique _ mp5 tt mpf tt mp6 Hdc Hd6) as [_ ->].
    exists tt, mp6. split; [exact Hdc|].
    refine (conj _ (conj _ _)).
    - intros a Ha.
      assert (Ha' : forall i, (i < 4)%nat -> a <> Zmod.add xx (bits.of_Z 32 (Z.of_nat i)))
        by (intros i Hi; specialize (Ha i Hi); unfold xx; rewrite Hxr; exact Ha).
      exact (eq_trans (Hmem a Ha') (f_equal (fun m0 => map.get m0 a) Hm5)).
    - intros a Hin Ha.
      assert (Ha' : forall i, (i < 4)%nat -> a <> Zmod.add xx (bits.of_Z 32 (Z.of_nat i)))
        by (intros i Hi; specialize (Ha i Hi); unfold xx; rewrite Hxr; exact Ha).
      exact (Hxa a (eq_ind _ (fun l => In a l) Hin _ (eq_sym Hx5)) Ha').
    - exists s'. split; assumption.
  Qed.
End DetP9.

Print Assumptions det_run1_priv_sw.
