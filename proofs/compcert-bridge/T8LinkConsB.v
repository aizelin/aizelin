(** * T8 : le consommateur, copie des pas de [main] du producteur avec le code dans [0x3000, 0x4000)

    [code_invC] : [code_inv] de T8LinkSegMain.v pour la région de code du consommateur ([0x3000, 0x4000)).
    [codeAtPC_of_inv], [code_invC_sw], [straight_lineC], [one_stepC], [jal_stepC], [sw_stepC] : les énoncés de
    T8LinkSegMain5/4/6/7/8 (mêmes preuves) avec [code_invC] et les bornes [0x3000, 0x4000). *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.Memory coqutil.Map.OfListWord coqutil.Word.LittleEndianList
  coqutil.Word.Bitwidth coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPrivG t8.T8LinkPrivG2
  t8.T8LinkPriv6 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkPriv9 t8.T8LinkCrt0 t8.T8Link t8.T8LinkSegMain t8.T8LinkSegMain4 t8.T8LinkSegMain5
  t8.T8LinkSegModes t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section ConsB.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Definition code_invC (mem0: Mem) (xa0: XAddrs) (mp: MPrivMachine) : Prop :=
    (forall a, 0x3000 <= Zmod.unsigned a < 0x4000 -> map.get (getMem (getMachine (mpbase mp))) a = map.get mem0 a) /\
    (forall a, 0x3000 <= Zmod.unsigned a < 0x4000 -> In a xa0 -> In a (getXAddrs (getMachine (mpbase mp)))).

  Lemma code_invC_same_base mem0 xa0 mp mp1 : same_base mp mp1 -> code_invC mem0 xa0 mp -> code_invC mem0 xa0 mp1.
  Proof.
    intros [Hm Hx] [H1 H2]. split.
    - intros a Ha. rewrite Hm. exact (H1 a Ha).
    - intros a Ha Hin. rewrite Hx. exact (H2 a Ha Hin).
  Qed.

  Lemma codeAtPC_of_inv cs md (mem0 : Mem) xa0 (mp : MPrivMachine) (i : InstructionI) (w : W) (pcv : W) :
    code_invC mem0 xa0 mp ->
    getPc (getMachine (mpbase mp)) = pcv ->
    0x3000 <= Zmod.unsigned pcv -> Zmod.unsigned pcv + 4 <= 0x4000 ->
    decode RV32IM (Zmod.unsigned w) = IInstruction i ->
    coqutil.Map.Memory.load_Z mem0 pcv 4 = Some (Zmod.unsigned w) ->
    isXAddr4 pcv xa0 ->
    pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned pcv) 4 = true ->
    CodeAtP cs md mp i.
  Proof.
    intros [Hc1 Hc2] Hpc Hlo Hhi Hdec HL0 HX0 Hg.
    exists w. subst pcv. refine (conj Hdec (conj _ (conj _ Hg))).
    - rewrite (load_Z_ext (getMem (getMachine (mpbase mp))) mem0 (getPc (getMachine (mpbase mp))) 4); [exact HL0|].
      intros k Hk. apply Hc1. rewrite (unsigned_add_small _ (Z.of_nat k)) by lia. lia.
    - unfold isXAddr4 in *. destruct HX0 as (X0 & X1 & X2 & X3).
      refine (conj _ (conj _ (conj _ _))).
      + apply Hc2; [lia | exact X0].
      + apply Hc2; [ | exact X1]. change (1) with (Z.of_nat 1). rewrite (unsigned_add_small _ 1) by lia. lia.
      + apply Hc2; [ | exact X2]. rewrite (unsigned_add_small _ 2) by lia. lia.
      + apply Hc2; [ | exact X3]. rewrite (unsigned_add_small _ 3) by lia. lia.
  Qed.

  Theorem code_invC_sw Dom cs md ra rb imm (w: W) s (mp: MPrivMachine) P mem0 xa0 :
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
    (forall i, (i < 4)%nat -> ~ (0x3000 <= Zmod.unsigned (Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i))) < 0x4000)) ->
    code_invC mem0 xa0 mp ->
    exists mp', det_run interp_action_priv (riscv.Platform.Run.run1 RV32IM : Mt unit) mp tt mp' /\ code_invC mem0 xa0 mp' /\
      exists s', Rpm Dom cs md (start s') mp' /\ P s'.
  Proof.
    intros R Hdec HL HX Hg Hleak Hstep HNL Hdom Hgs Hra Hrb Hnc [Hc1 Hc2].
    destruct (det_run1_priv_sw Dom cs md ra rb imm w s mp P R Hdec HL HX Hg Hleak Hstep HNL Hdom Hgs Hra Hrb)
      as (mp' & Hd & Hmem & Hxa & Hs).
    exists mp'. refine (conj Hd (conj _ Hs)). split.
    - intros a Ha. rewrite (Hmem a). 1: exact (Hc1 a Ha).
      intros i Hi E. apply (Hnc i Hi). rewrite <- E. exact Ha.
    - intros a Ha Hin. apply (Hxa a (Hc2 a Ha Hin)).
      intros i Hi E. apply (Hnc i Hi). rewrite <- E. exact Ha.
  Qed.

  Theorem straight_lineC Dom cs md (mem0 : Mem) xa0 :
    forall l a s mp, all_rf l -> 0x3000 <= a -> a + 4 * Z.of_nat (length l) <= 0x4000 ->
      pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_invC mem0 xa0 mp -> FetchAll cs md mem0 xa0 a l ->
      exists mp', det_run interp_action_priv (runN (length l)) mp tt mp' /\ code_invC mem0 xa0 mp' /\
        Rpm Dom cs md (start (run_red l s)) mp' /\ ModeChain md (length l) mp.
  Proof.
    induction l as [|i r IH]; intros a s mp Hrf Hlo Hhi Hpc R Hinv HF.
    - exists mp. split; [|split; [exact Hinv | split; [exact R | apply chain_zero]]].
      cbn [length runN]. unfold det_run. cbn. split; reflexivity.
    - cbn [all_rf] in Hrf. destruct Hrf as (Hi & Hr). cbn [FetchAll] in HF. destruct HF as ((w & Hdec & HL0 & HX0 & Hg0) & HF).
      cbn [length] in Hhi. rewrite Nat2Z.inj_succ in Hhi.
      assert (Hpcb : getPc (getMachine (mpbase mp)) = pc s).
      { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp & _). cbn [pc start] in Hpp. symmetry. exact Hpp. }
      assert (Hpc0 : getPc (getMachine (mpbase mp)) = ZToReg a) by (rewrite Hpcb; exact Hpc).
      assert (Hu : Zmod.unsigned (ZToReg a : W) = a).
      { rewrite unsigned_zreg. apply Z.mod_small. lia. }
      pose proof (codeAtPC_of_inv cs md mem0 xa0 mp i w (ZToReg a) Hinv Hpc0 ltac:(rewrite Hu; lia)
                    ltac:(rewrite Hu; lia) Hdec HL0 HX0 Hg0) as HC.
      destruct HC as (w' & Hdec' & HL & HX & Hg).
      destruct (det_run1_priv_ns Dom cs md i w' s mp (fun s' => s' = red i s) R Hdec' HL HX Hg
                  (leakP_rf Dom cs md i (start s) Hi)
                  (stepGP_rf Dom cs md i s _ Hi eq_refl) (ns_leak_rf i Hi) (ns_exec_rf i Hi))
        as (mp1 & Hd1 & Hb1 & s1 & R1 & Es1). subst s1.
      assert (Hpc1 : pc (red i s) = ZToReg (a + 4)) by exact (red_pc i s a Hi Hpc).
      destruct (IH (a + 4) (red i s) mp1 Hr ltac:(lia) ltac:(lia) Hpc1 R1
                  (code_invC_same_base mem0 xa0 mp mp1 Hb1 Hinv) HF) as (mp' & Hd' & HI' & R' & HM').
      assert (Hr1 : det_run interp_action_priv (runN 1) mp tt mp1).
      { cbn [runN]. apply det_run_bind. exists tt, mp1. split; [exact Hd1|]. unfold det_run. cbn. split; reflexivity. }
      exists mp'. split; [|split; [exact HI' | split; [exact R' | ]]].
      + cbn [length runN]. apply det_run_bind. exists tt, mp1. split; assumption.
      + exact (chain_seq md 1 (length r) mp mp1 Hr1 (chain_one md mp (proj2 (proj2 R))) HM').
  Qed.

  Theorem one_stepC Dom cs md (mem0 : Mem) xa0 i a s s1 (mp : MPrivMachine) :
    0x3000 <= a -> a + 4 <= 0x4000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_invC mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a i -> LeakOKP Dom cs md i (start s) ->
    uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction i)) ->
    uses_nostore (@ExecuteI.execute Mt W _ _ _ _ i) ->
    stepGP Dom cs md i s (fun s' => s' = s1) ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_invC mem0 xa0 mp' /\ Rpm Dom cs md (start s1) mp'.
  Proof.
    intros Hlo Hhi Hpc R Hinv (w & Hdec & HL0 & HX0 & Hg0) Hleak HNL HNS Hstep.
    assert (Hpcb : getPc (getMachine (mpbase mp)) = pc s).
    { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp & _). cbn [pc start] in Hpp. symmetry. exact Hpp. }
    assert (Hpc0 : getPc (getMachine (mpbase mp)) = ZToReg a) by (rewrite Hpcb; exact Hpc).
    assert (Hu : Zmod.unsigned (ZToReg a : W) = a).
    { rewrite unsigned_zreg. apply Z.mod_small. lia. }
    pose proof (codeAtPC_of_inv cs md mem0 xa0 mp i w (ZToReg a) Hinv Hpc0 ltac:(rewrite Hu; lia)
                  ltac:(rewrite Hu; lia) Hdec HL0 HX0 Hg0) as HC.
    destruct HC as (w' & Hdec' & HL & HX & Hg).
    destruct (det_run1_priv_ns Dom cs md i w' s mp (fun s' => s' = s1) R Hdec' HL HX Hg Hleak Hstep HNL HNS)
      as (mp1 & Hd1 & Hb1 & s2 & R1 & Es). subst s2.
    exists mp1. split; [|split; [exact (code_invC_same_base mem0 xa0 mp mp1 Hb1 Hinv) | exact R1]].
    cbn [runN]. apply det_run_bind. exists tt, mp1. split; [exact Hd1|].
    unfold det_run. cbn. split; reflexivity.
  Qed.

  Theorem jal_stepC Dom cs md (mem0 : Mem) xa0 rd imm a s (mp : MPrivMachine) :
    0 <= rd < 32 ->
    0x3000 <= a -> a + 4 <= 0x4000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_invC mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Jal rd imm) ->
    forall (Hal : Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0),
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_invC mem0 xa0 mp' /\
      Rpm Dom cs md (start (mkst (regs (setr s rd (Utility.add (pc s) (ZToReg 4)))) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))) mp'.
  Proof.
    intros H1 Hlo Hhi Hpc R Hinv HF Hal.
    refine (one_stepC Dom cs md mem0 xa0 (Jal rd imm) a s _ mp Hlo Hhi Hpc R Hinv HF
              (leakP_jal Dom cs md rd imm (start s)) (ns_leak_jal2 rd imm) (ns_exec_jal2 rd imm) _).
    apply stepGP_jal; [exact H1 | rewrite step_jal by exact Hal; reflexivity].
  Qed.

  Theorem sw_stepC Dom cs md (mem0 : Mem) xa0 ra rb imm a s (mp : MPrivMachine) :
    0 <= ra < 32 -> 0 <= rb < 32 ->
    0x3000 <= a -> a + 4 <= 0x4000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_invC mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Sw ra rb imm) ->
    (forall i, (i < 4)%nat -> Dom (Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i)))) ->
    pmp_gate Execute cs md Store (regToZ_unsigned (Utility.add (getr (start s) ra) (ZToReg imm))) 4 = true ->
    (forall i, (i < 4)%nat -> ~ (0x3000 <= Zmod.unsigned (Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i))) < 0x4000)) ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_invC mem0 xa0 mp' /\
      Rpm Dom cs md (start (adv (storew s (Utility.add (getr s ra) (ZToReg imm)) (@Utility.regToInt32 W _ (getr s rb))))) mp'.
  Proof.
    intros H1 H2 Hlo Hhi Hpc R Hinv (w & Hdec & HL0 & HX0 & Hg0) HD HG Hnc.
    assert (Hpcb : getPc (getMachine (mpbase mp)) = pc s).
    { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp & _). cbn [pc start] in Hpp. symmetry. exact Hpp. }
    assert (Hpc0 : getPc (getMachine (mpbase mp)) = ZToReg a) by (rewrite Hpcb; exact Hpc).
    assert (Hu : Zmod.unsigned (ZToReg a : W) = a).
    { rewrite unsigned_zreg. apply Z.mod_small. lia. }
    pose proof (codeAtPC_of_inv cs md mem0 xa0 mp (Sw ra rb imm) w (ZToReg a) Hinv Hpc0 ltac:(rewrite Hu; lia)
                  ltac:(rewrite Hu; lia) Hdec HL0 HX0 Hg0) as HC.
    destruct HC as (w' & Hdec' & HL & HX & Hg).
    destruct (code_invC_sw Dom cs md ra rb imm w' s mp
                (fun s' => s' = adv (storew s (Utility.add (getr s ra) (ZToReg imm)) (@Utility.regToInt32 W _ (getr s rb))))
                mem0 xa0 R Hdec' HL HX Hg (leakP_sw Dom cs md ra rb imm (start s) H1)
                ltac:(apply stepGP_sw; [exact H1 | exact H2 | exact HD | exact HG | rewrite step_sw; reflexivity])
                (ns_leak_sw ra rb imm) HD HG H1 H2 Hnc Hinv)
      as (mp1 & Hd1 & Hi1 & s2 & R1 & Es). subst s2.
    exists mp1. split; [|split; [exact Hi1 | exact R1]].
    cbn [runN]. apply det_run_bind. exists tt, mp1. split; [exact Hd1|].
    unfold det_run. cbn. split; reflexivity.
  Qed.
End ConsB.

Print Assumptions codeAtPC_of_inv.
Print Assumptions code_invC_sw.
Print Assumptions straight_lineC.
Print Assumptions one_stepC.
Print Assumptions jal_stepC.
Print Assumptions sw_stepC.
