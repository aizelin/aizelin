(** * T8 (point (c) d'EcallLink) : un pas sans écriture quelconque, et concaténation de [runN]

    [one_step] : un pas de la machine privilégiée pour une instruction [i] sans écriture mémoire (programme de fuite et
    [execute i] sans primitive d'écriture), dont le mot est connu en [a] ([FetchOK]), avec [stepGP … (fun s' => s' = s1)] :
    il existe [mp'] atteinte déterministiquement par [runN 1], avec [code_inv] et [Rpm … (start s1) mp'].
    [det_run_runN_app] : [runN n] puis [runN m] donne [runN (n + m)].
    [lbu_step], [jal_step] : cas de [Lbu] (garde de donnée en hypothèse) et de [Jal]. *)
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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPrivG t8.T8LinkPrivG2
  t8.T8LinkPriv6 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkCrt0 t8.T8Link t8.T8LinkSegMain t8.T8LinkSegMain5 t8.T8LinkSegMain6.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section One.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Lemma det_run_runN_app n : forall m (mp mp1 mp2 : MPrivMachine),
    det_run interp_action_priv (runN n) mp tt mp1 -> det_run interp_action_priv (runN m) mp1 tt mp2 ->
    det_run interp_action_priv (runN (n + m)) mp tt mp2.
  Proof.
    induction n as [|n IH]; intros m mp mp1 mp2 H1 H2.
    - unfold det_run in H1. cbn in H1. destruct H1 as [_ E]. subst. exact H2.
    - cbn [runN] in H1. destruct (det_run_inv _ _ mp tt mp1 H1) as ([] & mpa & Hd1 & H3).
      cbn [Nat.add runN]. apply det_run_bind. exists tt, mpa. split; [exact Hd1 | exact (IH m mpa mp1 mp2 H3 H2)].
  Qed.

  Theorem one_step Dom cs md (mem0 : Mem) xa0 i a s s1 (mp : MPrivMachine) :
    0x2000 <= a -> a + 4 <= 0x3000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a i -> LeakOKP Dom cs md i (start s) ->
    uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction i)) ->
    uses_nostore (@ExecuteI.execute Mt W _ _ _ _ i) ->
    stepGP Dom cs md i s (fun s' => s' = s1) ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_inv mem0 xa0 mp' /\ Rpm Dom cs md (start s1) mp'.
  Proof.
    intros Hlo Hhi Hpc R Hinv (w & Hdec & HL0 & HX0 & Hg0) Hleak HNL HNS Hstep.
    assert (Hpcb : getPc (getMachine (mpbase mp)) = pc s).
    { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp & _). cbn [pc start] in Hpp. symmetry. exact Hpp. }
    assert (Hpc0 : getPc (getMachine (mpbase mp)) = ZToReg a) by (rewrite Hpcb; exact Hpc).
    assert (Hu : Zmod.unsigned (ZToReg a : W) = a).
    { rewrite unsigned_zreg. apply Z.mod_small. lia. }
    pose proof (codeAtP_of_inv cs md mem0 xa0 mp i w (ZToReg a) Hinv Hpc0 ltac:(rewrite Hu; lia)
                  ltac:(rewrite Hu; lia) Hdec HL0 HX0 Hg0) as HC.
    destruct HC as (w' & Hdec' & HL & HX & Hg).
    destruct (det_run1_priv_ns Dom cs md i w' s mp (fun s' => s' = s1) R Hdec' HL HX Hg Hleak Hstep HNL HNS)
      as (mp1 & Hd1 & Hb1 & s2 & R1 & Es). subst s2.
    exists mp1. split; [|split; [exact (code_inv_same_base mem0 xa0 mp mp1 Hb1 Hinv) | exact R1]].
    cbn [runN]. apply det_run_bind. exists tt, mp1. split; [exact Hd1|].
    unfold det_run. cbn. split; reflexivity.
  Qed.

  Local Ltac ns := unfold leakage_of_instr; cbv [ExecuteI.execute]; cbn;
    repeat first [ exact I | split | intros ? | (match goal with |- uses_nostore (if ?c then _ else _) => destruct c; cbn [uses_nostore nostore snd] end) ].

  Lemma ns_exec_lbu rd rs imm : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Lbu rd rs imm)).
  Proof. ns. Qed.
  Lemma ns_leak_lbu rd rs imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Lbu rd rs imm))).
  Proof. ns. Qed.
  Lemma ns_exec_jal2 rd imm : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Jal rd imm)).
  Proof. ns. Qed.
  Lemma ns_leak_jal2 rd imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Jal rd imm))).
  Proof. ns. Qed.

  (** [Lbu rd a imm] : [s1 = adv (setr s rd (octet lu))]. *)
  Theorem lbu_step Dom cs md (mem0 : Mem) xa0 rd ra imm a s (mp : MPrivMachine) :
    0 <= rd < 32 -> 0 <= ra < 32 ->
    0x2000 <= a -> a + 4 <= 0x3000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Lbu rd ra imm) ->
    Dom (Utility.add (getr (start s) ra) (ZToReg imm)) ->
    pmp_gate Execute cs md (ld_access Execute) (regToZ_unsigned (Utility.add (getr (start s) ra) (ZToReg imm))) 1 = true ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_inv mem0 xa0 mp' /\
      Rpm Dom cs md (start (adv (setr s rd (@Utility.uInt8ToReg W _ (Zmod.of_Z (2^8) (rdb s (Utility.add (getr s ra) (ZToReg imm)))))))) mp'.
  Proof.
    intros H1 H2 Hlo Hhi Hpc R Hinv HF HD HG.
    refine (one_step Dom cs md mem0 xa0 (Lbu rd ra imm) a s _ mp Hlo Hhi Hpc R Hinv HF
              (leakP_lbu Dom cs md rd ra imm (start s) H2) (ns_leak_lbu rd ra imm) (ns_exec_lbu rd ra imm) _).
    apply stepGP_lbu; [exact H1 | exact H2 | exact HD | exact HG | rewrite step_lbu; reflexivity].
  Qed.

  (** [Jal rd imm] : l'état réduit est celui de [step_jal]. *)
  Theorem jal_step Dom cs md (mem0 : Mem) xa0 rd imm a s (mp : MPrivMachine) :
    0 <= rd < 32 ->
    0x2000 <= a -> a + 4 <= 0x3000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Jal rd imm) ->
    forall (Hal : Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0),
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_inv mem0 xa0 mp' /\
      Rpm Dom cs md (start (mkst (regs (setr s rd (Utility.add (pc s) (ZToReg 4)))) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)))) mp'.
  Proof.
    intros H1 Hlo Hhi Hpc R Hinv HF Hal.
    refine (one_step Dom cs md mem0 xa0 (Jal rd imm) a s _ mp Hlo Hhi Hpc R Hinv HF
              (leakP_jal Dom cs md rd imm (start s)) (ns_leak_jal2 rd imm) (ns_exec_jal2 rd imm) _).
    apply stepGP_jal; [exact H1 | rewrite step_jal by exact Hal; reflexivity].
  Qed.
End One.

Print Assumptions det_run_runN_app.
Print Assumptions one_step.
Print Assumptions lbu_step.
Print Assumptions jal_step.
