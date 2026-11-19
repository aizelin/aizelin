(** * T8 (point (c) d'EcallLink) : lignes droites sans écriture ni saut (Addi, Add, Auipc) sur la machine privilégiée

    [straight_line] : pour une liste [l] d'instructions registre-registre ([rf]), dont chaque mot (décodage, lecture dans
    [mem0], xaddr, garde de fetch) est connu à l'adresse [a + 4j] dans [0x2000, 0x3000), depuis [Rpm … (start s) mp] avec
    [pc s = ZToReg a] et [code_inv mem0 xa0 mp] : il existe [mp'] atteinte par [runN (length l)] de façon déterministe
    ([det_run]), avec [code_inv mem0 xa0 mp'] et [Rpm … (start s') mp'] où [s'] est l'état réduit [run_red l s].
    Sert au préfixe (k = 6, 7) et au bloc (k = 11..15) de [main_path_prod]. *)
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
  t8.T8LinkPriv6 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkCrt0 t8.T8Link t8.T8LinkSegMain t8.T8LinkSegMain5 t8.T8LinkSegModes.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section Straight.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Definition rf (i : InstructionI) : Prop :=
    match i with
    | Addi rd rs _ => 0 <= rd < 32 /\ 0 <= rs < 32
    | Decode.Add rd a b => 0 <= rd < 32 /\ 0 <= a < 32 /\ 0 <= b < 32
    | Auipc rd _ => 0 <= rd < 32
    | _ => False
    end.

  Definition red (i : InstructionI) (s : st) : st :=
    match i with
    | Addi rd rs imm => adv (setr s rd (Utility.add (getr s rs) (ZToReg imm)))
    | Decode.Add rd a b => adv (setr s rd (Utility.add (getr s a) (getr s b)))
    | Auipc rd imm => adv (setr s rd (Utility.add (ZToReg imm) (pc s)))
    | _ => s
    end.

  Definition run_red (l : list InstructionI) (s : st) : st := fold_left (fun s i => red i s) l s.

  Fixpoint all_rf (l : list InstructionI) : Prop :=
    match l with [] => True | i :: r => rf i /\ all_rf r end.

  Local Ltac ns := unfold leakage_of_instr; cbv [ExecuteI.execute]; cbn;
    repeat first [ exact I | split | intros ? | (match goal with |- uses_nostore (if ?c then _ else _) => destruct c; cbn [uses_nostore nostore snd] end) ].

  Lemma ns_exec_add rd a b : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Decode.Add rd a b)).
  Proof. ns. Qed.
  Lemma ns_exec_addi2 rd rs imm : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Addi rd rs imm)).
  Proof. ns. Qed.
  Lemma ns_exec_auipc2 rd imm : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Auipc rd imm)).
  Proof. ns. Qed.
  Lemma ns_leak_add rd a b : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Decode.Add rd a b))).
  Proof. ns. Qed.
  Lemma ns_leak_addi2 rd rs imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Addi rd rs imm))).
  Proof. ns. Qed.
  Lemma ns_leak_auipc2 rd imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Auipc rd imm))).
  Proof. ns. Qed.

  Lemma ns_exec_rf i : rf i -> uses_nostore (@ExecuteI.execute Mt W _ _ _ _ i).
  Proof. intros H. destruct i; try contradiction; [apply ns_exec_addi2 | apply ns_exec_auipc2 | apply ns_exec_add]. Qed.
  Lemma ns_leak_rf i : rf i -> uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction i)).
  Proof. intros H. destruct i; try contradiction; [apply ns_leak_addi2 | apply ns_leak_auipc2 | apply ns_leak_add]. Qed.

  Lemma leakP_rf Dom cs md i s : rf i -> LeakOKP Dom cs md i s.
  Proof. intros H. destruct i; try contradiction; [apply leakP_addi | apply leakP_auipc | apply leakP_add]. Qed.

  Lemma stepGP_rf Dom cs md i s (P : st -> Prop) : rf i -> P (red i s) -> stepGP Dom cs md i s P.
  Proof.
    intros H HP. destruct i; try contradiction.
    - destruct H as (H1 & H2). apply stepGP_addi; [lia | lia | rewrite step_addi; exact HP].
    - apply stepGP_auipc; [exact H | rewrite step_auipc; exact HP].
    - destruct H as (H1 & H2 & H3). apply stepGP_add; [lia | lia | lia | rewrite step_add; exact HP].
  Qed.

  Lemma red_pc i s a : rf i -> pc s = ZToReg a -> pc (red i s) = ZToReg (a + 4).
  Proof.
    intros H Hpc. destruct i; try contradiction; unfold red; rewrite pc_adv, pc_setr, Hpc; apply zadd_zreg.
  Qed.

  Definition FetchOK (cs : PrivRegs) (md : PrivMode) (mem0 : Mem) (xa0 : list W) (a : Z) (i : InstructionI) : Prop :=
    exists w : W, decode RV32IM (Zmod.unsigned w) = IInstruction i /\
      coqutil.Map.Memory.load_Z mem0 (ZToReg a) 4 = Some (Zmod.unsigned w) /\ isXAddr4 (ZToReg a) xa0 /\
      pmp_gate Fetch cs md (ld_access Fetch) (regToZ_unsigned (ZToReg a)) 4 = true.

  Fixpoint FetchAll cs md mem0 xa0 (a : Z) (l : list InstructionI) : Prop :=
    match l with [] => True | i :: r => FetchOK cs md mem0 xa0 a i /\ FetchAll cs md mem0 xa0 (a + 4) r end.

  Theorem straight_line Dom cs md (mem0 : Mem) xa0 :
    forall l a s mp, all_rf l -> 0x2000 <= a -> a + 4 * Z.of_nat (length l) <= 0x3000 ->
      pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp -> FetchAll cs md mem0 xa0 a l ->
      exists mp', det_run interp_action_priv (runN (length l)) mp tt mp' /\ code_inv mem0 xa0 mp' /\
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
      pose proof (codeAtP_of_inv cs md mem0 xa0 mp i w (ZToReg a) Hinv Hpc0 ltac:(rewrite Hu; lia)
                    ltac:(rewrite Hu; lia) Hdec HL0 HX0 Hg0) as HC.
      destruct HC as (w' & Hdec' & HL & HX & Hg).
      destruct (det_run1_priv_ns Dom cs md i w' s mp (fun s' => s' = red i s) R Hdec' HL HX Hg
                  (leakP_rf Dom cs md i (start s) Hi)
                  (stepGP_rf Dom cs md i s _ Hi eq_refl) (ns_leak_rf i Hi) (ns_exec_rf i Hi))
        as (mp1 & Hd1 & Hb1 & s1 & R1 & Es1). subst s1.
      assert (Hpc1 : pc (red i s) = ZToReg (a + 4)) by exact (red_pc i s a Hi Hpc).
      destruct (IH (a + 4) (red i s) mp1 Hr ltac:(lia) ltac:(lia) Hpc1 R1
                  (code_inv_same_base mem0 xa0 mp mp1 Hb1 Hinv) HF) as (mp' & Hd' & HI' & R' & HM').
      assert (Hr1 : det_run interp_action_priv (runN 1) mp tt mp1).
      { cbn [runN]. apply det_run_bind. exists tt, mp1. split; [exact Hd1|]. unfold det_run. cbn. split; reflexivity. }
      exists mp'. split; [|split; [exact HI' | split; [exact R' | ]]].
      + cbn [length runN]. apply det_run_bind. exists tt, mp1. split; assumption.
      + exact (chain_seq md 1 (length r) mp mp1 Hr1 (chain_one md mp (proj2 (proj2 R))) HM').
  Qed.
End Straight.

Print Assumptions straight_line.
