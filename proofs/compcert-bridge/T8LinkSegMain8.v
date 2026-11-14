(** * T8 (point (c) d'EcallLink) : le pas [sw] vers la pile du processus, depuis [code_inv] et [FetchOK]

    [sw_step] : un [sw rb, imm(ra)] dont les quatre octets écrits sont hors du code ([0x2000, 0x3000)) et dans le domaine
    [Dom], avec la garde PMP d'écriture : il existe [mp'] atteinte déterministiquement par [runN 1], avec [code_inv] et
    [Rpm … (start s1) mp'] pour [s1 = adv (storew s addr val)] (l'état réduit de [T8Mem.step_sw]).
    Même énoncé pour [Lbu] : [T8LinkSegMain7.lbu_step]. *)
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
  t8.T8LinkPriv6 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkPriv9 t8.T8LinkCrt0 t8.T8Link t8.T8LinkSegMain t8.T8LinkSegMain4 t8.T8LinkSegMain5
  t8.T8LinkSegMain6.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section SwS.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Local Ltac ns := unfold leakage_of_instr; cbv [ExecuteI.execute]; cbn;
    repeat first [ exact I | split | intros ? | (match goal with |- uses_nostore (if ?c then _ else _) => destruct c; cbn [uses_nostore nostore snd] end) ].

  Lemma ns_leak_sw ra rb imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Sw ra rb imm))).
  Proof. ns. Qed.

  Theorem sw_step Dom cs md (mem0 : Mem) xa0 ra rb imm a s (mp : MPrivMachine) :
    0 <= ra < 32 -> 0 <= rb < 32 ->
    0x2000 <= a -> a + 4 <= 0x3000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_inv mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Sw ra rb imm) ->
    (forall i, (i < 4)%nat -> Dom (Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i)))) ->
    pmp_gate Execute cs md Store (regToZ_unsigned (Utility.add (getr (start s) ra) (ZToReg imm))) 4 = true ->
    (forall i, (i < 4)%nat -> ~ (0x2000 <= Zmod.unsigned (Zmod.add (Utility.add (getr (start s) ra) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i))) < 0x3000)) ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_inv mem0 xa0 mp' /\
      Rpm Dom cs md (start (adv (storew s (Utility.add (getr s ra) (ZToReg imm)) (@Utility.regToInt32 W _ (getr s rb))))) mp'.
  Proof.
    intros H1 H2 Hlo Hhi Hpc R Hinv (w & Hdec & HL0 & HX0 & Hg0) HD HG Hnc.
    assert (Hpcb : getPc (getMachine (mpbase mp)) = pc s).
    { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp & _). cbn [pc start] in Hpp. symmetry. exact Hpp. }
    assert (Hpc0 : getPc (getMachine (mpbase mp)) = ZToReg a) by (rewrite Hpcb; exact Hpc).
    assert (Hu : Zmod.unsigned (ZToReg a : W) = a).
    { rewrite unsigned_zreg. apply Z.mod_small. lia. }
    pose proof (codeAtP_of_inv cs md mem0 xa0 mp (Sw ra rb imm) w (ZToReg a) Hinv Hpc0 ltac:(rewrite Hu; lia)
                  ltac:(rewrite Hu; lia) Hdec HL0 HX0 Hg0) as HC.
    destruct HC as (w' & Hdec' & HL & HX & Hg).
    destruct (code_inv_sw Dom cs md ra rb imm w' s mp
                (fun s' => s' = adv (storew s (Utility.add (getr s ra) (ZToReg imm)) (@Utility.regToInt32 W _ (getr s rb))))
                mem0 xa0 R Hdec' HL HX Hg (leakP_sw Dom cs md ra rb imm (start s) H1)
                ltac:(apply stepGP_sw; [exact H1 | exact H2 | exact HD | exact HG | rewrite step_sw; reflexivity])
                (ns_leak_sw ra rb imm) HD HG H1 H2 Hnc Hinv)
      as (mp1 & Hd1 & Hi1 & s2 & R1 & Es). subst s2.
    exists mp1. split; [|split; [exact Hi1 | exact R1]].
    cbn [runN]. apply det_run_bind. exists tt, mp1. split; [exact Hd1|].
    unfold det_run. cbn. split; reflexivity.
  Qed.
End SwS.

Print Assumptions sw_step.
