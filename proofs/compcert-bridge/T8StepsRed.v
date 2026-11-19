(** * T8 : la chaîne simulée [steps] des instructions du producteur est un pli de [redS]

    [redS i s] : l'état réduit après l'instruction [i] (formes [Addi], [Add], [Auipc] : [T8LinkSegMain6.red] ; [Sw] :
    [T8LinkSegMain9.swst] ; [Lbu] et [Jal] : états de [step_lbu] et [step_jal]).
    [steps_redS] : [steps (map IInstruction l) s P = P (fold_left redS l s)] quand les [Jal] de [l] sont alignés ([ok_redS]).
    C'est le lien entre la chaîne [T8Link.steps] de la simulation et l'état explicite du segment réel (voie A2 de docs/t8-plan.md). *)
From Coq Require Import ZArith List Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Link t8.T8LinkSegMain6 t8.T8LinkSegMain9.
Import ListNotations.
Local Open Scope Z_scope.

Definition lbst (s : st) (rd ra imm : Z) : st :=
  adv (setr s rd (@Utility.uInt8ToReg W _ (Zmod.of_Z (2^8) (rdb s (Utility.add (getr s ra) (ZToReg imm)))))).

Definition jalst (s : st) (rd imm : Z) : st :=
  mkst (regs (setr s rd (Utility.add (pc s) (ZToReg 4)))) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm)).

Definition redS (i : InstructionI) (s : st) : st :=
  match i with
  | Addi _ _ _ | Decode.Add _ _ _ | Auipc _ _ => red i s
  | Sw ra rb imm => swst s ra rb imm
  | Lbu rd ra imm => lbst s rd ra imm
  | Jal rd imm => jalst s rd imm
  | _ => s
  end.

Definition okI (i : InstructionI) (s : st) : Prop :=
  match i with
  | Addi _ _ _ | Decode.Add _ _ _ | Auipc _ _ | Sw _ _ _ | Lbu _ _ _ => True
  | Jal _ imm => Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0
  | _ => False
  end.

Fixpoint ok_redS (l : list InstructionI) (s : st) : Prop :=
  match l with
  | [] => True
  | i :: r => okI i s /\ ok_redS r (redS i s)
  end.

Lemma steps_redS (l : list InstructionI) : forall s P, ok_redS l s ->
  steps (map IInstruction l) s P = P (fold_left (fun s i => redS i s) l s).
Proof.
  induction l as [|i r IH]; intros s P Hok; [reflexivity|].
  cbn [ok_redS] in Hok. destruct Hok as (Hi & Hr).
  cbn [map steps fold_left].
  destruct i; try (cbn [okI] in Hi; contradiction); cbn [redS].
  - rewrite step_lbu. cbv beta. exact (IH _ P Hr).
  - rewrite step_addi. cbv beta. exact (IH _ P Hr).
  - rewrite step_auipc. cbv beta. exact (IH _ P Hr).
  - rewrite step_sw. cbv beta. exact (IH _ P Hr).
  - rewrite step_add. cbv beta. exact (IH _ P Hr).
  - cbn [okI] in Hi. rewrite (step_jal s _ _ _ Hi). cbv beta. exact (IH _ P Hr).
Qed.

(** Les 16 instructions du producteur du reset à l'[ecall] de [sys_send] : crt0 (3), prologue de [main] (5), reste (8). *)
Definition prod16 : list InstructionI :=
  [Auipc 2 16384; Addi 2 2 0; Jal 1 16;
   Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Sw 2 8 8;
   Addi 8 0 0; Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Add 13 11 8; Lbu 11 13 0; Jal 1 44; Addi 17 0 1].

Print Assumptions steps_redS.
