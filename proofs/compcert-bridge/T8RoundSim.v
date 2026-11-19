(** * T8 : voie B, étape 1 : [redR], [redS] étendu à [Jalr] (rd = x0, imm = 0) et [Beq]

    Les segments de boucle du producteur entre deux [ecall] (reprises 0x2078 et 0x2098) contiennent un [jalr] de retour et un [beq]
    (test de fin de message) en plus des formes de [T8StepsRed]. [redR i s] est l'état après [i] ; [steps_redR] :
    [steps (map IInstruction l) s P = P (fredR l s)] tant que [ok_redR] (alignement des cibles prises).
    [redR] coïncide avec [redS] hors [Jalr]/[Beq] ([redR_redS]). *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import compcert.common.Values compcert.common.Memory compcert.riscV.Asm.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Link t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8StepsRed t8.T8RzSeg t8.T8Kernel.
Import ListNotations.
Local Open Scope Z_scope.

Definition redR (i : InstructionI) (s : st) : st :=
  match i with
  | Jalr _ a _ => mkst (regs s) (jv s a) (jv s a)
  | Beq a b imm =>
      if Utility.reg_eqb (getr s a) (getr s b)
      then mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm))
      else adv s
  | _ => redS i s
  end.

Definition okR (i : InstructionI) (s : st) : Prop :=
  match i with
  | Jalr rd a imm => rd = 0 /\ imm = 0 /\ Zmod.unsigned (jv s a) mod 4 = 0
  | Beq a b imm => Utility.reg_eqb (getr s a) (getr s b) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0
  | _ => okI i s
  end.

Fixpoint ok_redR (l : list InstructionI) (s : st) : Prop :=
  match l with
  | [] => True
  | i :: r => okR i s /\ ok_redR r (redR i s)
  end.

Definition fredR (l : list InstructionI) (s : st) : st := fold_left (fun s i => redR i s) l s.

Lemma redR_redS i s : (match i with Jalr _ _ _ | Beq _ _ _ => False | _ => True end) -> redR i s = redS i s.
Proof. destruct i; try reflexivity; contradiction. Qed.

Lemma step_redS_one i s P : okI i s -> T8Sim.step i s P = P (redS i s).
Proof.
  intros H. pose proof (steps_redS [i] s P (conj H I)) as E.
  cbn [map steps fold_left] in E. exact E.
Qed.

Lemma steps_redR (l : list InstructionI) : forall s P, ok_redR l s ->
  steps (map IInstruction l) s P = P (fredR l s).
Proof.
  induction l as [|i r IH]; intros s P Hok; [reflexivity|].
  cbn [ok_redR] in Hok. destruct Hok as (Hi & Hr).
  cbn [map steps]. unfold fredR. cbn [fold_left].
  destruct i; try (cbn [okR okI] in Hi; contradiction); try (rewrite step_redS_one by exact Hi; cbv beta; exact (IH _ P Hr)).
all: first    [ ( cbn [okR] in Hi; destruct Hi as (-> & -> & Hal);        rewrite (step_jalr0_gen s _ _ Hal); cbv beta; exact (IH _ P Hr) )    | ( cbn [okR] in Hi; rewrite (step_beq s _ _ _ _ Hi); unfold redR in Hr |- *;        match goal with |- context [Utility.reg_eqb ?a ?b] => destruct (Utility.reg_eqb a b) end; cbv beta; exact (IH _ P Hr) ) ].
Qed.

Lemma fredR_app l1 l2 s : fredR (l1 ++ l2) s = fredR l2 (fredR l1 s).
Proof. unfold fredR. apply fold_left_app. Qed.


(** * Listes d'instructions des deux segments de boucle du producteur (étape 2, définitions)

    [Lsr tk] : de la reprise 0x2078 (retour de [sys_send]) à l'[ecall] de [sys_yield] (0x2094) : [jalr] de retour (0x2078), test
    de fin de message [lbu]/[beq] (0x2048..0x2058), puis, selon [tk] (branche [beq] prise : octet suivant nul), [addi x8 x0 0] (0x2064)
    ou [addi x8 x8 1 ; jal x0] (0x205c, 0x2060), puis [jal x1 sys_yield] (0x2068) et [addi x17 x0 0] (0x2090).
    [Lyr] : de la reprise 0x2098 (retour de [sys_yield]) à l'[ecall] de [sys_send] (0x2074) : [jalr] (0x2098), [jal x0] vers
    l'étiquette 14 (0x206c), [addi x10 x0 0 ; auipc ; addi ; add ; lbu] (0x2030..0x2040), [jal x1 sys_send] (0x2044), [addi x17 x0 1] (0x2070). *)
Definition Lsr (tk : bool) : list InstructionI :=
  [Jalr 0 1 0; Auipc 12 0; Addi 12 12 88; Decode.Add 15 12 8; Lbu 14 15 1; Beq 14 0 12]
  ++ (if tk then [Addi 8 0 0] else [Addi 8 8 1; Jal 0 8])
  ++ [Jal 1 40; Addi 17 0 0].

Definition Lyr : list InstructionI :=
  [Jalr 0 1 0; Jal 0 (-60); Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8; Lbu 11 13 0; Jal 1 44; Addi 17 0 1].

Definition SimAt (addr : block -> Z -> Z) (rs : regset) (mm : Memory.Mem.mem) (u : st) : Prop :=
  srel addr rs u /\ mrel addr mm u /\ Rz u.

Print Assumptions steps_redR.
