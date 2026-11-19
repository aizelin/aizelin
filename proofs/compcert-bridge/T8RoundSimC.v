(** * T8 : voie B, listes du consommateur (chemin sans message) et [jv] sur les adresses de retour

    [Lcnm] : de la reprise après [sys_recv] (pc 0x3068, [addi a0 a1 0]) à l'[ecall] de [sys_yield] (0x3074) ; [Lcback] : de la reprise
    après [sys_yield] (0x3078) à l'[ecall] de [sys_recv] (0x3064). [jv_constC] : [jv u 1 = getr u 1] aux adresses de retour 0x3030 et
    0x304c. *)
From Coq Require Import ZArith List Lia.
From Stdlib Require Import Zmod.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Sim t8.T8Mem t8.T8RzSeg t8.T8RoundSim.
Import ListNotations.
Local Open Scope Z_scope.

Definition Lcnm : list InstructionI :=
  [Addi 10 11 0; Jalr 0 1 0; Addi 31 0 (-1); Beq 10 31 20; Jal 1 40; Addi 17 0 0].

Definition Lcback : list InstructionI :=
  [Jalr 0 1 0; Jal 0 (-36); Addi 10 0 0; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2].

Lemma jv_constC u a : (a = 0x3030 \/ a = 0x304c) -> getr u 1 = ZToReg a -> jv u 1 = ZToReg a.
Proof.
  intros [-> | ->] H; unfold jv; rewrite H; vm_compute; reflexivity.
Qed.

Print Assumptions jv_constC.
