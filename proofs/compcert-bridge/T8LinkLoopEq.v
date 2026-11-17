(** * T8 : les listes de segments réels (T8RoundSim) et celles de la simulation (T8RoundSegB/C) coïncident

    [T8LinkLoop2.segment_loop_nz/_z] et [T8LinkLoop3.segment_yield_back] concluent [s' = fredR (Lsr tk) (reduce b)] et
    [s' = fredR Lyr (reduce b)].  La simulation de [t8-concrete-run] énonce l'état de l'[ecall] sous la forme
    [redR (Addi 17 0 b) (fredR (concat L) (redR (Jalr 0 1 0) u))] avec [u = reduce b] et [L = concat LIBn | concat LIBw | concat LIR] (listes explicites ici : [concat LIBn] etc. s'y réduisent par calcul) :
    [fredR_Lsr_false], [fredR_Lsr_true], [fredR_Lyr] donnent l'égalité. *)
From Coq Require Import ZArith List Lia.
Require Import riscv.Spec.Decode.
Require Import t8.T8Sim t8.T8Link t8.T8StepsRed t8.T8RoundSim.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fredR_one i s : fredR [i] s = redR i s.
Proof. reflexivity. Qed.

Lemma fredR_Lsr_false u :
  fredR (Lsr false) u = redR (Addi 17 0 0) (fredR ([Auipc 12 0; Addi 12 12 88; Add 15 12 8; Lbu 14 15 1; Beq 14 0 12; Addi 8 8 1; Jal 0 8; Jal 1 40]) (redR (Jalr 0 1 0) u)).
Proof.
  replace (Lsr false) with ([Jalr 0 1 0] ++ [Auipc 12 0; Addi 12 12 88; Add 15 12 8; Lbu 14 15 1; Beq 14 0 12; Addi 8 8 1; Jal 0 8; Jal 1 40] ++ [Addi 17 0 0]) by reflexivity.
  rewrite !fredR_app. reflexivity.
Qed.

Lemma fredR_Lsr_true u :
  fredR (Lsr true) u = redR (Addi 17 0 0) (fredR ([Auipc 12 0; Addi 12 12 88; Add 15 12 8; Lbu 14 15 1; Beq 14 0 12; Addi 8 0 0; Jal 1 40]) (redR (Jalr 0 1 0) u)).
Proof.
  replace (Lsr true) with ([Jalr 0 1 0] ++ [Auipc 12 0; Addi 12 12 88; Add 15 12 8; Lbu 14 15 1; Beq 14 0 12; Addi 8 0 0; Jal 1 40] ++ [Addi 17 0 0]) by reflexivity.
  rewrite !fredR_app. reflexivity.
Qed.

Lemma fredR_Lyr u :
  fredR Lyr u = redR (Addi 17 0 1) (fredR ([Jal 0 (-60); Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Add 13 11 8; Lbu 11 13 0; Jal 1 44]) (redR (Jalr 0 1 0) u)).
Proof.
  replace Lyr with ([Jalr 0 1 0] ++ [Jal 0 (-60); Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Add 13 11 8; Lbu 11 13 0; Jal 1 44] ++ [Addi 17 0 1]) by reflexivity.
  rewrite !fredR_app. reflexivity.
Qed.

Print Assumptions fredR_Lsr_false.
Print Assumptions fredR_Lsr_true.
Print Assumptions fredR_Lyr.
