(** * T8 : les listes de segments réels du consommateur (T8RoundSimC) et celles de la simulation (T8RoundSegCons) coïncident

    [segment_cons_nm] et [segment_cons_back] concluent [s' = fredR Lcnm (reduce b)] et [s' = fredR Lcback (reduce b)]. La simulation
    ([consB_ecall_sim], [consC_ecall_sim]) énonce l'état de l'[ecall] sous la forme [redR (Addi 17 0 0) (fredR (concat LICB) s)]
    avec [s = redR (Jalr 0 1 0) (redR (Addi 10 11 0) u)] (l'[addi a0 a1 0] et le [jalr] de retour de [sys_recv] précèdent [consB]),
    et [redR (Addi 17 0 2) (redR (Addi 11 0 (-1)) (fredR (concat LICC) s))] avec [s = redR (Jalr 0 1 0) u]. [fredR_Lcnm] et
    [fredR_Lcback] donnent les égalités ; elles valent pour tout état [u]. Rien n'est supposé sur [Hq] : la valeur rendue par
    [sys_recv] n'intervient pas dans ces égalités (voir [consumer_rounds_nm] pour [Hq], fausse dès qu'un message est en file). *)
From Coq Require Import ZArith List Lia.
Require Import riscv.Spec.Decode.
Require Import t8.T8Sim t8.T8Link t8.T8StepsRed t8.T8RoundSim t8.T8RoundSimC t8.T8RoundSegCons.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fredR_Lcnm u :
  fredR Lcnm u = redR (Addi 17 0 0) (fredR (concat LICB) (redR (Jalr 0 1 0) (redR (Addi 10 11 0) u))).
Proof.
  replace Lcnm with ([Addi 10 11 0; Jalr 0 1 0] ++ concat LICB ++ [Addi 17 0 0]) by reflexivity.
  rewrite !fredR_app. reflexivity.
Qed.

Lemma fredR_Lcback u :
  fredR Lcback u = redR (Addi 17 0 2) (redR (Addi 11 0 (-1)) (fredR (concat LICC) (redR (Jalr 0 1 0) u))).
Proof.
  replace Lcback with ([Jalr 0 1 0] ++ concat LICC ++ [Addi 11 0 (-1); Addi 17 0 2]) by reflexivity.
  rewrite !fredR_app. reflexivity.
Qed.

Print Assumptions fredR_Lcnm.
Print Assumptions fredR_Lcback.
