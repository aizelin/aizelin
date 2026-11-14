(** * T8 : [runsTo] le long d'une exécution déterministe

    DÉMONTRÉ (pour un système de pas [step] quelconque).
    - [runsTo_det_step] : si le pas de [s] est déterministe ([step s post <-> post s']) et si [runsTo step s P], alors
      [P s] ou [runsTo step s' P].
    - [DetSteps n s s''] : [n] pas déterministes successifs de [s] à [s''].
    - [runsTo_det_steps] : si [runsTo step s P] et [DetSteps n s s''], alors [P] est atteinte en au plus [n] pas
      déterministes ([exists k t, k <= n /\ DetSteps k s t /\ P t]) ou [runsTo step s'' P]. *)
From Coq Require Import ZArith List Lia.
Require Import riscv.Utility.runsToNonDet.

Section RTD.
  Context {State : Type} (step : State -> (State -> Prop) -> Prop).

  Lemma runsTo_det_step s s' P :
    (forall post, step s post <-> post s') ->
    runsTo step s P -> P s \/ runsTo step s' P.
  Proof.
    intros Hd H. inversion H as [HP | midset Hs Hmid].
    - left. exact HP.
    - right. apply Hmid. apply (proj1 (Hd midset) Hs).
  Qed.

  Inductive DetSteps : nat -> State -> State -> Prop :=
    | DS0 : forall s, DetSteps 0 s s
    | DSS : forall n s s' s'', (forall post, step s post <-> post s') -> DetSteps n s' s'' -> DetSteps (S n) s s''.

  Lemma runsTo_det_steps n s s'' P :
    DetSteps n s s'' -> runsTo step s P ->
    (exists k t, (k <= n)%nat /\ DetSteps k s t /\ P t) \/ runsTo step s'' P.
  Proof.
    intros D. induction D as [s | n s s' s'' Hd D IH]; intros H.
    - right. exact H.
    - destruct (runsTo_det_step s s' P Hd H) as [HP | H'].
      + left. exists 0%nat, s. split; [lia|]. split; [constructor | exact HP].
      + destruct (IH H') as [(k & t & Hk & Dk & Pt) | R].
        * left. exists (S k), t. split; [lia|]. split; [exact (DSS _ _ _ _ Hd Dk) | exact Pt].
        * right. exact R.
  Qed.
End RTD.

Print Assumptions runsTo_det_step.
Print Assumptions runsTo_det_steps.
