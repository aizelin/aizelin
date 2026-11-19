(** * T8 : [runsTo] le long d'une exécution déterministe

    DÉMONTRÉ (pour un système de pas [step] quelconque).
    - [runsTo_det_step] : si le pas de [s] est déterministe ([step s post <-> post s']) et si [runsTo step s P], alors
      [P s] ou [runsTo step s' P].
    - [DetSteps n s s''] : [n] pas déterministes successifs de [s] à [s''].
    - [runsTo_det_steps] : si [runsTo step s P] et [DetSteps n s s''], alors [P] est atteinte en au plus [n] pas
      déterministes ([exists k t, k <= n /\ DetSteps k s t /\ P t]) ou [runsTo step s'' P].
    - [DetSteps_fun] : [DetSteps n s t] et [DetSteps n s t'] donnent [t = t'].
    - [runsTo_det_exact] : si [P] est fausse sur les états intermédiaires ([k < n]), [P s''] ou [runsTo step s'' P].
    - [runsTo_det_exact_next] : si de plus le pas de [s''] est déterministe ([s''']), [P s''] ou [runsTo step s''' P]. *)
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

  Lemma DetSteps_fun n s t t' : DetSteps n s t -> DetSteps n s t' -> t = t'.
  Proof.
    intros D. revert t'. induction D as [s | n s s' s'' Hd D IH]; intros t' D'.
    - inversion D'; reflexivity.
    - inversion D' as [|n0 s0 s1 s2 Hd' D0]; subst.
      assert (E : s' = s1).
      { pose proof (proj1 (Hd (fun x => x = s1)) (proj2 (Hd' (fun x => x = s1)) eq_refl)) as H. exact H. }
      subst. exact (IH _ D0).
  Qed.

  Lemma runsTo_det_exact n s s'' P :
    DetSteps n s s'' -> (forall k t, (k < n)%nat -> DetSteps k s t -> ~ P t) ->
    runsTo step s P -> P s'' \/ runsTo step s'' P.
  Proof.
    intros D Hnot H. destruct (runsTo_det_steps n s s'' P D H) as [(k & t & Hk & Dk & Pt) | R].
    - left. destruct (Nat.eq_dec k n) as [->|Hne].
      + rewrite (DetSteps_fun n s t s'' Dk D) in Pt. exact Pt.
      + exfalso. exact (Hnot k t ltac:(lia) Dk Pt).
    - right. exact R.
  Qed.

  Lemma runsTo_det_exact_next n s s'' s''' P :
    DetSteps n s s'' -> (forall k t, (k < n)%nat -> DetSteps k s t -> ~ P t) ->
    runsTo step s P -> (forall post, step s'' post <-> post s''') -> P s'' \/ runsTo step s''' P.
  Proof.
    intros D Hnot H Hd. destruct (runsTo_det_exact n s s'' P D Hnot H) as [HP | R].
    - left. exact HP.
    - exact (runsTo_det_step s'' s''' P Hd R).
  Qed.
End RTD.

Print Assumptions runsTo_det_step.
Print Assumptions runsTo_det_steps.
Print Assumptions DetSteps_fun.
Print Assumptions runsTo_det_exact.
Print Assumptions runsTo_det_exact_next.
