(** * T8 : déterminisme de la chaîne simulée [T8Link.steps]

    [run_det] : le modèle réduit [T8Sim.ia] est déterministe : deux postconditions satisfaites par la même exécution
    [run m s] sont satisfaites par un même résultat et un même état.
    [steps_fun] : si [steps l s] atteint l'état [A] et l'état [B] (postconditions [x = A], [x = B]), alors [A = B]. Aucune
    hypothèse de forme : une instruction hors [IInstruction] donne [False]. *)
From Coq Require Import ZArith List Lia.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8Link.
Import ListNotations.
Local Open Scope Z_scope.

Lemma ia_det (a : @riscv_primitive 32 _) (s : st) (P1 P2 : @primitive_result 32 _ a -> st -> Prop) :
  ia a s P1 -> ia a s P2 -> exists x s1, P1 x s1 /\ P2 x s1.
Proof.
  destruct a; cbn [ia]; intros H1 H2; try contradiction;
    eexists; eexists; split; eassumption.
Qed.

Lemma run_det {T} (m : M T) : forall s (P1 P2 : T -> st -> Prop),
  run m s P1 -> run m s P2 -> exists r s1, P1 r s1 /\ P2 r s1.
Proof.
  induction m as [a k IH | x]; intros s P1 P2 H1 H2; unfold run in *; cbn [free.interp] in *.
  - destruct (ia_det a s _ _ H1 H2) as (x & s1 & Ha & Hb).
    exact (IH x s1 P1 P2 Ha Hb).
  - exists x, s. split; assumption.
Qed.

Lemma steps_fun l : forall s A B, steps l s (fun x => x = A) -> steps l s (fun x => x = B) -> A = B.
Proof.
  induction l as [|ins r IH]; intros s A B HA HB.
  - cbn [steps] in HA, HB. subst. reflexivity.
  - destruct ins; try (cbn [steps] in HA; contradiction).
    cbn [steps] in HA, HB.
    unfold T8Sim.step in HA, HB.
    destruct (run_det _ _ _ _ HA HB) as (x & s1 & Ha & Hb).
    exact (IH _ A B Ha Hb).
Qed.

Print Assumptions steps_fun.
