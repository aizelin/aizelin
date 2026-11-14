(** * T8 : [Rz] (emplacements non registres de l'état réduit nuls) le long des segments de lignes droites

    [Rz_run_red] : [run_red l s] conserve [Rz] pour [all_rf l] (constructeurs d'états de T8Rz : [Rz_setr], [Rz_mkst]). *)
From Coq Require Import ZArith List Lia.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Sim t8.T8Mem t8.T8Kernel t8.T8Rz t8.T8LinkSegMain6.
Import ListNotations.
Local Open Scope Z_scope.

Lemma Rz_adv s : Rz s -> Rz (adv s).
Proof. intros H. unfold adv. exact (Rz_mkst s _ _ H). Qed.

Lemma Rz_red i s : rf i -> Rz s -> Rz (red i s).
Proof.
  intros H HR. destruct i; try contradiction; unfold red; apply Rz_adv; apply Rz_setr; try exact HR.
  - destruct H as (H1 & _). lia.
  - exact H.
  - destruct H as (H1 & _ & _). lia.
Qed.

Lemma Rz_run_red l : forall s, all_rf l -> Rz s -> Rz (run_red l s).
Proof.
  induction l as [|i r IH]; intros s Hl HR; [exact HR|].
  cbn [all_rf] in Hl. destruct Hl as (Hi & Hr).
  exact (IH (red i s) Hr (Rz_red i s Hi HR)).
Qed.

Print Assumptions Rz_run_red.
