(** * T8 : [EcallLink] (b), invariant de code le long d'un segment — étape 1

    DÉMONTRÉ (cette étape).
    - [invalidate_keep] : une adresse de [xAddrs] hors de l'intervalle écrit reste dans
      [invalidateWrittenXAddrs n x xAddrs].

    NON FAIT : [CodeX] (les adresses du code restent exécutables), sa conservation par chaque primitive de [ia]
    (garde [Dom] disjoint du code), [run1_restriction_code], puis le segment par récurrence. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Primitives riscv.Platform.RiscvMachine.
Require Import t8.T8Validate t8.T8Sim.
Import ListNotations.
Local Open Scope Z_scope.

Lemma removeXAddr_in (x a : W) (l : list W) : In a l -> a <> x -> In a (removeXAddr x l).
Proof.
  intros H N. unfold removeXAddr. apply filter_In. split; [exact H|].
  destruct (Zmod.eqb x a) eqn:E; [|reflexivity]. apply Zmod.eqb_eq in E. subst. contradiction.
Qed.

Lemma invalidate_keep (a : W) (l : list W) :
  forall n (x : W), In a l ->
  (forall i, (i < n)%nat -> a <> Zmod.add x (bits.of_Z 32 (Z.of_nat i))) -> In a (invalidateWrittenXAddrs n x l).
Proof.
  induction n as [|n IH]; intros x H Hn.
  - exact H.
  - cbn [invalidateWrittenXAddrs]. apply removeXAddr_in.
    + apply IH; [exact H|]. intros i Hi E. apply (Hn (S i) ltac:(lia)).
      rewrite E. rewrite Nat2Z.inj_succ, <- Z.add_1_l. rewrite Zmod.of_Z_add.
      rewrite Zmod.add_assoc. f_equal.
    + intros E. apply (Hn 0%nat ltac:(lia)). rewrite E. cbn [Z.of_nat]. rewrite Zmod.of_Z_0, Zmod.add_0_r. reflexivity.
Qed.

Print Assumptions invalidate_keep.
