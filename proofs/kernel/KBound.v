(** * T14 (lot 1) : pas comptés et borne en cycles.

    [runsToN step n s P] : toute exécution depuis [s] atteint [P] en au plus [n] pas (le « toute exécution atteint »
    de [runsToNonDet.runsTo], avec un compte).  [runsToN_runsTo] l'oublie ; les lemmes de monotonie, d'affaiblissement
    et de transitivité (comptes additionnés) sont ceux dont les lots suivants ont besoin.

    [gap_deadline] : si une suite de retraits [ret : nat -> Prop] a au moins un retrait dans toute fenêtre de neuf
    cycles (la propriété [GAP_N = 8] de verif/formal/top_gap_props.v, résultat de SymbiYosys), alors le [k]-ième
    retrait depuis le cycle [c] a lieu avant [c + 9 k].  Aucun axiome.  Le pont « un retrait du Verilog = un pas de la
    spécification » reste hors de ce fichier (docs/t14-borne-cycles.md §4). *)

Require Import Coq.Arith.Arith Coq.micromega.Lia.
Require Import riscv.Utility.runsToNonDet.
Require Import processor.KernelCount.

(** Délai en cycles : [Retire c k d] dit que le [k]-ième retrait depuis le cycle [c] a lieu au cycle [d]. *)
Section Gap.
  Variable ret : nat -> Prop.

  Inductive Retire : nat -> nat -> nat -> Prop :=
    | RetZero : forall c, Retire c 0 c
    | RetNext : forall c j k d, c <= j -> ret j -> Retire (S j) k d -> Retire c (S k) d.

  Hypothesis gap : forall i, exists j, i <= j /\ j <= i + 8 /\ ret j.

  Theorem gap_deadline : forall k c, exists d, Retire c k d /\ d <= c + 9 * k.
  Proof.
    induction k as [|k IH]; intros c.
    - exists c. split; [constructor|lia].
    - destruct (gap c) as (j & Hj1 & Hj2 & Hj3).
      destruct (IH (S j)) as (d & Hd1 & Hd2).
      exists d. split; [exact (RetNext c j k d Hj1 Hj3 Hd1)|lia].
  Qed.
End Gap.

Print Assumptions gap_deadline.
