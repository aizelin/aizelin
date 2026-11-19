(** * Décodage de riscv-coq : [decode RV32IM] sur un mot connu par un masque et une valeur

    [decode] calcule tous les décodeurs (I, M, A, F, CSR…) du mot et n'accepte que s'il n'y a qu'un résultat
    valide.  Pour un mot connu, chaque comparaison [Z.eqb (bitSlice inst lo hi) K] se décide ([SailBitsZ.v]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia List.
Require Import riscv.Utility.BitSlice riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ.
Local Open Scope Z_scope.

Ltac killz Hk :=
  repeat multimatch goal with
  | |- context [Z.eqb (bitSlice ?x ?s ?e) ?K] =>
      rewrite (eqbz_false x _ _ s e K Hk ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity))
  end.

Ltac truez Hk :=
  repeat multimatch goal with
  | |- context [Z.eqb (bitSlice ?x ?s ?e) ?K] =>
      rewrite (eqbz_true x _ _ s e K Hk ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))
  end.

Ltac simpz := repeat rewrite ?Bool.andb_false_r, ?Bool.andb_false_l, ?Bool.andb_true_r, ?Bool.andb_true_l.

Ltac rdec :=
  let Hk := fresh "Hk" in intros Hk; unfold decode; cbv zeta; killz Hk; simpz; cbv iota; truez Hk; simpz;
  cbv -[bitSlice signExtend Z.shiftl]; reflexivity.
