(** T3, étape 3 : [NoND] pour les deux gros retraits (calcul de la forme de la règle : environ 40 s, mémoire élevée). *)

From Coq Require Import String List.
Require Import fid.FidSym fid.FidSound fid.FidRun fid.FidAR fid.FidConv fid.FidRho fid.FidGlue.
Local Open Scope string_scope.

Lemma nond_wbNmZ : NoNDrule "wbNmZ". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_wbNm : NoNDrule "wbNm". Proof. unfold NoNDrule. nond_tac. Qed.
