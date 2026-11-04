(** T3, étape 3 : [AR] pour les deux retraits [wbNmZ] et [wbNm] (les plus gros : 37 000 et 39 000 lignes de
    SystemVerilog de référence), séparés de [FidAR.v] car la tactique y met environ vingt minutes et 4,5 Go chacune. *)

From Coq Require Import String List.
Require Import Kami.Syntax Kami.Lib.Word Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidRun fid.FidAR.
Local Open Scope string_scope.

Lemma ar_wbNmZ : ARrule "wbNmZ". Proof. prove_rule. Qed.
Lemma ar_wbNm : ARrule "wbNm". Proof. prove_rule. Qed.
