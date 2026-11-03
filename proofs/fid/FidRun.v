(** T3, fidélité (étape 1) : références SystemVerilog de règles du processeur, calculées depuis le terme de
    Kami aplati par [inlineF].  Étape 1 : terme d'[Extraction.v] (celui que l'imprimeur Bluespec reçoit) ;
    l'étape 2 prendra la partie processeur de [KamiProc.p4mm]. *)

From Coq Require Import String List.
Require Import Kami.Lib.Struct Kami.Syntax Kami.Inline.
Require Kami.Ext.Extraction.
Require Import fid.FidSym fid.FidPrint.
Import ListNotations.
Local Open Scope string_scope.

Definition tgt : Modules := Kami.Ext.Extraction.targetM 10 eq_refl.
Definition flatI := inlineF tgt.
Definition flat : Modules := fst flatI.

Definition rule_names : list string := map (@attrName _) (getRules flat).

Definition findRule (nm: string) : option (Attribute (Action Void)) :=
  find (fun r => String.eqb (attrName r) nm) (getRules flat).

Definition out (nm: string) : string :=
  match findRule nm with
  | Some r => sv_rule nm (symRule r)
  | None => "absent : " ++ nm
  end.

Redirect "fid_inline_ok" Eval vm_compute in snd flatI.
Redirect "fid_rules" Eval vm_compute in rule_names.
Redirect "fid_modifyPc" Eval vm_compute in out "modifyPc".
Redirect "fid_wrongEpoch" Eval vm_compute in out "wrongEpoch".

