(** T3, fidélité : extraction vers OCaml du calcul des références (les grosses règles débordent la pile de
    [vm_compute] quand la chaîne est imprimée par Coq). *)
From Coq Require Import String List.
From Coq Require Import Bool.
Require Import Kami.Syntax Kami.Lib.Struct.
From Coq Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlString.
Require Import fid.FidSym fid.FidRun fid.FidPrint2 fid.FidFresh.
Extraction Language OCaml.

(* Registres natifs [readVal.*] ([option (Bit 32)], PrimBram.v) : voir FidSym.v. *)
Extract Constant natSome => "fun _ p -> Obj.magic (Some p)".
Extract Constant natIsSome => "fun x -> (match Obj.magic x with Some _ -> true | None -> false)".
Extract Constant natPayload => "fun x d -> (match Obj.magic x with Some p -> p | None -> d)".

Set Extraction KeepSingleton.
Definition out2 (nm: string) : string :=
  match FidRun.findRule nm with
  | Some r => sv_rule2 nm (symRule r)
  | None => "absent : " ++ nm
  end.

(** Contrôle de palier 9 (FidFresh.v, FidFreshAll.v) : pour chaque règle, son nom, [rule_ok] et [rule_translated]. *)
Definition chk_rules : list (string * (bool * bool)) :=
  map (fun r => (attrName r, (rule_ok r, rule_translated r))) (getRules flat).

Extraction "fid_gen.ml" rule_names out out2 chk_rules.
