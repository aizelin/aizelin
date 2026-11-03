(** T3, fidélité : extraction vers OCaml du calcul des références (les grosses règles débordent la pile de
    [vm_compute] quand la chaîne est imprimée par Coq). *)
From Coq Require Import String List.
From Coq Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlString.
Require Import fid.FidSym fid.FidRun.
Extraction Language OCaml.

(* Registres natifs [readVal.*] ([option (Bit 32)], PrimBram.v) : voir FidSym.v. *)
Extract Constant natSome => "fun _ p -> Obj.magic (Some p)".
Extract Constant natIsSome => "fun x -> (match Obj.magic x with Some _ -> true | None -> false)".
Extract Constant natPayload => "fun x d -> (match Obj.magic x with Some p -> p | None -> d)".

Set Extraction KeepSingleton.
Extraction "fid_gen.ml" rule_names out.
