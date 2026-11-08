(** T3, fidélité : extraction vers OCaml du calcul des références (les grosses règles débordent la pile de
    [vm_compute] quand la chaîne est imprimée par Coq). *)
From Coq Require Import String List.
From Coq Require Import Bool.
Require Import Kami.Syntax Kami.Lib.Struct.
From Coq Require Import ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlString.
Require Import fid.FidSym fid.FidRun fid.FidPrint2 fid.FidFresh fid.FidPrint3 fid.FidMod fid.FidModAll fid.FidReadProg.
Require fid.FidFlat.
Extraction Language OCaml.

(* Registres natifs [readVal.*] ([option (Bit 32)], PrimBram.v) : voir FidSym.v. *)
Extract Constant natSome => "fun _ p -> Obj.magic (Some p)".
Extract Constant natIsSome => "fun x -> (match Obj.magic x with Some _ -> true | None -> false)".
Extract Constant natPayload => "fun x d -> (match Obj.magic x with Some p -> p | None -> d)".

(* Palier 17 : [FidFlat.rep n] (le nom de fil [wn n] est « # » suivi de [n] caractères) est réalisé par une table
   mémorisée, de sorte que [rep (S n)] partage [rep n] : sans cela, le module partagé de [mk_mod] pour [wbNm]
   (≈ 40 000 fils) occupe une mémoire quadratique (plus de 12 Go). Même valeur que la définition de Rocq :
   [rep 0 = ""], [rep (S n) = "x" :: rep n]. *)
Extract Constant FidFlat.rep =>
  "(let memo = ref [| [] |] in fun n ->
     let a = !memo in
     if n < Array.length a then a.(n) else begin
       let b = Array.make (max (n + 1) (2 * Array.length a)) [] in
       Array.blit a 0 b 0 (Array.length a);
       for i = Array.length a to Array.length b - 1 do b.(i) <- 'x' :: b.(i - 1) done;
       memo := b; b.(n) end)".

Set Extraction KeepSingleton.
Definition out2 (nm: string) : string :=
  match FidRun.findRule nm with
  | Some r => sv_rule2 nm (symRule r)
  | None => "absent : " ++ nm
  end.

(** Palier 17 : la référence imprimée depuis le module structuré prouvé ([FidPrint3.sv_rule3], [mk_mod]). *)
Definition out3 (nm: string) : string :=
  match FidRun.findRule nm with
  | Some r => match sv_rule3 nm (symRule r) with Some s => s | None => "// ECHEC mk_mod : " ++ nm end
  | None => "absent : " ++ nm
  end.

(** Contrôle de palier 9 (FidFresh.v, FidFreshAll.v) : pour chaque règle, son nom, [rule_ok] et [rule_translated]. *)
Definition chk_rules : list (string * (bool * bool)) :=
  map (fun r => (attrName r, (rule_ok r, rule_translated r))) (getRules flat).

(** Palier 18 (afficheur, FidReadProg.v) : pour la règle [nm], le programme de fils de [mk_mod] vérifie [check_prog] (les
    arguments des formes d'expression sont des identifiants), même état initial que [print_mod]. *)
Definition chk_lines (nm: string) : bool :=
  match FidRun.findRule nm with
  | Some r =>
    match mk_mod (kd_rule (symRule r)) (rule_outs (symRule r)) with
    | Some (_, ws) => check_prog 0 ws (FidPrint.mkPS (List.length ws) nil nil)
    | None => false
    end
  | None => false
  end.

Extraction "fid_gen.ml" rule_names out out2 out3 chk_rules chk_lines.
