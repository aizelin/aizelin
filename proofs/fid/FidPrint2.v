(** T3, étape 3 (§5.10), palier 5 : l'imprimeur passe par l'arbre SV (FidSVTree.v) et le programme de fils
    (FidFlat.v) dont la préservation est démontrée ([tosv_sound], [flat_sound]).  Ce fichier est l'afficheur de ces
    fils : chaque nœud devient [wire [w-1:0] t<n> = ...;].  Les constantes deviennent des fils ([k.]), comme
    avant.  Une expression que [tosv] ne traduit pas ([Mul]/[Div]/[Rem], égalité sur un genre composé) retombe sur
    l'ancien imprimeur [pw] de FidPrint.v (non prouvé). *)

From Coq Require Import String List ZArith Arith.
Require Import Kami.Lib.Word Kami.Syntax Kami.Lib.Struct Kami.Lib.ilist.
Require Import fid.FidSym fid.FidPrint fid.FidSVTree fid.FidFlat.
Import ListNotations.
Local Open Scope string_scope.

Definition vname (base: nat) (x: string) : string :=
  match unwn x with Some k => "t" ++ nstr (base + k) | None => sanit x end.

Definition pdecl (nm: string) (w: nat) (rhs: string) (st: PS) : PS :=
  if Nat.eqb w 0 then st
  else mkPS (ps_n st) (("  wire " ++ wdecl w ++ nm ++ " = " ++ rhs ++ ";") :: ps_decl st) (ps_vars st).

(** Opérande : fil déjà imprimé, entrée libre, ou constante (un fil de plus, numéroté après les fils du programme). *)
Definition pref (base: nat) (c: sv) (st: PS) : string * PS :=
  match c with
  | VVar x w =>
    match unwn x with
    | Some _ => if Nat.eqb w 0 then ("", st) else (vname base x, st)
    | None => (sanit x, addvar (sanit x) w st)
    end
  | VLit w z => FidPrint.emit w (lit w z) st
  | _ => ("", st)
  end.

Definition pnode (base k w: nat) (n: sv) (st: PS) : PS :=
  let nm := "t" ++ nstr (base + k) in
  let fin := fun (rhs: string) (st: PS) => pdecl nm w rhs st in
  match n with
  | VVar _ _ | VLit _ _ => st
  | VNotB a => let '(x, st) := pref base a st in fin ("!" ++ x) st
  | VAndB a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " && " ++ y) st
  | VOrB a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " || " ++ y) st
  | VInv _ a => let '(x, st) := pref base a st in fin ("~" ++ x) st
  | VNeg _ a => let '(x, st) := pref base a st in fin ("-" ++ x) st
  | VAdd _ a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " + " ++ y) st
  | VSub _ a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " - " ++ y) st
  | VAnd a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " & " ++ y) st
  | VOr a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " | " ++ y) st
  | VXor a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " ^ " ++ y) st
  | VSll _ a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " << " ++ y) st
  | VSrl a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " >> " ++ y) st
  | VSra _ a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin ("$signed(" ++ x ++ ") >>> " ++ y) st
  | VConcat _ a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (cat [x; y]) st
  | VSlice w lo a => let '(x, st) := pref base a st in fin (sl x (lo + w - 1) lo) st
  | VZext m2 a =>
    let m1 := svw a in let '(x, st) := pref base a st in
    fin (if Nat.leb m2 m1 then sl x (m2 - 1) 0 else "{" ++ zeros (m2 - m1) ++ ", " ++ x ++ "}") st
  | VSext m1 m2 a =>
    let '(x, st) := pref base a st in
    fin (if Nat.leb m2 m1 then sl x (m2 - 1) 0
         else "{{" ++ nstr (m2 - m1) ++ "{" ++ sl x (m1 - 1) (m1 - 1) ++ "}}, " ++ x ++ "}") st
  | VIndex w a b =>
    let '(y, st) := pref base a st in let '(x, st) := pref base b st in
    fin (y ++ "[" ++ x ++ " * " ++ nstr w ++ " +: " ++ nstr w ++ "]") st
  | VIndexC w _ a b =>
    let '(y, st) := pref base a st in let '(x, st) := pref base b st in
    fin (y ++ "[" ++ x ++ " * " ++ nstr w ++ " +: " ++ nstr w ++ "]") st
  | VUpdV w a b c =>
    let '(y, st) := pref base a st in let '(z, st) := pref base b st in let '(x, st) := pref base c st in
    fin (upd (svw a) w y z x) st
  | VUpdC w _ a b c =>
    let '(y, st) := pref base a st in let '(z, st) := pref base b st in let '(x, st) := pref base c st in
    fin (upd (svw a) w y z x) st
  | VMux c a b =>
    let '(z, st) := pref base c st in let '(x, st) := pref base a st in let '(y, st) := pref base b st in
    fin (z ++ " ? " ++ x ++ " : " ++ y) st
  | VEq a b =>
    let '(x, st) := pref base a st in let '(y, st) := pref base b st in
    fin (if String.eqb x "" then "1'b1" else x ++ " == " ++ y) st
  | VLt a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " < " ++ y) st
  | VSlt _ a b =>
    let '(x, st) := pref base a st in let '(y, st) := pref base b st in
    fin ("$signed(" ++ x ++ ") < $signed(" ++ y ++ ")") st
  (* Opérateurs M : [tosv] (sans M) ne les produit jamais, l'afficheur coupe [Mul]/[Div]/[Rem] (repli [pw]).  Cas écrits
     pour l'exhaustivité du filtrage ; texte jamais engendré. *)
  | VMul _ a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " * " ++ y) st
  | VUdiv _ a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " / " ++ y) st
  | VUmod a b => let '(x, st) := pref base a st in let '(y, st) := pref base b st in fin (x ++ " % " ++ y) st
  | VSquot _ a b =>
    let '(x, st) := pref base a st in let '(y, st) := pref base b st in
    fin ("$signed(" ++ x ++ ") / $signed(" ++ y ++ ")") st
  | VSrem _ a b =>
    let '(x, st) := pref base a st in let '(y, st) := pref base b st in
    fin ("$signed(" ++ x ++ ") % $signed(" ++ y ++ ")") st
  end.

Fixpoint pprog (base k: nat) (ws: list (nat * sv)) (st: PS) : PS :=
  match ws with
  | nil => st
  | (w, n) :: r => pprog base (S k) r (pnode base k w n st)
  end.

Definition pwt {k} (e: SExp k) (st: PS) : string * PS :=
  match tosv e with
  | None => pw e st
  | Some v =>
    let '(r, ws) := flat v nil in
    let base := ps_n st in
    let st1 := mkPS (base + List.length ws) (ps_decl st) (ps_vars st) in
    pref base r (pprog base 0 ws st1)
  end.

Fixpoint p_writes (l: list WEnt) (st: PS) : list string * PS :=
  match l with
  | nil => (nil, st)
  | (r, existT _ k (c, v)) :: l' =>
    let '(x, st) := pwt c st in let '(y, st) := pwt v st in
    let '(rest, st) := p_writes l' st in
    (("  assign we_" ++ sanit r ++ " = " ++ x ++ ";" ++ nl ++ "  assign wv_" ++ sanit r ++ " = " ++ y ++ ";") :: rest, st)
  end.

Fixpoint p_calls (l: list (BExp * string * SignatureT * nat * { k : Kind & SE k })) (st: PS) : list string * PS :=
  match l with
  | nil => (nil, st)
  | (c, m, s, n, existT _ k v) :: l' =>
    let '(x, st) := pwt c st in let '(y, st) := pwt v st in
    let '(rest, st) := p_calls l' st in
    let nm := nstr n ++ "_" ++ sanit m in
    (("  assign ce" ++ nm ++ " = " ++ x ++ ";"
      ++ (if Nat.eqb (kw k) 0 then "" else nl ++ "  assign ca" ++ nm ++ " = " ++ y ++ ";")) :: rest, st)
  end.

(** Écritures des registres natifs : même fusion que [merge_writes] ; la validité écrite est un booléen constant
    par écriture, la charge un terme de 32 bits. *)
Definition NEnt := (string * (BExp * BExp * SExp (Bit 32)))%type.

Fixpoint merge_n_one (c: BExp) (r: string) (b: BExp) (p: SExp (Bit 32)) (acc: list NEnt) : list NEnt :=
  match acc with
  | nil => [(r, (c, b, p))]
  | (r0, (c0, b0, p0)) :: acc' =>
    if String.eqb r0 r then (r0, (eOr c c0, SITE c b b0, SITE c p p0)) :: acc'
    else (r0, (c0, b0, p0)) :: merge_n_one c r b p acc'
  end.

Fixpoint merge_nwrites (l: list (BExp * string * bool * SExp (Bit 32))) (acc: list NEnt) : list NEnt :=
  match l with
  | nil => acc
  | (c, r, b, p) :: l' => merge_nwrites l' (merge_n_one c r (SConst (ConstBool b)) p acc)
  end.

Fixpoint p_nwrites (l: list NEnt) (st: PS) : list string * PS :=
  match l with
  | nil => (nil, st)
  | (r, (c, b, p)) :: l' =>
    let '(x, st) := pwt c st in let '(z, st) := pwt b st in let '(y, st) := pwt p st in
    let '(rest, st) := p_nwrites l' st in
    (("  assign we_" ++ sanit r ++ " = " ++ x ++ ";" ++ nl ++ "  assign wvv_" ++ sanit r ++ " = " ++ z ++ ";" ++ nl
      ++ "  assign wvd_" ++ sanit r ++ " = " ++ y ++ ";") :: rest, st)
  end.

Definition decl_out (w: nat) (nm: string) : string := "  output wire " ++ wdecl w ++ nm.
Definition decl_in (p: string * nat) : string := "  input wire " ++ wdecl (snd p) ++ fst p.

Definition out_w (x: WEnt) : list string :=
  match x with (r, existT _ k _) => [decl_out 1 ("we_" ++ sanit r); decl_out (kw k) ("wv_" ++ sanit r)] end.
Definition out_n (x: NEnt) : list string :=
  match x with (r, _) =>
    [decl_out 1 ("we_" ++ sanit r); decl_out 1 ("wvv_" ++ sanit r); decl_out 32 ("wvd_" ++ sanit r)] end.
Definition out_c (x: BExp * string * SignatureT * nat * { k : Kind & SE k }) : list string :=
  match x with (_, m, _, n, existT _ k _) =>
    decl_out 1 ("ce" ++ nstr n ++ "_" ++ sanit m)
    :: (if Nat.eqb (kw k) 0 then nil else [decl_out (kw k) ("ca" ++ nstr n ++ "_" ++ sanit m)]) end.

(** Module de référence d'une règle.  Entrées : variables libres (registres lus [r_*], réponses [c<n>_*],
    opérateurs coupés [cut*]).  Sorties : [guard], et pour chaque écriture [we_<r>]/[wv_<r>], pour chaque appel
    [ce<n>_<m>]/[ca<n>_<m>]. *)
Definition sv_rule2 (name: string) (eff: Eff) : string :=
  let st0 := mkPS 0 nil nil in
  let '(g, st1) := pwt (e_guard eff) st0 in
  let mw := rev (merge_writes (e_writes eff) nil) in
  let '(ws, st2) := p_writes mw st1 in
  let '(cs, st3) := p_calls (e_calls eff) st2 in
  let mn := rev (merge_nwrites (e_nwrites eff) nil) in
  let '(ns, st4) := p_nwrites mn st3 in
  let outs := decl_out 1 "guard" :: flat_map out_w mw ++ flat_map out_c (e_calls eff) ++ flat_map out_n mn in
  let ins := map decl_in (rev (ps_vars st4)) in
  "module fid_" ++ name ++ " (" ++ nl ++ String.concat ("," ++ nl) (ins ++ outs) ++ nl ++ ");" ++ nl
  ++ String.concat nl (rev (ps_decl st4)) ++ nl
  ++ "  assign guard = " ++ g ++ ";" ++ nl
  ++ String.concat nl (ws ++ cs ++ ns) ++ nl
  ++ (match e_fail eff with nil => "" | l => "  // NON PRIS EN CHARGE : " ++ String.concat ", " l ++ nl end)
  ++ "endmodule" ++ nl.
