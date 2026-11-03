(** T3, fidélité (étape 1) : impression en SystemVerilog des effets symboliques d'une règle ([FidSym]).
    Chaque nœud d'expression devient un fil [wire [W-1:0] tN = … ;] calculé sur les noms de ses enfants, ce
    qui permet les sélections de bits.  Ce traducteur reste dans la base de confiance (relu, contrôlé par des
    mutants) ; les opérateurs [Mul]/[Div]/[Rem] ne sont pas traduits : ils deviennent des entrées coupées,
    comme dans le montage de [t3-sched]. *)

From Coq Require Import String List ZArith Arith.
Require Import Kami.Lib.Word Kami.Syntax Kami.Lib.Struct Kami.Lib.ilist.
Require Import fid.FidSym.
Import ListNotations.
Local Open Scope string_scope.

(** Noms Verilog : le point des registres des files de Kami ([full.w2d]) devient un souligné. *)
Fixpoint sanit (x: string) : string :=
  match x with
  | EmptyString => EmptyString
  | String c r => String (if Ascii.eqb c (Ascii.ascii_of_nat 46) then Ascii.ascii_of_nat 95 else c) (sanit r)
  end.

Record PS := mkPS { ps_n : nat; ps_decl : list string; ps_vars : list (string * nat) }.

Definition wdecl (w: nat) : string := if Nat.leb w 1 then "" else "[" ++ nstr (w - 1) ++ ":0] ".

(** Les valeurs de largeur nulle ([Bit 0], structure vide) n'ont pas de fil : leur nom est vide, et les
    concaténations les omettent. *)
Definition nonempty (l: list string) : list string := filter (fun x => negb (String.eqb x "")) l.
Definition cat (l: list string) : string := "{" ++ String.concat ", " (nonempty l) ++ "}".

Definition emit (w: nat) (rhs: string) (st: PS) : string * PS :=
  if Nat.eqb w 0 then ("", st) else
  let nm := "t" ++ nstr (ps_n st) in
  (nm, mkPS (S (ps_n st)) (("  wire " ++ wdecl w ++ nm ++ " = " ++ rhs ++ ";") :: ps_decl st) (ps_vars st)).

Definition addvar (nm: string) (w: nat) (st: PS) : PS :=
  if existsb (fun p => String.eqb (fst p) nm) (ps_vars st) then st
  else mkPS (ps_n st) (ps_decl st) ((nm, w) :: ps_vars st).

(** Opérateur coupé : une entrée libre de la référence, nommée par le numéro du fil. *)
Definition cut (w: nat) (op: string) (st: PS) : string * PS :=
  let nm := "cut" ++ nstr (ps_n st) ++ "_" ++ op in
  (nm, mkPS (S (ps_n st)) (ps_decl st) ((nm, w) :: ps_vars st)).

Definition sl (x: string) (hi lo: nat) : string := x ++ "[" ++ nstr hi ++ ":" ++ nstr lo ++ "]".
Definition zeros (n: nat) : string := nstr n ++ "'b0".

Definition upd (W w: nat) (y z x: string) : string :=
  "(" ++ y ++ " & ~({" ++ zeros (W - w) ++ ", {" ++ nstr w ++ "{1'b1}}} << (" ++ z ++ " * " ++ nstr w ++ ")))"
  ++ " | ({" ++ zeros (W - w) ++ ", " ++ x ++ "} << (" ++ z ++ " * " ++ nstr w ++ "))".

Fixpoint pw {k} (e: SExp k) (st: PS) {struct e} : string * PS :=
  match e with
  | SVar k0 x => (sanit x, addvar (sanit x) (kw k0) st)
  | @SConst k0 c => emit (kw k0) (pconst c) st
  | SUniBool _ a => let '(x, st) := pw a st in emit 1 ("!" ++ x) st
  | SBinBool o a b =>
    let '(x, st) := pw a st in let '(y, st) := pw b st in
    emit 1 (x ++ (match o with AndB => " && " | OrB => " || " end) ++ y) st
  | SUniBit o a =>
    let '(x, st) := pw a st in
    match o with
    | Inv n => emit n ("~" ++ x) st
    | Neg n => emit n ("-" ++ x) st
    | ConstExtract m1 m2 m3 => emit m2 (sl x (m1 + m2 - 1) m1) st
    | Trunc m1 m2 => emit m1 (sl x (m1 - 1) 0) st
    | TruncLsb m1 m2 => emit m2 (sl x (m1 + m2 - 1) m1) st
    | ZeroExtendTrunc m1 m2 =>
      emit m2 (if Nat.leb m2 m1 then sl x (m2 - 1) 0 else "{" ++ zeros (m2 - m1) ++ ", " ++ x ++ "}") st
    | SignExtendTrunc m1 m2 =>
      emit m2 (if Nat.leb m2 m1 then sl x (m2 - 1) 0
               else "{{" ++ nstr (m2 - m1) ++ "{" ++ sl x (m1 - 1) (m1 - 1) ++ "}}, " ++ x ++ "}") st
    end
  | SBinBit o a b =>
    let '(x, st) := pw a st in let '(y, st) := pw b st in
    match o with
    | Add n => emit n (x ++ " + " ++ y) st
    | Sub n => emit n (x ++ " - " ++ y) st
    | Mul n _ => cut n "mul" st
    | Div n _ => cut n "div" st
    | Rem n _ => cut n "rem" st
    | Band n => emit n (x ++ " & " ++ y) st
    | Bor n => emit n (x ++ " | " ++ y) st
    | Bxor n => emit n (x ++ " ^ " ++ y) st
    | Sll n m => emit n (x ++ " << " ++ y) st
    | Srl n m => emit n (x ++ " >> " ++ y) st
    | Sra n m => emit n ("$signed(" ++ x ++ ") >>> " ++ y) st
    | Concat m1 m2 => emit (m2 + m1) (cat [x; y]) st
    end
  | SBinBitBool o a b =>
    let '(x, st) := pw a st in let '(y, st) := pw b st in
    match o with
    | Lt _ => emit 1 (x ++ " < " ++ y) st
    | Slt _ => emit 1 ("$signed(" ++ x ++ ") < $signed(" ++ y ++ ")") st
    end
  | @SITE k0 c a b =>
    let '(z, st) := pw c st in let '(x, st) := pw a st in let '(y, st) := pw b st in
    emit (kw k0) (z ++ " ? " ++ x ++ " : " ++ y) st
  | SEq a b => let '(x, st) := pw a st in let '(y, st) := pw b st in
    emit 1 (if String.eqb x "" then "1'b1" else x ++ " == " ++ y) st
  | @SReadIndex i k0 idx v =>
    let '(x, st) := pw idx st in let '(y, st) := pw v st in
    emit (kw k0) (y ++ "[" ++ x ++ " * " ++ nstr (kw k0) ++ " +: " ++ nstr (kw k0) ++ "]") st
  | @SReadField _ ls i s0 =>
    let '(x, st) := pw s0 st in
    emit (kw (FieldKind ls i)) (sl x (field_off ls i + kw (FieldKind ls i) - 1) (field_off ls i)) st
  | @SBuildVector n k0 v =>
    let '(l, st) := (fix pv m (v: Vec (SExp n) m) (st: PS) {struct v} : list string * PS :=
                       match v with
                       | Vec0 c => let '(x, st) := pw c st in ([x], st)
                       | VecNext v1 v2 => let '(l1, st) := pv _ v1 st in let '(l2, st) := pv _ v2 st in (interleave l1 l2, st)
                       end) k0 v st in
    emit (Nat.pow 2 k0 * kw n) (cat (rev l)) st
  | @SBuildStruct n attrs il =>
    let '(l, st) := (fix pi m (ats: Vector.t (Attribute Kind) m)
                         (il: ilist (fun a => SExp (attrType a)) ats) (st: PS) {struct il} : list string * PS :=
                       match il with
                       | @inil _ _ => (nil, st)
                       | @icons _ _ _ _ _ x il' => let '(y, st) := pw x st in let '(r, st) := pi _ _ il' st in (y :: r, st)
                       end) n attrs il st in
    emit (fields_w attrs) (cat l) st
  | @SUpdateVector i k0 v idx x0 =>
    let '(y, st) := pw v st in let '(z, st) := pw idx st in let '(x, st) := pw x0 st in
    emit (Nat.pow 2 i * kw k0) (upd (Nat.pow 2 i * kw k0) (kw k0) y z x) st
  | @SReadArrayIndex i k0 _ idx v =>
    let '(x, st) := pw idx st in let '(y, st) := pw v st in
    emit (kw k0) (y ++ "[" ++ x ++ " * " ++ nstr (kw k0) ++ " +: " ++ nstr (kw k0) ++ "]") st
  | @SBuildArray n k0 v =>
    let '(l, st) := (fix pa m (v: Vector.t (SExp n) m) (st: PS) {struct v} : list string * PS :=
                       match v with
                       | Vector.nil _ => (nil, st)
                       | Vector.cons _ c _ v' => let '(x, st) := pw c st in let '(r, st) := pa _ v' st in (x :: r, st)
                       end) k0 v st in
    emit (k0 * kw n) (cat (rev l)) st
  | @SUpdateArray k0 sz i v idx x0 =>
    let '(y, st) := pw v st in let '(z, st) := pw idx st in let '(x, st) := pw x0 st in
    emit (S sz * kw k0) (upd (S sz * kw k0) (kw k0) y z x) st
  end.

(** Écritures d'un même registre dans des branches exclusives : une seule sortie, condition = disjonction,
    valeur = [ITE] sur la condition de chaque écriture (la dernière l'emporte, ce qui est sans effet quand les
    conditions sont exclusives, comme l'exige la sémantique de Kami). *)
Definition WEnt := (string * { k : Kind & (BExp * SE k)%type })%type.

Fixpoint merge_one (c: BExp) (r: string) (k: Kind) (v: SE k) (acc: list WEnt) : list WEnt :=
  match acc with
  | nil => [(r, existT _ k (c, v))]
  | (r0, existT _ k0 (c0, v0)) :: acc' =>
    if String.eqb r0 r then
      match decKind k0 k with
      | left H => (r0, existT _ k (eOr c c0, SITE c v (eq_rect k0 SE v0 k H))) :: acc'
      | right _ => (r0, existT _ k0 (c0, v0)) :: merge_one c (r ++ "_KIND") k v acc'
      end
    else (r0, existT _ k0 (c0, v0)) :: merge_one c r k v acc'
  end.

Fixpoint merge_writes (l: list (BExp * string * { k : Kind & SE k })) (acc: list WEnt) : list WEnt :=
  match l with
  | nil => acc
  | (c, r, existT _ k v) :: l' => merge_writes l' (merge_one c r k v acc)
  end.

Definition nl : string := String (Ascii.ascii_of_nat 10) EmptyString.

Fixpoint p_writes (l: list WEnt) (st: PS) : list string * PS :=
  match l with
  | nil => (nil, st)
  | (r, existT _ k (c, v)) :: l' =>
    let '(x, st) := pw c st in let '(y, st) := pw v st in
    let '(rest, st) := p_writes l' st in
    (("  assign we_" ++ sanit r ++ " = " ++ x ++ ";" ++ nl ++ "  assign wv_" ++ sanit r ++ " = " ++ y ++ ";") :: rest, st)
  end.

Fixpoint p_calls (l: list (BExp * string * SignatureT * nat * { k : Kind & SE k })) (st: PS) : list string * PS :=
  match l with
  | nil => (nil, st)
  | (c, m, s, n, existT _ k v) :: l' =>
    let '(x, st) := pw c st in let '(y, st) := pw v st in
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
    let '(x, st) := pw c st in let '(z, st) := pw b st in let '(y, st) := pw p st in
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
Definition sv_rule (name: string) (eff: Eff) : string :=
  let st0 := mkPS 0 nil nil in
  let '(g, st1) := pw (e_guard eff) st0 in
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
