(** T3, afficheur (palier 18), partie 3 : le texte que [FidPrint2.pnode] écrit à droite du « = » est celui d'un modèle de la
    table de FidReadTable.v, rempli par les opérandes imprimés.

    [rhs_text n xs] recopie, constructeur par constructeur, l'expression de chaîne de [pnode] ; [pnode_rhs] démontre que
    [pnode] produit exactement la déclaration [pdecl nm w (rhs_text n xs)] avec [xs] les opérandes imprimés par [pref].  Toute
    recopie fautive fait échouer la preuve.  [rhs_fill] démontre ensuite [rhs_text n xs = fill (modèle de form_of) args]. *)

From Coq Require Import String Ascii List Arith Bool Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Lib.Struct Kami.Lib.ilist.
Require Import fid.FidSym fid.FidPrint fid.FidSVTree fid.FidFlat fid.FidPrint2 fid.FidRead fid.FidReadTable.
Import ListNotations.
Local Open Scope string_scope.

Definition operands (n: sv) : list sv :=
  match n with
  | VVar _ _ | VLit _ _ => nil
  | VNotB a | VInv _ a | VNeg _ a | VSlice _ _ a | VZext _ a | VSext _ _ a => [a]
  | VAndB a b | VOrB a b | VAdd _ a b | VSub _ a b | VAnd a b | VOr a b | VXor a b | VSll _ a b | VSrl a b | VSra _ a b
  | VConcat _ a b | VIndex _ a b | VIndexC _ _ a b | VEq a b | VLt a b | VSlt _ a b
  | VMul _ a b | VUdiv _ a b | VUmod a b | VSquot _ a b | VSrem _ a b => [a; b]
  | VUpdV _ a b c | VUpdC _ _ a b c | VMux a b c => [a; b; c]
  end.

Fixpoint prefs (base: nat) (l: list sv) (st: PS) : list string * PS :=
  match l with
  | nil => (nil, st)
  | a :: r => let '(x, st1) := pref base a st in let '(xs, st2) := prefs base r st1 in (x :: xs, st2)
  end.

Definition rhs_text (n: sv) (xs: list string) : string :=
  match n, xs with
  | VNotB _, [x] => "!" ++ x
  | VAndB _ _, [x; y] => x ++ " && " ++ y
  | VOrB _ _, [x; y] => x ++ " || " ++ y
  | VInv _ _, [x] => "~" ++ x
  | VNeg _ _, [x] => "-" ++ x
  | VAdd _ _ _, [x; y] => x ++ " + " ++ y
  | VSub _ _ _, [x; y] => x ++ " - " ++ y
  | VAnd _ _, [x; y] => x ++ " & " ++ y
  | VOr _ _, [x; y] => x ++ " | " ++ y
  | VXor _ _, [x; y] => x ++ " ^ " ++ y
  | VSll _ _ _, [x; y] => x ++ " << " ++ y
  | VSrl _ _, [x; y] => x ++ " >> " ++ y
  | VSra _ _ _, [x; y] => "$signed(" ++ x ++ ") >>> " ++ y
  | VConcat _ _ _, [x; y] => cat [x; y]
  | VSlice w lo _, [x] => sl x (lo + w - 1) lo
  | VZext m2 a, [x] =>
    let m1 := svw a in
    if Nat.leb m2 m1 then sl x (m2 - 1) 0 else "{" ++ zeros (m2 - m1) ++ ", " ++ x ++ "}"
  | VSext m1 m2 _, [x] =>
    if Nat.leb m2 m1 then sl x (m2 - 1) 0
    else "{{" ++ nstr (m2 - m1) ++ "{" ++ sl x (m1 - 1) (m1 - 1) ++ "}}, " ++ x ++ "}"
  | VIndex w _ _, [y; x] => y ++ "[" ++ x ++ " * " ++ nstr w ++ " +: " ++ nstr w ++ "]"
  | VIndexC w _ _ _, [y; x] => y ++ "[" ++ x ++ " * " ++ nstr w ++ " +: " ++ nstr w ++ "]"
  | VUpdV w a _ _, [y; z; x] => upd (svw a) w y z x
  | VUpdC w _ a _ _, [y; z; x] => upd (svw a) w y z x
  | VMux _ _ _, [z; x; y] => z ++ " ? " ++ x ++ " : " ++ y
  | VEq _ _, [x; y] => if String.eqb x "" then "1'b1" else x ++ " == " ++ y
  | VLt _ _, [x; y] => x ++ " < " ++ y
  | VSlt _ _ _, [x; y] => "$signed(" ++ x ++ ") < $signed(" ++ y ++ ")"
  | VMul _ _ _, [x; y] => x ++ " * " ++ y
  | VUdiv _ _ _, [x; y] => x ++ " / " ++ y
  | VUmod _ _, [x; y] => x ++ " % " ++ y
  | VSquot _ _ _, [x; y] => "$signed(" ++ x ++ ") / $signed(" ++ y ++ ")"
  | VSrem _ _ _, [x; y] => "$signed(" ++ x ++ ") % $signed(" ++ y ++ ")"
  | _, _ => ""
  end.

(** [pnode] écrit exactement la déclaration de [rhs_text] (sauf pour les feuilles, qui n'écrivent rien). *)
Theorem pnode_rhs base k w n st : operands n <> nil ->
  pnode base k w n st =
    let '(xs, st') := prefs base (operands n) st in pdecl ("t" ++ nstr (base + k)) w (rhs_text n xs) st'.
Proof.
  intro Hop.
  destruct n; cbn [operands] in Hop; try (exfalso; apply Hop; reflexivity);
    cbn [operands prefs pnode rhs_text];
    repeat match goal with
           | |- context [pref ?b ?a ?s] => destruct (pref b a s) as [? ?]
           end;
    reflexivity.
Qed.

(** * Le modèle de la table et les arguments d'une expression imprimée *)

Definition form_of (n: sv) (xs: list string) : option (nat * list string) :=
  match n, xs with
  | VNotB _, [x] => Some (0, [x])
  | VAndB _ _, [x; y] => Some (1, [x; y])
  | VOrB _ _, [x; y] => Some (2, [x; y])
  | VInv _ _, [x] => Some (3, [x])
  | VNeg _ _, [x] => Some (4, [x])
  | VAdd _ _ _, [x; y] => Some (5, [x; y])
  | VSub _ _ _, [x; y] => Some (6, [x; y])
  | VAnd _ _, [x; y] => Some (7, [x; y])
  | VOr _ _, [x; y] => Some (8, [x; y])
  | VXor _ _, [x; y] => Some (9, [x; y])
  | VSll _ _ _, [x; y] => Some (10, [x; y])
  | VSrl _ _, [x; y] => Some (11, [x; y])
  | VSra _ _ _, [x; y] => Some (12, [x; y])
  | VConcat _ _ _, [x; y] =>
    Some (if String.eqb x "" then (if String.eqb y "" then (15, nil) else (14, [y]))
          else (if String.eqb y "" then (14, [x]) else (13, [x; y])))
  | VSlice w lo _, [x] => Some (16, [x; nstr (lo + w - 1); nstr lo])
  | VZext m2 a, [x] =>
    if Nat.leb m2 (svw a) then Some (16, [x; nstr (m2 - 1); nstr 0]) else Some (17, [nstr (m2 - svw a); x])
  | VSext m1 m2 _, [x] =>
    if Nat.leb m2 m1 then Some (16, [x; nstr (m2 - 1); nstr 0])
    else Some (18, [nstr (m2 - m1); x; nstr (m1 - 1); nstr (m1 - 1); x])
  | VIndex w _ _, [y; x] => Some (19, [y; x; nstr w; nstr w])
  | VIndexC w _ _ _, [y; x] => Some (19, [y; x; nstr w; nstr w])
  | VUpdV w a _ _, [y; z; x] =>
    Some (20, [y; nstr (svw a - w); nstr w; z; nstr w; nstr (svw a - w); x; z; nstr w])
  | VUpdC w _ a _ _, [y; z; x] =>
    Some (20, [y; nstr (svw a - w); nstr w; z; nstr w; nstr (svw a - w); x; z; nstr w])
  | VMux _ _ _, [z; x; y] => Some (21, [z; x; y])
  | VEq _ _, [x; y] => if String.eqb x "" then Some (22, nil) else Some (23, [x; y])
  | VLt _ _, [x; y] => Some (24, [x; y])
  | VSlt _ _ _, [x; y] => Some (25, [x; y])
  | VMul _ _ _, [x; y] => Some (26, [x; y])
  | VUdiv _ _ _, [x; y] => Some (27, [x; y])
  | VUmod _ _, [x; y] => Some (28, [x; y])
  | VSquot _ _ _, [x; y] => Some (29, [x; y])
  | VSrem _ _ _, [x; y] => Some (30, [x; y])
  | _, _ => None
  end.

Lemma sassoc (a b c: string) : (a ++ b) ++ c = a ++ (b ++ c).
Proof. induction a as [|x a IH]; [reflexivity|cbn; rewrite IH; reflexivity]. Qed.

Ltac sn := try cbn [rhs_text]; try unfold FidPrint.upd; try unfold FidPrint.zeros; try unfold FidPrint.sl;
           cbn [fill nth tbl bin String.concat filter negb];
           repeat rewrite ?sassoc, ?append_nil_r; reflexivity.

Theorem rhs_fill n xs i args :
  form_of n xs = Some (i, args) -> rhs_text n xs = fill (nth i tbl nil) args.
Proof.
  intro H.
  destruct n; cbn [form_of] in H;
    destruct xs as [|p1 [|p2 [|p3 [|p4 xs']]]]; try discriminate.
  all: try (injection H as <- <-; sn).
  - (* VConcat *)
    destruct (String.eqb p1 "") eqn:E1; destruct (String.eqb p2 "") eqn:E2; injection H as <- <-;
      cbn [rhs_text]; unfold FidPrint.cat, nonempty; cbn [filter]; rewrite ?E1, ?E2; cbn [negb filter String.concat fill nth tbl];
      repeat rewrite ?sassoc, ?append_nil_r; reflexivity.
  - (* VZext *)
    destruct (Nat.leb w (svw n)) eqn:E; injection H as <- <-; cbn [rhs_text]; rewrite E; sn.
  - (* VSext *)
    destruct (Nat.leb w2 w1) eqn:E; injection H as <- <-; cbn [rhs_text]; rewrite E; sn.
  - (* VEq *)
    revert H; cbn [rhs_text]; destruct (String.eqb p1 "") eqn:E; intro H; injection H as <- <-; sn.
Qed.
