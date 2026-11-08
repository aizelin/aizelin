(** T3, palier 19, partie 1 : une sémantique du texte SystemVerilog des références, écrite d'après la norme.

    Ce fichier est la SPÉCIFICATION : il ne dépend de rien du projet (ni de l'arbre [sv], ni de l'afficheur, ni de Kami).  Il
    définit, pour le fragment de SystemVerilog qu'emploient les références de [scripts/fid-gen.sh] :
    - un lexeur ([slex]) : blancs ignorés, identifiants [A-Za-z_][A-Za-z0-9_$]*, identifiants système [$signed], nombres
      décimaux, littéraux dimensionnés [<taille>'<base><chiffres>] (bases b, o, d, h ; pas de x/z), opérateurs par plus long
      préfixe (y compris des opérateurs que l'analyseur refuse, pour ne jamais couper un opérateur long en morceaux
      acceptés) ; tout autre caractère est refusé ;
    - un analyseur ([p_expr], [read_mod]) : priorités et associativités de la table 11-2 d'IEEE 1800-2017 pour les opérateurs
      retenus ([?:] ; [||] ; [&&] ; [|] ; [^] ; [&] ; [==] ; [<] ; [<< >> >>>] ; [+ -] ; [*] ; unaires [~ - !]), sélections
      [x[h:l]] et [x[e +: k]], concaténation et réplication, [$signed( )] ; un module [module N (ports); items endmodule]
      dont les ports sont [input wire] / [output wire] et les items [wire [h:0] n = e;] et [assign n = e;] ;
    - un évaluateur ([ev]) : la règle des largeurs et des signes d'IEEE 1800-2017 §11.6 et §11.8 — type de l'expression
      déterminé par ses opérandes (signée seulement si tous le sont), largeur = maximum de celle de la cible et de la largeur
      propre, propagation aux opérandes déterminés par le contexte, extension de signe seulement si le type propagé est
      signé ; opérandes auto-déterminés de [!], [&&], [||], des comparaisons (largeur commune des deux opérandes), du
      sélecteur de [?:], des concaténations, des quantités de décalage (toujours non signées) et des indices ; une
      sélection hors bornes ou un indice négatif est indéfini (résultat [None]) ;
    - l'évaluation d'un module ([mod_eval]) : chaque entrée porte sa valeur réduite à sa largeur, chaque fil vaut son
      expression évaluée dans le contexte de sa largeur, puis tronquée ; un nom doit être déclaré une seule fois et AVANT
      tout usage (pas de fil implicite), une sortie n'est lue par aucune expression et reçoit exactement une affectation.

    Ce qui est accepté ici et que l'analyseur de Yosys accepte aussi doit avoir le même sens : c'est la base de confiance
    de ce palier, relue contre la norme et recoupée sur Yosys ([scripts/fid-svsem-yosys.sh]).  Être plus strict que la norme
    est sans danger (le contrôle échoue) ; être plus permissif avec un autre sens serait une faute. *)

From Coq Require Import String Ascii List ZArith Arith Bool Lia.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

(** * Caractères *)

Definition cn (c: ascii) : nat := Ascii.nat_of_ascii c.
Definition is_digit (c: ascii) : bool := Nat.leb 48 (cn c) && Nat.leb (cn c) 57.
Definition is_alpha (c: ascii) : bool :=
  (Nat.leb 65 (cn c) && Nat.leb (cn c) 90) || (Nat.leb 97 (cn c) && Nat.leb (cn c) 122).
Definition is_idst (c: ascii) : bool := is_alpha c || Nat.eqb (cn c) 95.
Definition is_idch (c: ascii) : bool := is_idst c || is_digit c || Nat.eqb (cn c) 36.
Definition is_ws (c: ascii) : bool :=
  Nat.eqb (cn c) 32 || Nat.eqb (cn c) 9 || Nat.eqb (cn c) 10 || Nat.eqb (cn c) 13.

Definition hexv (c: ascii) : option Z :=
  let n := cn c in
  if is_digit c then Some (Z.of_nat (n - 48))
  else if Nat.leb 97 n && Nat.leb n 102 then Some (Z.of_nat (n - 87))
  else if Nat.leb 65 n && Nat.leb n 70 then Some (Z.of_nat (n - 55))
  else None.

(** Valeur d'une suite de chiffres en base [b] (soulignés ignorés, mais pas en tête). *)
Fixpoint digits_go (b: Z) (s: string) (acc: Z) : option Z :=
  match s with
  | EmptyString => Some acc
  | String c r =>
    if Nat.eqb (cn c) 95 then digits_go b r acc
    else match hexv c with
         | Some d => if Z.ltb d b then digits_go b r (acc * b + d) else None
         | None => None
         end
  end.

Definition digits_val (b: Z) (s: string) : option Z :=
  match s with
  | EmptyString => None
  | String c _ => if Nat.eqb (cn c) 95 then None else digits_go b s 0
  end.

Fixpoint take_while (p: ascii -> bool) (s: string) : string * string :=
  match s with
  | EmptyString => (EmptyString, EmptyString)
  | String c r => if p c then let '(a, b) := take_while p r in (String c a, b) else (EmptyString, s)
  end.

(** * Lexeur *)

Inductive stok : Type :=
| KId (s: string)            (* identifiant ou mot-clé *)
| KSys (s: string)           (* identifiant système, sans le « $ » *)
| KNum (n: Z)                (* nombre décimal sans taille *)
| KBased (b: Z) (v: Z)       (* « '<base><chiffres> » : base et valeur *)
| KOp (s: string).           (* ponctuation, opérateur *)

Definition ops4 : list string := [">>>="; "<<<="].
Definition ops3 : list string :=
  [">>>"; "<<<"; "==="; "!=="; "<->"; "&&&"; "->>"; "==?"; "!=?"; "<<="; ">>="; "|->"; "|=>"; "#-#"; "#=#"].
Definition ops2 : list string :=
  ["&&"; "||"; "<<"; ">>"; "=="; "!="; "<="; ">="; "+:"; "-:"; "~&"; "~|"; "~^"; "^~"; "**"; "->"; "::"; "++"; "--";
   "+="; "-="; "*="; "/="; "%="; "&="; "|="; "^="; "##"; "(*"; "*)"; ":="; ":/"; "@@"].
Definition ops1 : list string :=
  ["("; ")"; "["; "]"; "{"; "}"; ","; ";"; ":"; "?"; "+"; "-"; "*"; "/"; "%"; "&"; "|"; "^"; "~"; "!"; "<"; ">";
   "="; "@"; "#"; "."].

Fixpoint prefix_rest (p s: string) : option string :=
  match p, s with
  | EmptyString, _ => Some s
  | String a p', String b s' => if Ascii.eqb a b then prefix_rest p' s' else None
  | _, _ => None
  end.

Fixpoint first_op (l: list string) (s: string) : option (string * string) :=
  match l with
  | nil => None
  | o :: l' => match prefix_rest o s with Some r => Some (o, r) | None => first_op l' s end
  end.

Definition op_at (s: string) : option (string * string) :=
  match first_op ops4 s with
  | Some r => Some r
  | None => match first_op ops3 s with
            | Some r => Some r
            | None => match first_op ops2 s with Some r => Some r | None => first_op ops1 s end
            end
  end.

Definition base_of (c: ascii) : option Z :=
  let n := cn c in
  if Nat.eqb n 98 || Nat.eqb n 66 then Some 2
  else if Nat.eqb n 111 || Nat.eqb n 79 then Some 8
  else if Nat.eqb n 100 || Nat.eqb n 68 then Some 10
  else if Nat.eqb n 104 || Nat.eqb n 72 then Some 16
  else None.

Definition is_numch (c: ascii) : bool := is_digit c || Nat.eqb (cn c) 95.

(** Chaque pas consomme au moins un caractère : [String.length s + 1] pas suffisent. *)
Fixpoint slex_go (fuel: nat) (s: string) (acc: list stok) : option (list stok) :=
  match fuel with
  | O => None
  | S f =>
    match s with
    | EmptyString => Some (rev' acc)
    | String c r =>
      if is_ws c then slex_go f r acc
      else if is_idst c then
        let '(a, b) := take_while is_idch r in slex_go f b (KId (String c a) :: acc)
      else if Nat.eqb (cn c) 36 then
        let '(a, b) := take_while is_idch r in
        match a with EmptyString => None | _ => slex_go f b (KSys a :: acc) end
      else if is_digit c then
        let '(a, b) := take_while is_numch r in
        match digits_val 10 (String c a) with Some v => slex_go f b (KNum v :: acc) | None => None end
      else if Nat.eqb (cn c) 39 then
        match r with
        | String bc r' =>
          match base_of bc with
          | Some bs =>
            let '(a, b) := take_while is_idch r' in
            match digits_val bs a with Some v => slex_go f b (KBased bs v :: acc) | None => None end
          | None => None
          end
        | EmptyString => None
        end
      else
        match op_at s with Some (o, r') => slex_go f r' (KOp o :: acc) | None => None end
    end
  end.

Definition slex (s: string) : option (list stok) := slex_go (S (String.length s)) s nil.

(** * Expressions (feuilles de type quelconque : des noms pour le texte) *)

Inductive uop := UNot | UNeg | ULNot.
Inductive bop := BAdd | BSub | BMul | BAnd | BOr | BXor | BShl | BShr | BAshr | BEq | BLt | BLAnd | BLOr.

Inductive gexpr (A: Type) : Type :=
| GId (a: A)
| GDec (n: Z)                          (* nombre décimal sans taille : 32 bits, signé *)
| GSized (w: nat) (v: Z)               (* littéral dimensionné, non signé *)
| GUn (o: uop) (e: gexpr A)
| GBin (o: bop) (e1 e2: gexpr A)
| GCond (c a b: gexpr A)
| GCat (a b: gexpr A)                  (* {a, b} *)
| GRep (n: nat) (a: gexpr A)           (* {n{a}} ; {a} est {1{a}} *)
| GSel (a: A) (hi lo: nat)             (* a[hi:lo] *)
| GPart (a: A) (b: gexpr A) (k: nat)   (* a[b +: k] *)
| GSigned (e: gexpr A).

Arguments GId {A} a. Arguments GDec {A} n. Arguments GSized {A} w v. Arguments GUn {A} o e.
Arguments GBin {A} o e1 e2. Arguments GCond {A} c a b. Arguments GCat {A} a b. Arguments GRep {A} n a.
Arguments GSel {A} a hi lo. Arguments GPart {A} a b k. Arguments GSigned {A} e.

Definition expr := gexpr string.

(** * Analyseur *)

Definition is_op (t: stok) (s: string) : bool := match t with KOp o => String.eqb o s | _ => false end.
Definition is_kwd (t: stok) (s: string) : bool := match t with KId o => String.eqb o s | _ => false end.

Definition keywords : list string :=
  ["module"; "endmodule"; "input"; "output"; "inout"; "wire"; "reg"; "logic"; "assign"; "signed"; "unsigned";
   "begin"; "end"; "if"; "else"; "always"; "initial"; "parameter"; "localparam"; "function"; "endfunction";
   "case"; "endcase"; "generate"; "endgenerate"; "integer"; "genvar"; "supply0"; "supply1"; "tri"; "wand"; "wor";
   "assert"; "assume"; "property"; "default"; "for"; "while"; "posedge"; "negedge"; "or"; "and"; "not"; "buf"].
Definition is_keyword (x: string) : bool := existsb (String.eqb x) keywords.

Definition bin_of (lvl: nat) (t: stok) : option bop :=
  match t with
  | KOp o =>
    match lvl with
    | 1%nat => if String.eqb o "||" then Some BLOr else None
    | 2%nat => if String.eqb o "&&" then Some BLAnd else None
    | 3%nat => if String.eqb o "|" then Some BOr else None
    | 4%nat => if String.eqb o "^" then Some BXor else None
    | 5%nat => if String.eqb o "&" then Some BAnd else None
    | 6%nat => if String.eqb o "==" then Some BEq else None
    | 7%nat => if String.eqb o "<" then Some BLt else None
    | 8%nat => if String.eqb o "<<" then Some BShl else if String.eqb o ">>" then Some BShr
               else if String.eqb o ">>>" then Some BAshr else None
    | 9%nat => if String.eqb o "+" then Some BAdd else if String.eqb o "-" then Some BSub else None
    | 10%nat => if String.eqb o "*" then Some BMul else None
    | _ => None
    end
  | _ => None
  end.

(** [{a}] est [{1{a}}] ; [{a, b, …}] est [{a, {b, …}}] (même valeur et même largeur, non signée). *)
Fixpoint fold_cat (a: expr) (l: list expr) : expr :=
  match l with nil => GRep 1 a | b :: l' => GCat a (fold_cat b l') end.

Definition small_size (n: Z) : bool := Z.ltb 0 n && Z.leb n 65536.

Fixpoint p_expr (f: nat) (ts: list stok) {struct f} : option (expr * list stok) :=
  match f with
  | O => None
  | S g =>
    match p_lvl g 1 ts with
    | Some (c, t :: ts1) =>
      if is_op t "?" then
        match p_expr g ts1 with
        | Some (a, t2 :: ts2) =>
          if is_op t2 ":" then match p_expr g ts2 with Some (b, ts3) => Some (GCond c a b, ts3) | None => None end
          else None
        | _ => None
        end
      else Some (c, t :: ts1)
    | r => r
    end
  end
with p_lvl (f: nat) (lvl: nat) (ts: list stok) {struct f} : option (expr * list stok) :=
  match f with
  | O => None
  | S g =>
    if Nat.ltb 10 lvl then p_unary g ts
    else match p_lvl g (S lvl) ts with Some (a, ts1) => p_loop g lvl a ts1 | None => None end
  end
with p_loop (f: nat) (lvl: nat) (a: expr) (ts: list stok) {struct f} : option (expr * list stok) :=
  match f with
  | O => None
  | S g =>
    match ts with
    | t :: ts1 =>
      match bin_of lvl t with
      | Some o => match p_lvl g (S lvl) ts1 with Some (b, ts2) => p_loop g lvl (GBin o a b) ts2 | None => None end
      | None => Some (a, ts)
      end
    | nil => Some (a, nil)
    end
  end
with p_unary (f: nat) (ts: list stok) {struct f} : option (expr * list stok) :=
  match f with
  | O => None
  | S g =>
    match ts with
    | t :: ts1 =>
      let un := fun o => match p_unary g ts1 with Some (e, r) => Some (GUn o e, r) | None => None end in
      if is_op t "~" then un UNot
      else if is_op t "-" then un UNeg
      else if is_op t "!" then un ULNot
      else p_primary g ts
    | nil => None
    end
  end
with p_primary (f: nat) (ts: list stok) {struct f} : option (expr * list stok) :=
  match f with
  | O => None
  | S g =>
    match ts with
    | KNum n :: KBased b v :: ts1 => if small_size n then Some (GSized (Z.to_nat n) v, ts1) else None
    | KNum n :: ts1 => if Z.ltb n 2147483648 then Some (GDec n, ts1) else None
    | KSys s :: t :: ts1 =>
      if String.eqb s "signed" && is_op t "(" then
        match p_expr g ts1 with
        | Some (e, t2 :: ts2) => if is_op t2 ")" then Some (GSigned e, ts2) else None
        | _ => None
        end
      else None
    | KId x :: ts1 =>
      if is_keyword x then None else
      match ts1 with
      | t :: ts2 =>
        if is_op t "[" then
          match ts2 with
          | KNum hi :: t2 :: KNum lo :: t3 :: ts3 =>
            if is_op t2 ":" && is_op t3 "]" then Some (GSel x (Z.to_nat hi) (Z.to_nat lo), ts3)
            else p_part g x ts2
          | _ => p_part g x ts2
          end
        else Some (GId x, ts1)
      | nil => Some (GId x, nil)
      end
    | t :: ts1 =>
      if is_op t "(" then
        match p_expr g ts1 with
        | Some (e, t2 :: ts2) => if is_op t2 ")" then Some (e, ts2) else None
        | _ => None
        end
      else if is_op t "{" then
        match ts1 with
        | KNum n :: t2 :: ts2 =>
          if is_op t2 "{" then
            match p_list g ts2 with
            | Some (a, l, t3 :: t4 :: ts3) =>
              if is_op t3 "}" && is_op t4 "}" && small_size n then Some (GRep (Z.to_nat n) (fold_cat a l), ts3) else None
            | _ => None
            end
          else p_cat g ts1
        | _ => p_cat g ts1
        end
      else None
    | nil => None
    end
  end
with p_part (f: nat) (x: string) (ts: list stok) {struct f} : option (expr * list stok) :=
  match f with
  | O => None
  | S g =>
    match p_expr g ts with
    | Some (b, t :: KNum k :: t2 :: ts1) =>
      if is_op t "+:" && is_op t2 "]" && small_size k then Some (GPart x b (Z.to_nat k), ts1) else None
    | _ => None
    end
  end
with p_cat (f: nat) (ts: list stok) {struct f} : option (expr * list stok) :=
  match f with
  | O => None
  | S g =>
    match p_list g ts with
    | Some (a, l, t :: ts1) => if is_op t "}" then Some (fold_cat a l, ts1) else None
    | _ => None
    end
  end
with p_list (f: nat) (ts: list stok) {struct f} : option (expr * list expr * list stok) :=
  match f with
  | O => None
  | S g =>
    match p_expr g ts with
    | Some (a, t :: ts1) =>
      if is_op t "," then match p_list g ts1 with Some (b, l, r) => Some (a, b :: l, r) | None => None end
      else Some (a, nil, t :: ts1)
    | _ => None
    end
  end.

(** * Modules *)

Inductive item := IWire (w: nat) (nm: string) (e: expr) | IAssign (nm: string) (e: expr).

Record smod := mkSmod { m_name : string; m_ports : list (bool * nat * string); m_items : list item }.

(** Plage [[hi:0]] facultative : largeur [hi + 1], ou 1 sans plage. *)
Definition p_range (ts: list stok) : option (nat * list stok) :=
  match ts with
  | t :: KNum hi :: t2 :: KNum lo :: t3 :: ts1 =>
    if is_op t "[" then
      (if is_op t2 ":" && is_op t3 "]" && Z.eqb lo 0 && Z.leb 0 hi && Z.ltb hi 65536
       then Some (S (Z.to_nat hi), ts1) else None)
    else Some (1%nat, ts)
  | t :: _ => if is_op t "[" then None else Some (1%nat, ts)
  | nil => Some (1%nat, nil)
  end.

Definition p_name (ts: list stok) : option (string * list stok) :=
  match ts with KId x :: ts1 => if is_keyword x then None else Some (x, ts1) | _ => None end.

Definition p_port (ts: list stok) : option (bool * nat * string * list stok) :=
  match ts with
  | t :: t2 :: ts1 =>
    let dir := if is_kwd t "input" then Some true else if is_kwd t "output" then Some false else None in
    match dir with
    | Some d =>
      if is_kwd t2 "wire" then
        match p_range ts1 with
        | Some (w, ts2) => match p_name ts2 with Some (x, ts3) => Some (d, w, x, ts3) | None => None end
        | None => None
        end
      else None
    | None => None
    end
  | _ => None
  end.

Fixpoint p_ports (f: nat) (ts: list stok) (acc: list (bool * nat * string)) : option (list (bool * nat * string) * list stok) :=
  match f with
  | O => None
  | S g =>
    match p_port ts with
    | Some (d, w, x, t :: ts1) =>
      if is_op t "," then p_ports g ts1 ((d, w, x) :: acc)
      else if is_op t ")" then Some (rev' ((d, w, x) :: acc), ts1)
      else None
    | _ => None
    end
  end.

Fixpoint p_items (f: nat) (fe: nat) (ts: list stok) (acc: list item) : option (list item) :=
  match f with
  | O => None
  | S g =>
    match ts with
    | t :: nil => if is_kwd t "endmodule" then Some (rev' acc) else None
    | t :: ts1 =>
      if is_kwd t "wire" then
        match p_range ts1 with
        | Some (w, ts2) =>
          match p_name ts2 with
          | Some (x, t3 :: ts3) =>
            if is_op t3 "=" then
              match p_expr fe ts3 with
              | Some (e, t4 :: ts4) => if is_op t4 ";" then p_items g fe ts4 (IWire w x e :: acc) else None
              | _ => None
              end
            else None
          | _ => None
          end
        | None => None
        end
      else if is_kwd t "assign" then
        match p_name ts1 with
        | Some (x, t3 :: ts3) =>
          if is_op t3 "=" then
            match p_expr fe ts3 with
            | Some (e, t4 :: ts4) => if is_op t4 ";" then p_items g fe ts4 (IAssign x e :: acc) else None
            | _ => None
            end
          else None
        | _ => None
        end
      else None
    | nil => None
    end
  end.

(** Carburant d'une expression : [64 * (nombre de jetons + 1)] ; il est calculé une fois pour tout le module. *)
Definition p_mod (ts: list stok) : option smod :=
  let n := List.length ts in
  let fe := (64 * S n)%nat in
  match ts with
  | t :: KId nm :: t2 :: ts1 =>
    if is_kwd t "module" && negb (is_keyword nm) && is_op t2 "(" then
      match p_ports (S n) ts1 nil with
      | Some (ps, t3 :: ts2) =>
        if is_op t3 ";" then match p_items (S n) fe ts2 nil with Some its => Some (mkSmod nm ps its) | None => None end
        else None
      | _ => None
      end
    else None
  | _ => None
  end.

Definition read_mod (s: string) : option smod :=
  match slex s with Some ts => p_mod ts | None => None end.

(** * Valeurs, largeurs, signes *)

Definition p2 (w: nat) : Z := 2 ^ Z.of_nat w.
Definition md (w: nat) (z: Z) : Z := z mod p2 w.
(** Interprétation signée d'un vecteur de [w] bits (valeur dans [0, 2^w[). *)
Definition sgn (w: nat) (v: Z) : Z := if Z.ltb (2 * v) (p2 w) then v else v - p2 w.
(** Conversion d'un opérande de largeur [lv] au type et à la taille propagés [(W, s)] (§11.8.2). *)
Definition ext (v: Z) (lv W: nat) (s: bool) : Z := md W (if s then sgn lv v else v).
(** [n] copies concaténées d'un vecteur de [la] bits. *)
Fixpoint zrep (n la: nat) (x: Z) : Z := match n with O => 0 | S m => zrep m la x * p2 la + x end.

Definition notdec {A} (e: gexpr A) : bool := match e with GDec _ => false | _ => true end.

Section Ev.
  Context {A: Type} (lk: A -> option (nat * Z)).

  (** Largeur propre (§11.6.1, table 11-21) ; [None] pour une expression mal formée. *)
  Fixpoint gw (e: gexpr A) : option nat :=
    match e with
    | GId a => match lk a with Some (w, _) => Some w | None => None end
    | GDec _ => Some 32%nat
    | GSized w _ => if Nat.eqb w 0 then None else Some w
    | GUn o a => match gw a with Some x => Some (match o with ULNot => 1%nat | _ => x end) | None => None end
    | GBin o a b =>
      match gw a, gw b with
      | Some x, Some y =>
        Some (match o with
              | BAdd | BSub | BMul | BAnd | BOr | BXor => Nat.max x y
              | BShl | BShr | BAshr => x
              | BEq | BLt | BLAnd | BLOr => 1%nat
              end)
      | _, _ => None
      end
    | GCond c a b => match gw c, gw a, gw b with Some _, Some x, Some y => Some (Nat.max x y) | _, _, _ => None end
    | GCat a b =>
      if notdec a && notdec b then match gw a, gw b with Some x, Some y => Some (x + y)%nat | _, _ => None end
      else None
    | GRep n a =>
      if Nat.eqb n 0 || negb (notdec a) then None else match gw a with Some x => Some (n * x)%nat | None => None end
    | GSel a hi lo =>
      match lk a with
      | Some (w, _) => if Nat.leb lo hi && Nat.ltb hi w then Some (hi - lo + 1)%nat else None
      | None => None
      end
    | GPart a b k => match lk a, gw b with Some _, Some _ => if Nat.eqb k 0 then None else Some k | _, _ => None end
    | GSigned a => gw a
    end.

  (** Signe (§11.8.1) : seuls les nombres sans taille et [$signed] sont signés ; un opérateur arithmétique ou bit à bit
      est signé si ses deux opérandes le sont, un décalage si son opérande gauche l'est. *)
  Fixpoint gs (e: gexpr A) : bool :=
    match e with
    | GId _ | GSized _ _ | GCat _ _ | GRep _ _ | GSel _ _ _ | GPart _ _ _ => false
    | GDec _ | GSigned _ => true
    | GUn ULNot _ => false
    | GUn _ a => gs a
    | GBin o a b =>
      match o with
      | BAdd | BSub | BMul | BAnd | BOr | BXor => gs a && gs b
      | BShl | BShr | BAshr => gs a
      | BEq | BLt | BLAnd | BLOr => false
      end
    | GCond _ a b => gs a && gs b
    end.

  Definition b2 (b: bool) : Z := if b then 1 else 0.

  (** Valeur de [e] évaluée dans le contexte de largeur [W] et de type [s] ; résultat dans [0, 2^W[. *)
  Fixpoint ev (e: gexpr A) (W: nat) (s: bool) {struct e} : option Z :=
    match e with
    | GId a => match lk a with Some (w, v) => Some (ext v w W s) | None => None end
    | GDec n => Some (ext (md 32 n) 32 W s)
    | GSized w v => Some (ext (md w v) w W s)
    | GUn o a =>
      match o with
      | UNot => match ev a W s with Some x => Some (md W (Z.lnot x)) | None => None end
      | UNeg => match ev a W s with Some x => Some (md W (- x)) | None => None end
      | ULNot =>
        match gw a with
        | Some la => match ev a la (gs a) with Some x => Some (ext (b2 (Z.eqb x 0)) 1 W s) | None => None end
        | None => None
        end
      end
    | GBin o a b =>
      match o with
      | BAdd | BSub | BMul | BAnd | BOr | BXor =>
        match ev a W s, ev b W s with
        | Some x, Some y =>
          Some (md W (match o with
                      | BAdd => x + y | BSub => x - y | BMul => x * y
                      | BAnd => Z.land x y | BOr => Z.lor x y | _ => Z.lxor x y
                      end))
        | _, _ => None
        end
      | BShl | BShr | BAshr =>
        match gw b with
        | Some lb =>
          match ev a W s, ev b lb (gs b) with
          | Some x, Some n =>
            Some (md W (match o with
                        | BShl => Z.shiftl x n
                        | BShr => Z.shiftr x n
                        | _ => Z.shiftr (if s then sgn W x else x) n
                        end))
          | _, _ => None
          end
        | None => None
        end
      | BEq | BLt =>
        match gw a, gw b with
        | Some la, Some lb =>
          let L := Nat.max la lb in
          let sc := gs a && gs b in
          match ev a L sc, ev b L sc with
          | Some x, Some y =>
            let r := match o with BEq => Z.eqb x y | _ => if sc then Z.ltb (sgn L x) (sgn L y) else Z.ltb x y end in
            Some (ext (b2 r) 1 W s)
          | _, _ => None
          end
        | _, _ => None
        end
      | BLAnd | BLOr =>
        match gw a, gw b with
        | Some la, Some lb =>
          match ev a la (gs a), ev b lb (gs b) with
          | Some x, Some y =>
            let r := match o with
                     | BLAnd => negb (Z.eqb x 0) && negb (Z.eqb y 0)
                     | _ => negb (Z.eqb x 0) || negb (Z.eqb y 0)
                     end in
            Some (ext (b2 r) 1 W s)
          | _, _ => None
          end
        | _, _ => None
        end
      end
    | GCond c a b =>
      match gw c with
      | Some lc =>
        match ev c lc (gs c) with
        | Some vc => if Z.eqb vc 0 then ev b W s else ev a W s
        | None => None
        end
      | None => None
      end
    | GCat a b =>
      match gw a, gw b with
      | Some la, Some lb =>
        match ev a la (gs a), ev b lb (gs b) with
        | Some x, Some y => Some (ext (x * p2 lb + y) (la + lb) W s)
        | _, _ => None
        end
      | _, _ => None
      end
    | GRep n a =>
      match gw a with
      | Some la => match ev a la (gs a) with Some x => Some (ext (zrep n la x) (n * la) W s) | None => None end
      | None => None
      end
    | GSel a hi lo =>
      match lk a with
      | Some (_, v) => Some (ext (md (hi - lo + 1) (Z.shiftr v (Z.of_nat lo))) (hi - lo + 1) W s)
      | None => None
      end
    | GPart a b k =>
      match lk a, gw b with
      | Some (wa, v), Some lb =>
        match ev b lb (gs b) with
        | Some vb =>
          let base := if gs b then sgn lb vb else vb in
          if Z.leb 0 base && Z.leb (base + Z.of_nat k) (Z.of_nat wa) then Some (ext (md k (Z.shiftr v base)) k W s)
          else None
        | None => None
        end
      | _, _ => None
      end
    | GSigned a =>
      match gw a with
      | Some la => match ev a la (gs a) with Some x => Some (ext x la W s) | None => None end
      | None => None
      end
    end.

  (** Affectation continue à une cible de [w] bits (§10.3, §11.6) : largeur de contexte [max w (largeur propre)], type
      donné par l'expression, puis troncature à [w]. *)
  Definition asg_val (w: nat) (e: gexpr A) : option Z :=
    match gw e with
    | Some le => match ev e (Nat.max w le) (gs e) with Some v => Some (md w v) | None => None end
    | None => None
    end.
End Ev.

(** * Évaluation d'un module *)

Definition venv := list (string * (nat * Z)).

Fixpoint vlk (x: string) (l: venv) : option (nat * Z) :=
  match l with nil => None | (y, p) :: r => if String.eqb x y then Some p else vlk x r end.
Fixpoint nlk (x: string) (l: list (string * nat)) : option nat :=
  match l with nil => None | (y, w) :: r => if String.eqb x y then Some w else nlk x r end.
Fixpoint zlk (x: string) (l: list (string * Z)) : option Z :=
  match l with nil => None | (y, v) :: r => if String.eqb x y then Some v else zlk x r end.

Definition is_some {T} (o: option T) : bool := match o with Some _ => true | None => false end.

(** Ports : un nom neuf, une largeur non nulle ; une entrée reçoit [iota nm] réduit à sa largeur. *)
Fixpoint run_ports (ps: list (bool * nat * string)) (iota: string -> Z) (env: venv) (outs: list (string * nat))
  : option (venv * list (string * nat)) :=
  match ps with
  | nil => Some (env, outs)
  | (isin, w, nm) :: r =>
    if Nat.eqb w 0 || is_some (vlk nm env) || is_some (nlk nm outs) then None
    else if isin then run_ports r iota ((nm, (w, md w (iota nm))) :: env) outs
    else run_ports r iota env ((nm, w) :: outs)
  end.

(** Items dans l'ordre du texte : un fil se déclare une fois, avec un nom neuf, et ne lit que des noms déjà déclarés ;
    une affectation vise une sortie pas encore affectée.  À la fin, toutes les sorties sont affectées. *)
Fixpoint run_items (its: list item) (env: venv) (outs: list (string * nat)) (done: list (string * Z))
  : option (list (string * Z)) :=
  match its with
  | nil => if forallb (fun p => is_some (zlk (fst p) done)) outs then Some done else None
  | IWire w nm e :: r =>
    if Nat.eqb w 0 || is_some (vlk nm env) || is_some (nlk nm outs) then None
    else match asg_val (fun x => vlk x env) w e with
         | Some v => run_items r ((nm, (w, v)) :: env) outs done
         | None => None
         end
  | IAssign nm e :: r =>
    match nlk nm outs with
    | Some w =>
      if is_some (zlk nm done) then None
      else match asg_val (fun x => vlk x env) w e with
           | Some v => run_items r env outs ((nm, v) :: done)
           | None => None
           end
    | None => None
    end
  end.

Definition mod_eval (m: smod) (iota: string -> Z) : option (list (string * Z)) :=
  match run_ports (m_ports m) iota nil nil with
  | Some (env, outs) => run_items (m_items m) env outs nil
  | None => None
  end.

(** * Exemples (contre-épreuves de la spécification) *)

Definition ev_text (s: string) (m: list (string * (nat * Z))) (W: nat) : option Z :=
  match slex s with
  | Some ts => match p_expr 1000 ts with
               | Some (e, nil) => let lk := fun x => vlk x m in
                                  match gw lk e with Some L => ev lk e (Nat.max W L) (gs e) | None => None end
               | _ => None
               end
  | None => None
  end.

(** Priorités : [a + b * c], [a | b & c], [a ^ b & c]. *)
Example ex_prec1 : ev_text "a + b * c" [("a", (8%nat, 1)); ("b", (8%nat, 2)); ("c", (8%nat, 3))] 8 = Some 7.
Proof. vm_compute. reflexivity. Qed.
Example ex_prec2 : ev_text "a | b & c" [("a", (4%nat, 1)); ("b", (4%nat, 6)); ("c", (4%nat, 3))] 4 = Some 3.
Proof. vm_compute. reflexivity. Qed.
(** Extension de signe seulement si l'expression est signée : [$signed(a) >>> 1] sur 4 bits, puis mélangé à un non signé. *)
Example ex_ashr : ev_text "$signed(a) >>> b" [("a", (4%nat, 8)); ("b", (2%nat, 1))] 4 = Some 12.
Proof. vm_compute. reflexivity. Qed.
Example ex_ashr_mixed : ev_text "($signed(a) >>> b) + c" [("a", (4%nat, 8)); ("b", (2%nat, 1)); ("c", (4%nat, 0))] 4 = Some 4.
Proof. vm_compute. reflexivity. Qed.
(** Comparaison signée à la largeur commune. *)
Example ex_slt : ev_text "$signed(a) < $signed(b)" [("a", (4%nat, 15)); ("b", (4%nat, 1))] 1 = Some 1.
Proof. vm_compute. reflexivity. Qed.
(** La largeur du contexte compte : [~a] sur 8 bits avec [a] de 4 bits. *)
Example ex_not_ctx : ev_text "~a" [("a", (4%nat, 0))] 8 = Some 255.
Proof. vm_compute. reflexivity. Qed.
(** Sélection indexée : hors bornes, indéfini. *)
Example ex_part : ev_text "y[x * 4 +: 4]" [("y", (8%nat, 171)); ("x", (1%nat, 1))] 4 = Some 10.
Proof. vm_compute. reflexivity. Qed.
Example ex_part_out : ev_text "y[x * 4 +: 4]" [("y", (8%nat, 171)); ("x", (2%nat, 2))] 4 = None.
Proof. vm_compute. reflexivity. Qed.
(** Littéraux, concaténation, réplication. *)
Example ex_cat : ev_text "{{2{x[1:1]}}, x}" [("x", (2%nat, 2))] 4 = Some 14.
Proof. vm_compute. reflexivity. Qed.
Example ex_lit : ev_text "8'hA5" nil 8 = Some 165.
Proof. vm_compute. reflexivity. Qed.
(** Refus : un nombre sans taille dans une concaténation, un nom inconnu, un opérateur non retenu, un littéral de taille 0. *)
Example ex_ref1 : ev_text "{1, x}" [("x", (2%nat, 2))] 4 = None. Proof. vm_compute. reflexivity. Qed.
Example ex_ref2 : ev_text "x + z" [("x", (2%nat, 2))] 4 = None. Proof. vm_compute. reflexivity. Qed.
Example ex_ref3 : ev_text "x <= x" [("x", (2%nat, 2))] 4 = None. Proof. vm_compute. reflexivity. Qed.
Example ex_ref4 : ev_text "{0'b0, x}" [("x", (2%nat, 2))] 4 = None. Proof. vm_compute. reflexivity. Qed.

(** Un module complet. *)
Example ex_mod :
  match read_mod "module m (
  input wire [3:0] a,
  output wire [3:0] o
);
  wire [3:0] t0 = a + 4'h1;
  assign o = t0;
endmodule
" with
  | Some m => mod_eval m (fun _ => 15)
  | None => None
  end = Some [("o", 0)].
Proof. vm_compute. reflexivity. Qed.
(** Refus : nom utilisé avant d'être déclaré, sortie non affectée. *)
Example ex_mod_ref1 :
  match read_mod "module m (input wire a, output wire o); assign o = t0; wire t0 = a; endmodule" with
  | Some m => mod_eval m (fun _ => 1)
  | None => None
  end = None.
Proof. vm_compute. reflexivity. Qed.
Example ex_mod_ref2 :
  match read_mod "module m (input wire a, output wire o, output wire p); assign o = a; endmodule" with
  | Some m => mod_eval m (fun _ => 1)
  | None => None
  end = None.
Proof. vm_compute. reflexivity. Qed.
