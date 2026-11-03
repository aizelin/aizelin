(** T3, fidélité de [mkTop.v] au processeur de [p4mm] (docs/t3-fidelite-cadrage.md), étape 1 :
    évaluation symbolique d'une règle de Kami et impression en SystemVerilog.

    Une règle de Kami est une [Action Void] (PHOAS, [forall ty, ActionT ty Void]).  On l'instancie avec
    [ty k := Expr vty (SyntaxKind k)], où [vty k := string] nomme des variables libres : les registres lus
    (« r_<nom> », valeur d'avant la règle, comme dans la sémantique de Kami) et les réponses des méthodes
    appelées.  L'évaluation donne, pour la règle, une garde (conjonction des [Assert_] sous leur condition de
    chemin), une liste d'écritures conditionnelles et une liste d'appels conditionnels.  Les deux branches d'un
    [IfElse] sont évaluées sous leur condition et la valeur rendue est un [ITE].

    Étape 1 : aucune preuve ; l'étape 3 prouvera que l'évaluation concrète de ces termes donne ce que
    [SemAction] permet.  Codage des valeurs en bits (celui de [bsc] pour les types que l'imprimeur de Kami
    écrit) : structure, premier champ dans les bits de poids fort ; vecteur et tableau, élément [i] aux bits
    [w*i +: w]. *)

From Coq Require Import String List ZArith Arith.
Require Import Kami.Lib.Word Kami.Syntax Kami.Lib.Struct Kami.Lib.ilist.
Import ListNotations.
Local Open Scope string_scope.

(** Termes symboliques : une copie des expressions de Kami limitée aux types syntaxiques, dont les variables
    sont des noms.  Réutiliser [Expr] lui-même comme type des variables ([ty k := Expr vty k]) est refusé par
    les univers de Kami ([Expr] doit vivre au-dessus de son paramètre). *)
Inductive SExp : Kind -> Type :=
| SVar k : string -> SExp k
| SConst k : ConstT k -> SExp k
| SUniBool : UniBoolOp -> SExp Bool -> SExp Bool
| SBinBool : BinBoolOp -> SExp Bool -> SExp Bool -> SExp Bool
| SUniBit n1 n2 : UniBitOp n1 n2 -> SExp (Bit n1) -> SExp (Bit n2)
| SBinBit n1 n2 n3 : BinBitOp n1 n2 n3 -> SExp (Bit n1) -> SExp (Bit n2) -> SExp (Bit n3)
| SBinBitBool n1 n2 : BinBitBoolOp n1 n2 -> SExp (Bit n1) -> SExp (Bit n2) -> SExp Bool
| SITE k : SExp Bool -> SExp k -> SExp k -> SExp k
| SEq k : SExp k -> SExp k -> SExp Bool
| SReadIndex i k : SExp (Bit i) -> SExp (Vector k i) -> SExp k
| SReadField n (ls: Vector.t (Attribute Kind) n) (i: Fin.t n) : SExp (Struct ls) -> SExp (FieldKind ls i)
| SBuildVector n k : Vec (SExp n) k -> SExp (Vector n k)
| SBuildStruct n (attrs: Vector.t (Attribute Kind) n) : ilist (fun a => SExp (attrType a)) attrs -> SExp (Struct attrs)
| SUpdateVector i k : SExp (Vector k i) -> SExp (Bit i) -> SExp k -> SExp (Vector k i)
| SReadArrayIndex i k sz : SExp (Bit i) -> SExp (Array k (S sz)) -> SExp k
| SBuildArray n k : Vector.t (SExp n) k -> SExp (Array n k)
| SUpdateArray k sz i : SExp (Array k (S sz)) -> SExp (Bit i) -> SExp k -> SExp (Array k (S sz)).

Arguments SConst {k} _.
Arguments SUniBit {n1 n2} _ _.
Arguments SBinBit {n1 n2 n3} _ _ _.
Arguments SBinBitBool {n1 n2} _ _ _.
Arguments SITE {k} _ _ _.
Arguments SEq {k} _ _.
Arguments SReadIndex {i k} _ _.
Arguments SReadField {n ls} i _.
Arguments SBuildVector {n k} _.
Arguments SBuildStruct {n attrs} _.
Arguments SUpdateVector {i k} _ _ _.
Arguments SReadArrayIndex {i k sz} _ _.
Arguments SBuildArray {n k} _.
Arguments SUpdateArray {k sz i} _ _ _.

Definition SE (k: Kind) : Type := SExp k.

(** Image d'une expression de Kami dont les variables sont des termes : un terme pour un type syntaxique ; pour
    un type natif, la valeur elle-même (une [Var] : les seuls registres natifs du processeur sont les
    [readVal.*] des mémoires programme, de type [option (SExp (Bit 32))], et ne sont écrits que par des [Var]). *)
Definition JT (fk: FullKind) : Type := match fk with SyntaxKind k => SExp k | @NativeKind T _ => T end.

Fixpoint joinE {fk} (e: Expr SE fk) {struct e} : JT fk :=
  match e in Expr _ fk return JT fk with
  | @Var _ k x =>
    match k return fullType SE k -> JT k with
    | SyntaxKind k' => fun x => x
    | NativeKind c => fun x => x
    end x
  | @Const _ k c => SConst c
  | @UniBool _ o a => SUniBool o (joinE a)
  | @BinBool _ o a b => SBinBool o (joinE a) (joinE b)
  | @UniBit _ _ _ o a => SUniBit o (joinE a)
  | @BinBit _ _ _ _ o a b => SBinBit o (joinE a) (joinE b)
  | @BinBitBool _ _ _ o a b => SBinBitBool o (joinE a) (joinE b)
  | @ITE _ fk0 c a b =>
    match fk0 return Expr SE fk0 -> Expr SE fk0 -> JT fk0 with
    | SyntaxKind k => fun a b => SITE (joinE c) (joinE a) (joinE b)
    | NativeKind _ => fun a _ => joinE a
    end a b
  | @Eq _ _ a b => SEq (joinE a) (joinE b)
  | @ReadIndex _ _ _ i v => SReadIndex (joinE i) (joinE v)
  | @ReadField _ _ _ i s => SReadField i (joinE s)
  | @BuildVector _ n k v =>
    SBuildVector ((fix jv m (v: Vec (Expr SE (SyntaxKind n)) m) : Vec (SExp n) m :=
                     match v with
                     | Vec0 a => Vec0 (joinE a)
                     | VecNext v1 v2 => VecNext (jv _ v1) (jv _ v2)
                     end) k v)
  | @BuildStruct _ n attrs il =>
    SBuildStruct ((fix ji m (ats: Vector.t (Attribute Kind) m)
                       (il: ilist (fun a => Expr SE (SyntaxKind (attrType a))) ats)
                   : ilist (fun a => SExp (attrType a)) ats :=
                     match il in ilist _ ats return ilist (fun a => SExp (attrType a)) ats with
                     | @inil _ _ => inil _
                     | @icons _ _ a _ _ x il' => icons a (joinE x) (ji _ _ il')
                     end) n attrs il)
  | @UpdateVector _ _ _ v i x => SUpdateVector (joinE v) (joinE i) (joinE x)
  | @ReadArrayIndex _ _ _ _ i v => SReadArrayIndex (joinE i) (joinE v)
  | @BuildArray _ n k v =>
    SBuildArray ((fix ja m (v: Vector.t (Expr SE (SyntaxKind n)) m) : Vector.t (SExp n) m :=
                    match v with
                    | Vector.nil _ => Vector.nil _
                    | Vector.cons _ a _ v' => Vector.cons _ (joinE a) _ (ja _ v')
                    end) k v)
  | @UpdateArray _ _ _ _ v i x => SUpdateArray (joinE v) (joinE i) (joinE x)
  end.

(** * Évaluation symbolique d'une action *)

Definition BExp := SExp Bool.
Definition eTrue : BExp := SConst (ConstBool true).
Definition eAnd (a b: BExp) : BExp := SBinBool AndB a b.
Definition eOr (a b: BExp) : BExp := SBinBool OrB a b.
Definition eNot (a: BExp) : BExp := SUniBool NegB a.

Record Eff := mkEff {
  e_guard : BExp;                                              (* conjonction des [Assert_] *)
  e_writes : list (BExp * string * { k : Kind & SE k });       (* condition, registre, valeur *)
  e_calls : list (BExp * string * SignatureT * nat * { k : Kind & SE k });  (* condition, méthode, signature, numéro, argument *)
  e_fail : list string;                                         (* constructions non prises en charge *)
  e_nwrites : list (BExp * string * bool * SExp (Bit 32))       (* écritures d'un registre natif [option (Bit 32)] :
                                                                   condition, registre, [Some] ou [None], valeur *)
}.

Definition eff0 : Eff := mkEff eTrue nil nil nil nil.

Definition addFail (eff: Eff) (s: string) : Eff :=
  mkEff (e_guard eff) (e_writes eff) (e_calls eff) (e_fail eff ++ [s]) (e_nwrites eff).

(** Registres natifs [readVal.*] des mémoires programme (PrimBram.v) : [option (Bit 32)], initialement [None].
    Le type natif est opaque pour l'évaluateur ; trois accès sont fournis à l'extraction OCaml
    (fid_native.ml, [Obj.magic] sur [option]) : fabriquer [Some p], dire si une valeur est un [Some], en lire la
    charge.  Ils ne sont appelés que pour un registre natif. *)
Parameter natSome : forall t : Type, t -> SExp (Bit 32) -> t.   (* valeur par défaut, charge *)
Parameter natIsSome : forall t : Type, t -> bool.
Parameter natPayload : forall t : Type, t -> SExp (Bit 32) -> SExp (Bit 32).

Fixpoint nat_str (fuel n: nat) : string :=
  match fuel with
  | O => "0"
  | S f => let d := Nat.modulo n 10 in
           let c := String (Ascii.ascii_of_nat (48 + d)) EmptyString in
           if Nat.ltb n 10 then c else nat_str f (Nat.div n 10) ++ c
  end.
Definition nstr (n: nat) : string := nat_str 20 n.

(** [symA a pc cnt eff] : évalue [a] sous la condition de chemin [pc] ; [cnt] numérote les appels et lectures
    non déterministes.  Rend la valeur de retour, le compteur et les effets accumulés. *)
Fixpoint symA {lret} (a: ActionT SE lret) (pc: BExp) (cnt: nat) (eff: Eff) {struct a}
  : SE lret * nat * Eff :=
  match a with
  | @MCall _ _ meth s marg cont =>
    let v : SE (ret s) := SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth) in
    let eff' := mkEff (e_guard eff) (e_writes eff)
                      (e_calls eff ++ [(pc, meth, s, cnt, existT _ (Syntax.arg s) (joinE marg))]) (e_fail eff)
                      (e_nwrites eff) in
    symA (cont v) pc (S cnt) eff'
  | @Let_ _ _ fk e cont =>
    match fk return Expr SE fk -> (fullType SE fk -> ActionT SE lret) -> SE lret * nat * Eff with
    | SyntaxKind k => fun e cont => symA (cont (joinE e)) pc cnt eff
    | NativeKind c => fun e cont => symA (cont (joinE e)) pc cnt eff
    end e cont
  | @ReadNondet _ _ fk cont =>
    match fk return (fullType SE fk -> ActionT SE lret) -> SE lret * nat * Eff with
    | SyntaxKind k => fun cont => symA (cont (SVar k ("nd" ++ nstr cnt))) pc (S cnt) eff
    | NativeKind c => fun cont => symA (cont c) pc cnt (addFail eff "ReadNondet natif")
    end cont
  | @ReadReg _ _ r fk cont =>
    match fk return (fullType SE fk -> ActionT SE lret) -> SE lret * nat * Eff with
    | SyntaxKind k => fun cont => symA (cont (SVar k ("r_" ++ r))) pc cnt eff
    | @NativeKind T c => fun cont =>
        (* registre natif [option (Bit 32)] : deux évaluations de la suite, [Some] (charge [rvd_<r>]) sous la
           variable de validité [rvv_<r>], et la valeur initiale [c] ([None]) sous sa négation *)
        let v : BExp := SVar Bool ("rvv_" ++ r) in
        let '(r1, cnt1, eff1) := symA (cont (natSome T c (SVar (Bit 32) ("rvd_" ++ r)))) (eAnd pc v) cnt eff in
        let '(r0, cnt2, eff2) := symA (cont c) (eAnd pc (eNot v)) cnt1 eff1 in
        (SITE v r1 r0, cnt2, eff2)
    end cont
  | @WriteReg _ _ r fk e cont =>
    match fk return Expr SE fk -> SE lret * nat * Eff with
    | SyntaxKind k => fun e =>
        symA cont pc cnt (mkEff (e_guard eff) (e_writes eff ++ [(pc, r, existT _ k (joinE e))]) (e_calls eff)
                                (e_fail eff) (e_nwrites eff))
    | @NativeKind T c => fun e =>
        let x := joinE e in
        symA cont pc cnt (mkEff (e_guard eff) (e_writes eff) (e_calls eff) (e_fail eff)
                                (e_nwrites eff ++ [(pc, r, natIsSome T x, natPayload T x (SConst (ConstBit (natToWord 32 0))))]))
    end e
  | @IfElse _ _ c k ta fa cont =>
    let c' := joinE c in
    let '(rt, cnt1, eff1) := symA ta (eAnd pc c') cnt eff in
    let '(rf, cnt2, eff2) := symA fa (eAnd pc (eNot c')) cnt1 eff1 in
    symA (cont (SITE c' rt rf)) pc cnt2 eff2
  | @Assert_ _ _ e cont =>
    symA cont pc cnt (mkEff (eAnd (e_guard eff) (eOr (eNot pc) (joinE e))) (e_writes eff) (e_calls eff) (e_fail eff)
                            (e_nwrites eff))
  | @Displ _ _ _ cont => symA cont pc cnt eff
  | @Return _ _ e => (joinE e, cnt, eff)
  end.

Definition symRule (r: Attribute (Action Void)) : Eff :=
  let '(_, _, eff) := symA (attrType r SE) eTrue 0 eff0 in eff.

(** * Impression en SystemVerilog *)

Fixpoint kw (k: Kind) : nat :=
  match k with
  | Bool => 1
  | Bit n => n
  | Vector k' n => Nat.pow 2 n * kw k'
  | @Struct n ls => (fix sw m (v: Vector.t (Attribute Kind) m) : nat :=
                      match v with
                      | Vector.nil _ => 0
                      | Vector.cons _ a _ v' => kw (attrType a) + sw _ v'
                      end) n ls
  | Array k' n => n * kw k'
  end.

Fixpoint fields_w {m} (v: Vector.t (Attribute Kind) m) : nat :=
  match v with
  | Vector.nil _ => 0
  | Vector.cons _ a _ v' => kw (attrType a) + fields_w v'
  end.

(** Décalage (bit de poids faible) du champ [i] : somme des largeurs des champs qui le suivent. *)
Fixpoint field_off {m} (v: Vector.t (Attribute Kind) m) : Fin.t m -> nat :=
  match v in Vector.t _ m return Fin.t m -> nat with
  | Vector.nil _ => fun i => Fin.case0 _ i
  | Vector.cons _ a _ v' => fun i =>
      match i in Fin.t (S m') return (Fin.t m' -> nat) -> nat with
      | Fin.F1 => fun _ => fields_w v'
      | Fin.FS i' => fun f => f i'
      end (field_off v')
  end.

Definition z_hex_digit (d: Z) : string :=
  String (Ascii.ascii_of_nat (if Z.ltb d 10 then 48 + Z.to_nat d else 87 + Z.to_nat d)) EmptyString.
Fixpoint z_hex (fuel: nat) (z: Z) : string :=
  match fuel with
  | O => ""
  | S f => if Z.ltb z 16 then z_hex_digit z else z_hex f (Z.div z 16) ++ z_hex_digit (Z.modulo z 16)
  end.
Definition lit (w: nat) (z: Z) : string := if Nat.eqb w 0 then "" else nstr w ++ "'h" ++ z_hex 40 z.

(** Éléments d'un [Vec] dans l'ordre des indices (bit de poids faible de l'indice : moitié choisie). *)
Fixpoint interleave {A} (l1 l2: list A) : list A :=
  match l1, l2 with
  | x :: r1, y :: r2 => x :: y :: interleave r1 r2
  | _, _ => l1 ++ l2
  end.
Fixpoint vec_elems {A n} (v: Vec A n) : list A :=
  match v with
  | Vec0 a => [a]
  | VecNext v1 v2 => interleave (vec_elems v1) (vec_elems v2)
  end.

Definition concat_rev (l: list string) : string :=
  "{" ++ String.concat ", " (filter (fun x => negb (String.eqb x "")) (rev l)) ++ "}".

Fixpoint pconst {k} (c: ConstT k) : string :=
  match c with
  | ConstBool b => if b then "1'b1" else "1'b0"
  | @ConstBit n w => lit n (Z.of_N (wordToN w))
  | @ConstVector k' n v => concat_rev ((fix pv m (v: Vec (ConstT k') m) : list string := match v with | Vec0 c => [pconst c] | VecNext v1 v2 => interleave (pv _ v1) (pv _ v2) end) n v)
  | @ConstStruct n ls il =>
    "{" ++ String.concat ", " (filter (fun x => negb (String.eqb x "")) 
           ((fix pi m (ats: Vector.t (Attribute Kind) m) (il: ilist (fun a => ConstT (attrType a)) ats) : list string :=
               match il with
               | @inil _ _ => nil
               | @icons _ _ _ _ _ x il' => pconst x :: pi _ _ il'
               end) n ls il)) ++ "}"
  | @ConstArray k' n v => concat_rev ((fix pa m (v: Vector.t (ConstT k') m) : list string := match v with | Vector.nil _ => nil | Vector.cons _ c _ v' => pconst c :: pa _ v' end) n v)
  end.
