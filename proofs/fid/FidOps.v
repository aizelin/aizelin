(** T3, fidélité : contrôle de l'impression ([FidPrint.pw]) contre la sémantique de Kami.

    Le miter compare la référence à [mkTop.v] ; une erreur d'impression commune à l'imprimeur Bluespec de Kami
    (PP.ml) et à [pw] passerait inaperçue.  Ce fichier la couvre : pour chaque opérateur de Kami, des termes
    symboliques à feuilles constantes sont (1) évalués par [evalExpr] de Kami, après plongement [toE] dans
    [Expr type] ; (2) imprimés par [pw] ; le module SystemVerilog produit affirme que l'expression imprimée égale
    le littéral de la valeur de Kami.  Yosys les décide par calcul de constantes.  Le plongement [toE] est le
    sens inverse de [joinE] sur les termes sans variable : [evalExpr (toE s)] est la valeur du terme [s]. *)

From Coq Require Import String List ZArith Arith.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics Kami.Lib.Struct Kami.Lib.ilist.
Require Import fid.FidSym fid.FidPrint.
Import ListNotations.
Local Open Scope string_scope.

(** Plongement d'un terme sans variable dans les expressions de Kami (les variables deviennent la valeur
    par défaut : les tests n'en ont pas). *)
Fixpoint toE {k} (s: SExp k) {struct s} : Expr type (SyntaxKind k) :=
  match s in SExp k return Expr type (SyntaxKind k) with
  | SVar k _ => Const type (getDefaultConst k)
  | SConst c => Const type c
  | SUniBool o a => UniBool o (toE a)
  | SBinBool o a b => BinBool o (toE a) (toE b)
  | SUniBit o a => UniBit o (toE a)
  | SBinBit o a b => BinBit o (toE a) (toE b)
  | SBinBitBool o a b => BinBitBool o (toE a) (toE b)
  | SITE c a b => ITE (toE c) (toE a) (toE b)
  | SEq a b => Eq (toE a) (toE b)
  | SReadIndex i v => ReadIndex (toE i) (toE v)
  | SReadField i s0 => ReadField i (toE s0)
  | @SBuildVector n k v =>
    BuildVector ((fix tv m (v: Vec (SExp n) m) : Vec (Expr type (SyntaxKind n)) m :=
                    match v with
                    | Vec0 a => Vec0 (toE a)
                    | VecNext v1 v2 => VecNext (tv _ v1) (tv _ v2)
                    end) k v)
  | @SBuildStruct n attrs il =>
    BuildStruct ((fix ti m (ats: Vector.t (Attribute Kind) m)
                      (il: ilist (fun a => SExp (attrType a)) ats)
                  : ilist (fun a => Expr type (SyntaxKind (attrType a))) ats :=
                    match il in ilist _ ats return ilist (fun a => Expr type (SyntaxKind (attrType a))) ats with
                    | @inil _ _ => inil _
                    | @icons _ _ a _ _ x il' => icons a (toE x) (ti _ _ il')
                    end) n attrs il)
  | SUpdateVector v i x => UpdateVector (toE v) (toE i) (toE x)
  | SReadArrayIndex i v => ReadArrayIndex (toE i) (toE v)
  | @SBuildArray n k v =>
    BuildArray ((fix ta m (v: Vector.t (SExp n) m) : Vector.t (Expr type (SyntaxKind n)) m :=
                   match v with
                   | Vector.nil _ => Vector.nil _
                   | Vector.cons _ a _ v' => Vector.cons _ (toE a) _ (ta _ v')
                   end) k v)
  | SUpdateArray v i x => UpdateArray (toE v) (toE i) (toE x)
  end.

Fixpoint all_fin (n: nat) : list (Fin.t n) :=
  match n return list (Fin.t n) with
  | O => nil
  | S m => Fin.F1 :: map (@Fin.FS m) (all_fin m)
  end.

(** Littéral SystemVerilog d'une valeur de Kami, même codage que [pw]/[pconst] (structure : premier champ en
    poids fort ; vecteur et tableau : élément [i] aux bits [w*i +: w]). *)
Fixpoint pval (k: Kind) : type k -> string :=
  match k return type k -> string with
  | Bool => fun b => if b then "1'b1" else "1'b0"
  | Bit n => fun w => lit n (Z.of_N (wordToN w))
  | Vector k' n => fun f => concat_rev (map (fun i => pval k' (f (natToWord n i))) (seq 0 (Nat.pow 2 n)))
  | @Struct n ks => fun f =>
      "{" ++ String.concat ", "
               (nonempty ((fix ps m (ats: Vector.t (Attribute Kind) m) : type (@Struct m ats) -> list string :=
                             match ats in Vector.t _ m return type (@Struct m ats) -> list string with
                             | Vector.nil _ => fun _ => nil
                             | Vector.cons _ a m' ats' =>
                               fun g => pval (attrType a) (g Fin.F1) :: ps m' ats' (fun i => g (Fin.FS i))
                             end) n ks f)) ++ "}"
  | Array k' n => fun f => concat_rev (map (fun i => pval k' (f i)) (all_fin n))
  end.

Definition val {k} (s: SExp k) : type k := evalExpr (toE s).

(** Un test : le terme imprimé égale la valeur de Kami. *)
Definition test {k} (name: string) (s: SExp k) (st: PS) : string * PS :=
  let '(x, st) := pw s st in
  (("  // " ++ name ++ nl ++ "  assert (" ++ x ++ " == " ++ pval k (val s) ++ ");"), st).

(** Test à valeur attendue écrite à la main : [evalZeroExtendTrunc] et [evalSignExtendTrunc] de Kami sont définies
    par [replace ... by abstract lia] (preuves opaques) et ne se calculent pas par [vm_compute] ; leur valeur est lue
    dans leur définition : extension par des zéros ou du bit de signe, ou ''split1'' (bits de poids faible) à la troncature. *)
Definition testc {k} (name: string) (s: SExp k) (expected: string) (st: PS) : string * PS :=
  let '(x, st) := pw s st in
  (("  // " ++ name ++ nl ++ "  assert (" ++ x ++ " == " ++ expected ++ ");"), st).

(** Constantes *)
Definition cB (b: bool) : SExp Bool := SConst (ConstBool b).
Definition cW (n: nat) (v: nat) : SExp (Bit n) := SConst (ConstBit (natToWord n v)).
Definition cV2 {k} (a b c d: ConstT k) : ConstT (Vector k 2) :=
  ConstVector (VecNext (VecNext (Vec0 a) (Vec0 b)) (VecNext (Vec0 c) (Vec0 d))).
Definition w4 (v: nat) : ConstT (Bit 4) := ConstBit (natToWord 4 v).
Definition vec4 : SExp (Vector (Bit 4) 2) := SConst (cV2 (w4 3) (w4 12) (w4 9) (w4 6)).
Definition SKind : Kind :=
  Struct (Vector.cons _ (Build_Attribute "a" (Bit 4)) _ (Vector.cons _ (Build_Attribute "b" Bool) _
         (Vector.cons _ (Build_Attribute "c" (Bit 8)) _ (Vector.nil _)))).
Definition sval : SExp SKind :=
  SBuildStruct (icons (Build_Attribute "a" (Bit 4)) (cW 4 11)
               (icons (Build_Attribute "b" Bool) (cB true)
               (icons (Build_Attribute "c" (Bit 8)) (cW 8 201) (inil _)))).
Definition arr3 : SExp (Array (Bit 4) 3) :=
  SBuildArray (Vector.cons _ (cW 4 5) _ (Vector.cons _ (cW 4 10) _ (Vector.cons _ (cW 4 15) _ (Vector.nil _)))).

Definition ex_ops : list (PS -> string * PS) := [
    test "NegB" (SUniBool NegB (cB true));
    test "AndB" (SBinBool AndB (cB true) (cB false));
    test "OrB" (SBinBool OrB (cB false) (cB true));
    test "Inv" (SUniBit (Inv 8) (cW 8 53));
    test "Neg" (SUniBit (Neg 8) (cW 8 53));
    test "ConstExtract" (SUniBit (ConstExtract 3 4 1) (cW 8 182));
    test "Trunc" (SUniBit (Trunc 5 3) (cW 8 182));
    test "TruncLsb" (SUniBit (TruncLsb 5 3) (cW 8 182));
    testc "ZeroExtend" (SUniBit (ZeroExtendTrunc 4 9) (cW 4 13)) "9'hd";
    testc "ZeroTrunc" (SUniBit (ZeroExtendTrunc 8 3) (cW 8 182)) "3'h6";
    testc "SignExtend neg" (SUniBit (SignExtendTrunc 4 9) (cW 4 13)) "9'h1fd";
    testc "SignExtend pos" (SUniBit (SignExtendTrunc 4 9) (cW 4 5)) "9'h5";
    testc "SignTrunc" (SUniBit (SignExtendTrunc 8 3) (cW 8 182)) "3'h6";
    test "Add wrap" (SBinBit (Add 8) (cW 8 200) (cW 8 100));
    test "Sub wrap" (SBinBit (Sub 8) (cW 8 10) (cW 8 100));
    test "Band" (SBinBit (Band 8) (cW 8 202) (cW 8 108));
    test "Bor" (SBinBit (Bor 8) (cW 8 202) (cW 8 108));
    test "Bxor" (SBinBit (Bxor 8) (cW 8 202) (cW 8 108));
    test "Sll 3" (SBinBit (Sll 8 4) (cW 8 181) (cW 4 3));
    test "Sll 8" (SBinBit (Sll 8 4) (cW 8 181) (cW 4 8));
    test "Sll 15" (SBinBit (Sll 8 4) (cW 8 181) (cW 4 15));
    test "Srl 3" (SBinBit (Srl 8 4) (cW 8 181) (cW 4 3));
    test "Srl 9" (SBinBit (Srl 8 4) (cW 8 181) (cW 4 9));
    test "Sra neg 3" (SBinBit (Sra 8 4) (cW 8 181) (cW 4 3));
    test "Sra neg 9" (SBinBit (Sra 8 4) (cW 8 181) (cW 4 9));
    test "Sra pos 2" (SBinBit (Sra 8 4) (cW 8 69) (cW 4 2));
    test "Concat" (SBinBit (Concat 4 3) (cW 4 11) (cW 3 5));
    test "Lt" (SBinBitBool (Lt 8) (cW 8 5) (cW 8 200));
    test "Lt 2" (SBinBitBool (Lt 8) (cW 8 200) (cW 8 5));
    test "Slt" (SBinBitBool (Slt 8) (cW 8 5) (cW 8 200));
    test "Slt 2" (SBinBitBool (Slt 8) (cW 8 200) (cW 8 5));
    test "Slt eq" (SBinBitBool (Slt 8) (cW 8 200) (cW 8 200));
    test "ITE t" (SITE (cB true) (cW 8 7) (cW 8 9));
    test "ITE f" (SITE (cB false) (cW 8 7) (cW 8 9));
    test "Eq bit" (SEq (cW 8 7) (cW 8 7));
    test "Eq bit 2" (SEq (cW 8 7) (cW 8 9));
    test "Eq bool" (SEq (cB true) (cB false))
  ].

Definition ex_agg : list (PS -> string * PS) := [
    test "Eq struct" (SEq sval sval);
    testc "Eq vector" (SEq vec4 vec4) "1'b1";
    testc "Eq vector diff" (SEq vec4 (SUpdateVector vec4 (cW 2 2) (cW 4 1))) "1'b0";
    test "ReadIndex 0" (SReadIndex (cW 2 0) vec4);
    test "ReadIndex 1" (SReadIndex (cW 2 1) vec4);
    test "ReadIndex 2" (SReadIndex (cW 2 2) vec4);
    test "ReadIndex 3" (SReadIndex (cW 2 3) vec4);
    test "ReadField a" (SReadField Fin.F1 sval);
    test "ReadField b" (SReadField (Fin.FS Fin.F1) sval);
    test "ReadField c" (SReadField (Fin.FS (Fin.FS Fin.F1)) sval);
    test "BuildVector" (SBuildVector (VecNext (VecNext (Vec0 (cW 4 1)) (Vec0 (cW 4 2))) (VecNext (Vec0 (cW 4 3)) (Vec0 (cW 4 4)))));
    test "BuildStruct" sval;
    test "UpdateVector" (SUpdateVector vec4 (cW 2 2) (cW 4 1));
    test "ReadArray 0" (SReadArrayIndex (cW 3 0) arr3);
    test "ReadArray 1" (SReadArrayIndex (cW 3 1) arr3);
    test "ReadArray 2" (SReadArrayIndex (cW 3 2) arr3);
    test "BuildArray" arr3;
    test "UpdateArray" (SUpdateArray arr3 (cW 3 1) (cW 4 2))
  ].

Fixpoint run_tests (l: list (PS -> string * PS)) (st: PS) : list string * PS :=
  match l with
  | nil => (nil, st)
  | f :: l' => let '(a, st) := f st in let '(r, st) := run_tests l' st in (a :: r, st)
  end.

Definition optest_module (l: list (PS -> string * PS)) : string :=  let '(ts, st) := run_tests l (mkPS 0 nil nil) in
  "module fid_optest ();" ++ nl ++ String.concat nl (rev (ps_decl st)) ++ nl
  ++ "  always @* begin" ++ nl ++ String.concat nl ts ++ nl ++ "  end" ++ nl ++ "endmodule" ++ nl.

