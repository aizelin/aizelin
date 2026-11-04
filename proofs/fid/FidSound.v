(** T3, étape 3 (docs/t3-fidelite-cadrage.md §5.6) : conformité de l'évaluateur symbolique [FidSym.symA] à
    [SemAction] de Kami, voie (a) : une relation logique entre les deux instanciations d'une règle PHOAS
    ([ty := SExp] et [ty := type]), au lieu d'un axiome de paramétricité.

    Ce fichier : première brique, les expressions.  [den rho] interprète un terme symbolique (les variables
    [SVar k x] valent [rho k x]) ; [ER rho] relie une expression de Kami à [SE] et la même à [type] ; le
    théorème [joinE_sound] dit que si deux expressions sont reliées, la valeur du plongement [joinE] de la première
    est l'évaluation [evalExpr] de la seconde. *)

From Coq Require Import String List ZArith Arith.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics Kami.Lib.Struct Kami.Lib.ilist Kami.Lib.VectorFacts.
Require Import fid.FidSym.
Import ListNotations.
Local Open Scope string_scope.

Section Den.
  Variable rho : forall k, string -> type k.

  (** Valeur d'un terme symbolique : le miroir de [evalExpr] sur [SExp]. *)
  Fixpoint den {k} (e: SExp k) {struct e} : type k :=
    match e in SExp k return type k with
    | SVar k x => rho k x
    | SConst c => evalConstT c
    | SUniBool o a => evalUniBool o (den a)
    | SBinBool o a b => evalBinBool o (den a) (den b)
    | SUniBit o a => evalUniBit o (den a)
    | SBinBit o a b => evalBinBit o (den a) (den b)
    | SBinBitBool o a b => evalBinBitBool o (den a) (den b)
    | SITE c a b => if den c then den a else den b
    | SEq a b => if isEq _ (den a) (den b) then true else false
    | SReadIndex i v => (den v) (den i)
    | SReadField i s => Vector_nth_map (@attrType _) type _ (den s) i
    | SBuildVector v =>
      evalVec ((fix mv m (v: Vec (SExp _) m) : Vec _ m :=
                  match v in Vec _ m return Vec _ m with
                  | Vec0 a => Vec0 (den a)
                  | VecNext v1 v2 => VecNext (mv _ v1) (mv _ v2)
                  end) _ v)
    | SBuildStruct il =>
      (fix ds m (ats: Vector.t (Attribute Kind) m) (il: ilist (fun a => SExp (attrType a)) ats)
         : forall i : Fin.t m, Vector.nth (Vector.map (fun p => type (attrType p)) ats) i :=
         match il in ilist _ ats return forall i : Fin.t _, Vector.nth (Vector.map (fun p => type (attrType p)) ats) i with
         | @inil _ _ => fun i => Fin.case0 _ i
         | @icons _ _ a _ _ x il' =>
           fun i => match i in Fin.t (S m') return
                          forall (vs: Vector.t (Attribute Kind) m'),
                            (forall j : Fin.t m', Vector.nth (Vector.map (fun p => type (attrType p)) vs) j) ->
                            Vector.nth (Vector.map (fun p => type (attrType p)) (Vector.cons _ a _ vs)) i with
                    | Fin.F1 => fun _ _ => den x
                    | Fin.FS j => fun _ f => f j
                    end _ (ds _ _ il')
         end) _ _ il
    | SUpdateVector fn i v => fun w => if weq w (den i) then den v else den fn w
    | SReadArrayIndex idx vec => (den vec) (natToFin _ (wordToNat (den idx)))
    | SBuildArray v => evalArray (Vector.map den v)
    | SUpdateArray arr idx v =>
      fun fini => if Fin.eq_dec fini (natToFin _ (wordToNat (den idx))) then den v else den arr fini
    end.
End Den.

Section Rel.
  Variable rho : forall k, string -> type k.
  Variable Rn : forall T : Type, T -> T -> Prop.

  (** Deux expressions de Kami, l'une à [ty := SE], l'autre à [ty := type], de même forme, dont les variables sont
      reliées par [den rho] (type syntaxique) ou par [Rn] (type natif). *)
  Inductive ER : forall fk, Expr SE fk -> Expr type fk -> Prop :=
  | ERVar k (s: SExp k) (v: type k) : den rho s = v ->
      ER (SyntaxKind k) (@Var SE (SyntaxKind k) s) (@Var type (SyntaxKind k) v)
  | ERVarN T (c: T) (a b: T) : Rn T a b ->
      ER (@NativeKind T c) (@Var SE (@NativeKind T c) a) (@Var type (@NativeKind T c) b)
  | ERConst k (c: ConstT k) : ER (SyntaxKind k) (Const SE c) (Const type c)
  | ERUniBool o a a' : ER _ a a' -> ER _ (UniBool o a) (UniBool o a')
  | ERBinBool o a a' b b' : ER _ a a' -> ER _ b b' -> ER _ (BinBool o a b) (BinBool o a' b')
  | ERUniBit n1 n2 o a a' : ER _ a a' -> ER _ (@UniBit SE n1 n2 o a) (@UniBit type n1 n2 o a')
  | ERBinBit n1 n2 n3 o a a' b b' : ER _ a a' -> ER _ b b' -> ER _ (@BinBit SE n1 n2 n3 o a b) (@BinBit type n1 n2 n3 o a' b')
  | ERBinBitBool n1 n2 o a a' b b' : ER _ a a' -> ER _ b b' -> ER _ (@BinBitBool SE n1 n2 o a b) (@BinBitBool type n1 n2 o a' b')
  | ERITE k c c' a a' b b' : ER _ c c' -> ER (SyntaxKind k) a a' -> ER (SyntaxKind k) b b' ->
      ER (SyntaxKind k) (@ITE SE (SyntaxKind k) c a b) (@ITE type (SyntaxKind k) c' a' b')
  | EREq k a a' b b' : ER (SyntaxKind k) a a' -> ER (SyntaxKind k) b b' -> ER _ (Eq a b) (Eq a' b')
  | ERReadIndex i k a a' b b' : ER _ a a' -> ER _ b b' -> ER _ (@ReadIndex SE i k a b) (@ReadIndex type i k a' b')
  | ERReadField n ls (i: Fin.t n) a a' : ER _ a a' -> ER _ (@ReadField SE n ls i a) (@ReadField type n ls i a')
  | ERUpdateVector i k a a' b b' c c' : ER _ a a' -> ER _ b b' -> ER _ c c' ->
      ER _ (@UpdateVector SE i k a b c) (@UpdateVector type i k a' b' c')
  | ERReadArrayIndex i k sz a a' b b' : ER _ a a' -> ER _ b b' ->
      ER _ (@ReadArrayIndex SE i k sz a b) (@ReadArrayIndex type i k sz a' b')
  | ERUpdateArray k sz i a a' b b' c c' : ER _ a a' -> ER _ b b' -> ER _ c c' ->
      ER _ (@UpdateArray SE k sz i a b c) (@UpdateArray type k sz i a' b' c').

  Definition denJ {fk} : JT fk -> fullType type fk :=
    match fk return JT fk -> fullType type fk with
    | SyntaxKind k => fun s => den rho s
    | NativeKind c => fun x => x
    end.

  (** Conclusion de [joinE_sound] : valeur égale pour un type syntaxique, relation [Rn] pour un type natif. *)
  Definition OkJ {fk} : JT fk -> fullType type fk -> Prop :=
    match fk return JT fk -> fullType type fk -> Prop with
    | SyntaxKind k => fun s v => den rho s = v
    | @NativeKind T c => fun a b => Rn T a b
    end.

  Theorem joinE_sound fk (e1: Expr SE fk) (e2: Expr type fk) (H: ER fk e1 e2) : OkJ (joinE e1) (evalExpr e2).
  Proof.
    induction H.
    all: try timeout 20 (cbn [joinE evalExpr OkJ den] in *;
           repeat match goal with Hx: den _ (joinE _) = _ |- _ => rewrite Hx end; reflexivity).
    all: try exact H.
  Qed.
End Rel.
