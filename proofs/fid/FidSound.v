(** T3, étape 3 (docs/t3-fidelite-cadrage.md §5.6) : conformité de l'évaluateur symbolique [FidSym.symA] à
    [SemAction] de Kami, voie (a) : une relation logique entre les deux instanciations d'une règle PHOAS
    ([ty := SExp] et [ty := type]), au lieu d'un axiome de paramétricité.

    Ce fichier : première brique, les expressions.  [den rho] interprète un terme symbolique (les variables
    [SVar k x] valent [rho k x]) ; [ER rho] relie une expression de Kami à [SE] et la même à [type] ; le
    théorème [joinE_sound] dit que si deux expressions sont reliées, la valeur du plongement [joinE] de la première
    est l'évaluation [evalExpr] de la seconde. *)

From Coq Require Import String List ZArith Arith Btauto FunctionalExtensionality.
Require Import Kami.Lib.Word Kami.Lib.FMap Kami.Syntax Kami.Semantics Kami.Lib.Struct Kami.Lib.ilist Kami.Lib.VectorFacts.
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

(** Les images des constructeurs de vecteur et de tableau, écrites comme les fonctions locales de [joinE] et de [den]
    (convertibles avec elles). *)
Definition jvec n k (v: Vec (Expr SE (SyntaxKind n)) k) : Vec (SExp n) k :=
  (fix jv m (v: Vec (Expr SE (SyntaxKind n)) m) : Vec (SExp n) m :=
     match v with
     | Vec0 a => Vec0 (joinE a)
     | VecNext v1 v2 => VecNext (jv _ v1) (jv _ v2)
     end) k v.

Definition javec n k (v: Vector.t (Expr SE (SyntaxKind n)) k) : Vector.t (SExp n) k :=
  (fix ja m (v: Vector.t (Expr SE (SyntaxKind n)) m) : Vector.t (SExp n) m :=
     match v with
     | Vector.nil _ => Vector.nil _
     | Vector.cons _ a _ v' => Vector.cons _ (joinE a) _ (ja _ v')
     end) k v.

Definition denvec (rho : forall k, string -> type k) n k (v: Vec (SExp n) k) : Vec (type n) k :=
  (fix mv m (v: Vec (SExp n) m) : Vec (type n) m :=
     match v in Vec _ m return Vec (type n) m with
     | Vec0 a => Vec0 (den rho a)
     | VecNext v1 v2 => VecNext (mv _ v1) (mv _ v2)
     end) k v.

 Definition jstruct n (attrs: Vector.t (Attribute Kind) n)
  (il: ilist (fun a => Expr SE (SyntaxKind (attrType a))) attrs) : ilist (fun a => SExp (attrType a)) attrs :=
  (fix ji m (ats: Vector.t (Attribute Kind) m)
       (il: ilist (fun a => Expr SE (SyntaxKind (attrType a))) ats)
   : ilist (fun a => SExp (attrType a)) ats :=
     match il in ilist _ ats return ilist (fun a => SExp (attrType a)) ats with
     | @inil _ _ => inil _
     | @icons _ _ a _ _ x il' => icons a (joinE x) (ji _ _ il')
     end) n attrs il.

Definition denstruct (rho : forall k, string -> type k) n (attrs: Vector.t (Attribute Kind) n)
  (il: ilist (fun a => SExp (attrType a)) attrs)
  : forall i : Fin.t n, Vector.nth (Vector.map (fun p => type (attrType p)) attrs) i :=
  (fix ds m (ats: Vector.t (Attribute Kind) m) (il: ilist (fun a => SExp (attrType a)) ats)
     : forall i : Fin.t m, Vector.nth (Vector.map (fun p => type (attrType p)) ats) i :=
     match il in ilist _ ats return forall i : Fin.t _, Vector.nth (Vector.map (fun p => type (attrType p)) ats) i with
     | @inil _ _ => fun i => Fin.case0 _ i
     | @icons _ _ a _ _ x il' =>
       fun i => match i in Fin.t (S m') return
                      forall (vs: Vector.t (Attribute Kind) m'),
                        (forall j : Fin.t m', Vector.nth (Vector.map (fun p => type (attrType p)) vs) j) ->
                        Vector.nth (Vector.map (fun p => type (attrType p)) (Vector.cons _ a _ vs)) i with
                | Fin.F1 => fun _ _ => den rho x
                | Fin.FS j => fun _ f => f j
                end _ (ds _ _ il')
     end) n attrs il.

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
      ER _ (@UpdateArray SE k sz i a b c) (@UpdateArray type k sz i a' b' c')
  | ERBuildVector n k v v' : VR n k v v' -> ER (SyntaxKind (Vector n k)) (@BuildVector SE n k v) (@BuildVector type n k v')
  | ERBuildArray n k v v' : AVR n k v v' -> ER (SyntaxKind (Array n k)) (@BuildArray SE n k v) (@BuildArray type n k v')
  | ERBuildStruct n attrs il il' : SR n attrs il il' ->
      ER (SyntaxKind (Struct attrs)) (@BuildStruct SE n attrs il) (@BuildStruct type n attrs il')
  with VR : forall n k, Vec (Expr SE (SyntaxKind n)) k -> Vec (Expr type (SyntaxKind n)) k -> Prop :=
  | VR0 n a a' : ER (SyntaxKind n) a a' -> VR n 0 (Vec0 a) (Vec0 a')
  | VRN n k v1 v1' v2 v2' : VR n k v1 v1' -> VR n k v2 v2' -> VR n (S k) (VecNext v1 v2) (VecNext v1' v2')
  with SR : forall n (attrs: Vector.t (Attribute Kind) n),
      ilist (fun a => Expr SE (SyntaxKind (attrType a))) attrs -> ilist (fun a => Expr type (SyntaxKind (attrType a))) attrs -> Prop :=
  | SR0 : SR 0 (Vector.nil _) (inil _) (inil _)
  | SRC n a attrs x x' il il' : ER (SyntaxKind (attrType a)) x x' -> SR n attrs il il' ->
      SR (S n) (Vector.cons _ a _ attrs) (icons a x il) (icons a x' il')
  with AVR : forall n k, Vector.t (Expr SE (SyntaxKind n)) k -> Vector.t (Expr type (SyntaxKind n)) k -> Prop :=
  | AVR0 n : AVR n 0 (Vector.nil _) (Vector.nil _)
  | AVRS n k a a' v v' : ER (SyntaxKind n) a a' -> AVR n k v v' -> AVR n (S k) (Vector.cons _ a _ v) (Vector.cons _ a' _ v').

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

  Scheme ER_mut := Induction for ER Sort Prop
  with VR_mut := Induction for VR Sort Prop
  with AVR_mut := Induction for AVR Sort Prop
  with SR_mut := Induction for SR Sort Prop.
  Combined Scheme ER_comb from ER_mut, VR_mut, AVR_mut, SR_mut.

  Theorem joinE_sound_all :
    (forall fk (e1: Expr SE fk) (e2: Expr type fk), ER fk e1 e2 -> OkJ (joinE e1) (evalExpr e2)) /\
    (forall n k v v', VR n k v v' -> denvec rho n k (jvec n k v) = mapVec (@evalExpr _) v') /\
    (forall n k v v', AVR n k v v' -> Vector.map (@den rho n) (javec n k v) = Vector.map (@evalExpr _) v') /\
    (forall n attrs il il', SR n attrs il il' ->
       denstruct rho n attrs (jstruct n attrs il) = ilist_to_fun_m _ _ (fun sk => SyntaxKind (attrType sk)) (fun fk => @evalExpr fk) il').
  Proof.
    apply (ER_comb (fun fk e1 e2 _ => OkJ (joinE e1) (evalExpr e2))
                   (fun n k v v' _ => denvec rho n k (jvec n k v) = mapVec (@evalExpr _) v')
                   (fun n k v v' _ => Vector.map (@den rho n) (javec n k v) = Vector.map (@evalExpr _) v')
                   (fun n attrs il il' _ => denstruct rho n attrs (jstruct n attrs il) = ilist_to_fun_m _ _ (fun sk => SyntaxKind (attrType sk)) (fun fk => @evalExpr fk) il')).
    all: intros.
    all: try timeout 20 (cbn [joinE evalExpr OkJ den jvec javec denvec mapVec Vector.map] in *;
           repeat match goal with Hx: den _ (joinE _) = _ |- _ => rewrite Hx end; reflexivity).
    all: try first [assumption
               | exact (f_equal (@evalVec _ _) H)
               | exact (f_equal (@evalArray _ _) H)].
    all: try (change (VecNext (denvec rho n k (jvec n k v1)) (denvec rho n k (jvec n k v2)) = VecNext (mapVec (@evalExpr _) v1') (mapVec (@evalExpr _) v2')); rewrite H, H0; reflexivity).
    all: try (change (Vector.cons _ (den rho (joinE a)) _ (Vector.map (@den rho n) (javec n k v)) = Vector.cons _ (evalExpr a') _ (Vector.map (@evalExpr _) v')); rewrite H0; change (den rho (joinE a) = evalExpr a') in H; rewrite H; reflexivity).
    all: (apply functional_extensionality_dep; intro i; pattern i; refine (Fin.caseS' i _ _ _); [exact H | intro j; exact (equal_f_dep H0 j)]).
  Qed.

  Theorem joinE_sound fk (e1: Expr SE fk) (e2: Expr type fk) (H: ER fk e1 e2) : OkJ (joinE e1) (evalExpr e2).
  Proof. exact (proj1 joinE_sound_all fk e1 e2 H). Qed.
End Rel.

(** * Actions *)

Section ActRel.
  Variable rho : forall k, string -> type k.
  Variable oldRegs : RegsT.
  Variable decl : list (string * Kind).     (* registres déclarés (syntaxiques) et leur type *)

  (** Deux actions de Kami, à [ty := SE] et à [ty := type], de même forme ; sous un liant, la continuation est reliée
      pour tout couple de variables reliées par [den rho]. *)
  Inductive AR : forall lret, ActionT SE lret -> ActionT type lret -> Prop :=
  | ARMCall lret meth s m1 m2 c1 c2 : ER rho (fun T a b => a = b) (SyntaxKind (arg s)) m1 m2 ->
      (forall v1 v2, den rho v1 = v2 -> AR lret (c1 v1) (c2 v2)) ->
      AR lret (MCall meth s m1 c1) (MCall meth s m2 c2)
  | ARLet lret k e1 e2 c1 c2 : ER rho (fun T a b => a = b) (SyntaxKind k) e1 e2 ->
      (forall v1 v2, den rho v1 = v2 -> AR lret (c1 v1) (c2 v2)) ->
      AR lret (@Let_ SE lret (SyntaxKind k) e1 c1) (@Let_ type lret (SyntaxKind k) e2 c2)
  | ARNondet lret k c1 c2 :
      (forall v1 v2, den rho v1 = v2 -> AR lret (c1 v1) (c2 v2)) ->
      AR lret (@ReadNondet SE lret (SyntaxKind k) c1) (@ReadNondet type lret (SyntaxKind k) c2)
  | ARReadReg lret r k c1 c2 : In (r, k) decl ->
      (forall v1 v2, den rho v1 = v2 -> AR lret (c1 v1) (c2 v2)) ->
      AR lret (@ReadReg SE lret r (SyntaxKind k) c1) (@ReadReg type lret r (SyntaxKind k) c2)
  | ARWriteReg lret r k e1 e2 a1 a2 : ER rho (fun T a b => a = b) (SyntaxKind k) e1 e2 -> AR lret a1 a2 ->
      AR lret (@WriteReg SE lret r (SyntaxKind k) e1 a1) (@WriteReg type lret r (SyntaxKind k) e2 a2)
  | ARIfElse lret p1 p2 k ta1 ta2 fa1 fa2 c1 c2 : ER rho (fun T a b => a = b) (SyntaxKind Bool) p1 p2 ->
      AR k ta1 ta2 -> AR k fa1 fa2 ->
      (forall v1 v2, den rho v1 = v2 -> AR lret (c1 v1) (c2 v2)) ->
      AR lret (@IfElse SE lret p1 k ta1 fa1 c1) (@IfElse type lret p2 k ta2 fa2 c2)
  | ARAssert lret p1 p2 a1 a2 : ER rho (fun T a b => a = b) (SyntaxKind Bool) p1 p2 -> AR lret a1 a2 ->
      AR lret (Assert_ p1 a1) (Assert_ p2 a2)
  | ARDispl lret l1 l2 a1 a2 : AR lret a1 a2 -> AR lret (Displ l1 a1) (Displ l2 a2)
  | ARReturn lret e1 e2 : ER rho (fun T a b => a = b) (SyntaxKind lret) e1 e2 -> AR lret (Return e1) (Return e2).
End ActRel.

(** * L'accumulateur d'effets de [symA] se décale *)

Local Open Scope list_scope.

Definition Shift (eff d e': Eff) : Prop :=
  e_writes e' = e_writes eff ++ e_writes d /\ e_calls e' = e_calls eff ++ e_calls d /\
  e_fail e' = e_fail eff ++ e_fail d /\ e_nwrites e' = e_nwrites eff ++ e_nwrites d /\
  forall rho, den rho (e_guard e') = (den rho (e_guard eff) && den rho (e_guard d))%bool.

Lemma Shift_eff0 eff : Shift eff eff0 eff.
Proof.
  unfold Shift, eff0; cbn. repeat rewrite app_nil_r. repeat split; auto.
  intro rho; now rewrite Bool.andb_true_r.
Qed.

Lemma Shift_trans eff d1 d2 e1 e2 d12 :
  Shift eff d1 e1 -> Shift e1 d2 e2 -> Shift d1 d2 d12 -> Shift eff d12 e2.
Proof.
  intros (W1 & C1 & F1 & N1 & G1) (W2 & C2 & F2 & N2 & G2) (W3 & C3 & F3 & N3 & G3).
  unfold Shift. rewrite W2, W1, W3, C2, C1, C3, F2, F1, F3, N2, N1, N3.
  repeat rewrite app_assoc. repeat split; auto.
  intro rho. rewrite G2, G1, G3. now rewrite Bool.andb_assoc.
Qed.


(** Une fonction d'effets qui se décale : le résultat ne dépend pas de l'accumulateur de départ, et les effets
    sont ceux de [eff] suivis de ceux qu'elle produit à partir de [eff0]. *)
Definition ShiftFn {l} (F: Eff -> SE l * nat * Eff) : Prop :=
  forall eff, fst (fst (F eff)) = fst (fst (F eff0)) /\ snd (fst (F eff)) = snd (fst (F eff0)) /\
              Shift eff (snd (F eff0)) (snd (F eff)).

Lemma ShiftFn_pre {l} (F: Eff -> SE l * nat * Eff) (st: Eff -> Eff) :
  ShiftFn F -> (forall eff, Shift eff (st eff0) (st eff)) -> ShiftFn (fun eff => F (st eff)).
Proof.
  intros HF Hs eff. destruct (HF (st eff)) as (R1 & C1 & S1). destruct (HF (st eff0)) as (R2 & C2 & S2).
  destruct (HF eff0) as (R0 & C0 & S0). cbv beta. split; [congruence|split; [congruence|]].
  exact (Shift_trans eff (st eff0) _ (st eff) _ _ (Hs eff) S1 S2).
Qed.

Lemma ShiftFn_bind {l1 l} (A: Eff -> SE l1 * nat * Eff) (K: SE l1 -> nat -> Eff -> SE l * nat * Eff) :
  ShiftFn A -> (forall r c, ShiftFn (K r c)) ->
  ShiftFn (fun eff => let '(r, c, e) := A eff in K r c e).
Proof.
  intros HA HK eff. cbv beta.
  destruct (A eff) as [[r c] e] eqn:E1. destruct (A eff0) as [[r0 c0] d] eqn:E0.
  destruct (HA eff) as (R1 & C1 & S1). rewrite E1, E0 in R1, C1, S1. cbn in R1, C1, S1. subst r0 c0.
  destruct (HK r c e) as (R2 & C2 & S2). destruct (HK r c d) as (R3 & C3 & S3). destruct (HK r c eff0) as (R0 & C0 & S0).
  split; [congruence|split; [congruence|]].
  exact (Shift_trans eff d _ e _ _ S1 S2 S3).
Qed.

Lemma ShiftFn_ret {l} (v: SE l) (cnt: nat) : ShiftFn (fun eff => (v, cnt, eff)).
Proof. intro eff. cbn. repeat split; apply Shift_eff0. Qed.

Ltac shtac := unfold Shift, eff0, addFail; cbn; repeat rewrite app_nil_r; repeat split; try reflexivity; try (rewrite app_assoc; reflexivity);
  intro rho; cbn [den eAnd eOr eNot eTrue evalBinBool evalUniBool evalConstT]; repeat match goal with |- context [den ?r ?x] => destruct (den r x) end; reflexivity.

Lemma symA_shift lret (a: ActionT SE lret) : forall pc cnt, ShiftFn (symA a pc cnt).
Proof.
  induction a as [lr meth s marg cont IH | lr lt e cont IH | lr fk cont IH | lr r fk cont IH | lr r fk e a IH | lr c k ta IHta fa IHfa cont IHc | lr e a IH | lr l a IH | lr e]; intros pc cnt.
  - (* MCall *)
    cbn [symA]. eapply ShiftFn_pre with (st := (fun eff => mkEff (e_guard eff) (e_writes eff) (e_calls eff ++ [(pc, meth, s, cnt, existT _ (Syntax.arg s) (joinE marg))]) (e_fail eff) (e_nwrites eff))); [apply IH|].
    intro eff. shtac.
  - (* Let *)
    destruct lt; cbn [symA]; apply IH.
  - (* ReadNondet *)
    destruct fk as [k|T c]; cbn [symA].
    + apply IH.
    + eapply (ShiftFn_pre (symA _ pc cnt) (fun eff => addFail eff "ReadNondet natif")); [apply IH|].
      intro eff. shtac.
  - (* ReadReg *)
    destruct fk as [k|T c]; cbn [symA].
    + apply IH.
    + refine (ShiftFn_bind (symA (cont (natSome T c (SVar (Bit 32) ("rvd_" ++ r)))) (eAnd pc (SVar Bool ("rvv_" ++ r))) cnt) (fun r1 cnt1 e1 => let '(r0, cnt2, e2) := symA (cont c) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1 e1 in (SITE (SVar Bool ("rvv_" ++ r)) r1 r0, cnt2, e2)) _ _).
      * apply IH.
      * intros r1 cnt1.
        refine (ShiftFn_bind (symA (cont c) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1) (fun r0 cnt2 e2 => (SITE (SVar Bool ("rvv_" ++ r)) r1 r0, cnt2, e2)) _ _).
        -- apply IH.
        -- intros r0 cnt2. apply ShiftFn_ret.
  - (* WriteReg *)
    destruct fk as [k|T c]; cbn [symA].
    + eapply (ShiftFn_pre (symA _ pc cnt) (fun eff => mkEff (e_guard eff) (e_writes eff ++ [(pc, r, existT _ k (joinE e))]) (e_calls eff) (e_fail eff) (e_nwrites eff))); [apply IH|].
      intro eff. shtac.
    + eapply (ShiftFn_pre (symA _ pc cnt) (fun eff => mkEff (e_guard eff) (e_writes eff) (e_calls eff) (e_fail eff) (e_nwrites eff ++ [(pc, r, natIsSome T (joinE e), natPayload T (joinE e) (SConst (ConstBit (natToWord 32 0))))]))); [apply IH|].
      intro eff. shtac.
  - (* IfElse *)
    cbn [symA].
    refine (ShiftFn_bind (symA ta (eAnd pc (joinE c)) cnt) (fun rt cnt1 e1 => let '(rf, cnt2, e2) := symA fa (eAnd pc (eNot (joinE c))) cnt1 e1 in symA (cont (SITE (joinE c) rt rf)) pc cnt2 e2) _ _).
    + apply IHta.
    + intros rt cnt1.
      refine (ShiftFn_bind (symA fa (eAnd pc (eNot (joinE c))) cnt1) (fun rf cnt2 e2 => symA (cont (SITE (joinE c) rt rf)) pc cnt2 e2) _ _).
      * apply IHfa.
      * intros rf cnt2. apply IHc.
  - (* Assert *)
    cbn [symA].
    eapply (ShiftFn_pre (symA _ pc cnt) (fun eff => mkEff (eAnd (e_guard eff) (eOr (eNot pc) (joinE e))) (e_writes eff) (e_calls eff) (e_fail eff) (e_nwrites eff))); [apply IH|].
    intro eff. shtac.
  - cbn [symA]. apply IH.
  - cbn [symA]. apply ShiftFn_ret.
Qed.

(** * Effets activés sous une valuation [rho]

    Les écritures, appels et écritures natives d'un [Eff] dont la condition vaut [true] sous [rho]. *)

Section Enabled.
  Variable rho : forall k, string -> type k.

  Fixpoint enW (ws: list (BExp * string * { k : Kind & SE k })) : list (string * { k : FullKind & fullType type k }) :=
    match ws with
    | nil => nil
    | (c, r, existT _ k v) :: t => if den rho c then (r, existT _ (SyntaxKind k) (den rho v)) :: enW t else enW t
    end.

  Fixpoint enC (cs: list (BExp * string * SignatureT * nat * { k : Kind & SE k })) : list (string * nat) :=
    match cs with
    | nil => nil
    | (c, m, _, n, _) :: t => if den rho c then (m, n) :: enC t else enC t
    end.

  Fixpoint enN (ns: list (BExp * string * bool * SExp (Bit 32))) : list (string * bool * word 32) :=
    match ns with
    | nil => nil
    | (c, r, b, v) :: t => if den rho c then (r, b, den rho v) :: enN t else enN t
    end.

  Lemma enW_app l1 l2 : enW (l1 ++ l2) = enW l1 ++ enW l2.
  Proof. induction l1 as [|[[c r] [k v]] t IH]; cbn; auto. destruct (den rho c); cbn; now rewrite IH. Qed.
  Lemma enC_app l1 l2 : enC (l1 ++ l2) = enC l1 ++ enC l2.
  Proof. induction l1 as [|[[[[c m] s] n] x] t IH]; cbn; auto. destruct (den rho c); cbn; now rewrite IH. Qed.
  Lemma enN_app l1 l2 : enN (l1 ++ l2) = enN l1 ++ enN l2.
  Proof. induction l1 as [|[[[c r] b] v] t IH]; cbn; auto. destruct (den rho c); cbn; now rewrite IH. Qed.

  Definition SameEn (e e': Eff) : Prop :=
    enW (e_writes e') = enW (e_writes e) /\ enC (e_calls e') = enC (e_calls e) /\
    enN (e_nwrites e') = enN (e_nwrites e) /\ den rho (e_guard e') = den rho (e_guard e).

  Lemma SameEn_trans e1 e2 e3 : SameEn e1 e2 -> SameEn e2 e3 -> SameEn e1 e3.
  Proof. unfold SameEn; intros (A & B & C & D) (A' & B' & C' & D'); rewrite A', B', C', D'; auto. Qed.

  Definition OffFn {l} (F: Eff -> SE l * nat * Eff) : Prop := forall eff, SameEn eff (snd (F eff)).

  Lemma OffFn_pre {l} (F: Eff -> SE l * nat * Eff) (st: Eff -> Eff) :
    OffFn F -> (forall eff, SameEn eff (st eff)) -> OffFn (fun eff => F (st eff)).
  Proof. intros HF Hs eff. exact (SameEn_trans _ _ _ (Hs eff) (HF (st eff))). Qed.

  Lemma OffFn_bind {l1 l} (A: Eff -> SE l1 * nat * Eff) (K: SE l1 -> nat -> Eff -> SE l * nat * Eff) :
    OffFn A -> (forall r c, OffFn (K r c)) -> OffFn (fun eff => let '(r, c, e) := A eff in K r c e).
  Proof.
    intros HA HK eff. cbv beta. destruct (A eff) as [[r c] e] eqn:E.
    pose proof (HA eff) as H1. rewrite E in H1. cbn in H1.
    exact (SameEn_trans _ _ _ H1 (HK r c e)).
  Qed.

  Lemma OffFn_ret {l} (v: SE l) (cnt: nat) : OffFn (fun eff => (v, cnt, eff)).
  Proof. intro eff. cbn. unfold SameEn; auto. Qed.

  Lemma symA_off lret (a: ActionT SE lret) : forall (pc: BExp) (cnt: nat), den rho pc = false -> OffFn (symA a pc cnt).
  Proof.
    induction a as [lr meth s marg cont IH | lr lt e cont IH | lr fk cont IH | lr r fk cont IH | lr r fk e a IH | lr c k ta IHta fa IHfa cont IHc | lr e a IH | lr l a IH | lr e]; intros pc cnt Hpc.
    - cbn [symA]. eapply OffFn_pre; [apply IH; auto|].
      intro eff. unfold SameEn; cbn. rewrite enC_app. cbn. rewrite Hpc. repeat split; auto using app_nil_r.
    - destruct lt; cbn [symA]; apply IH; auto.
    - destruct fk as [k|T c]; cbn [symA].
      + apply IH; auto.
      + eapply OffFn_pre; [apply IH; auto|]. intro eff. unfold SameEn, addFail; cbn. auto.
    - destruct fk as [k|T c]; cbn [symA].
      + apply IH; auto.
      + refine (OffFn_bind (symA (cont (natSome T c (SVar (Bit 32) ("rvd_" ++ r)))) (eAnd pc (SVar Bool ("rvv_" ++ r))) cnt) (fun r1 cnt1 e1 => let '(r0, cnt2, e2) := symA (cont c) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1 e1 in (SITE (SVar Bool ("rvv_" ++ r)) r1 r0, cnt2, e2)) _ _).
        * apply IH. cbn [den eAnd evalBinBool]. rewrite Hpc. reflexivity.
        * intros r1 cnt1.
          refine (OffFn_bind (symA (cont c) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1) (fun r0 cnt2 e2 => (SITE (SVar Bool ("rvv_" ++ r)) r1 r0, cnt2, e2)) _ _).
          -- apply IH. cbn [den eAnd evalBinBool]. rewrite Hpc. reflexivity.
          -- intros r0 cnt2. apply OffFn_ret.
    - destruct fk as [k|T c]; cbn [symA].
      + eapply OffFn_pre; [apply IH; auto|]. intro eff. unfold SameEn; cbn. rewrite enW_app. cbn. rewrite Hpc. repeat split; auto using app_nil_r.
      + eapply OffFn_pre; [apply IH; auto|]. intro eff. unfold SameEn; cbn. rewrite enN_app. cbn. rewrite Hpc. repeat split; auto using app_nil_r.
    - cbn [symA].
      refine (OffFn_bind (symA ta (eAnd pc (joinE c)) cnt) (fun rt cnt1 e1 => let '(rf, cnt2, e2) := symA fa (eAnd pc (eNot (joinE c))) cnt1 e1 in symA (cont (SITE (joinE c) rt rf)) pc cnt2 e2) _ _).
      + apply IHta. cbn [den eAnd evalBinBool]. rewrite Hpc. reflexivity.
      + intros rt cnt1.
        refine (OffFn_bind (symA fa (eAnd pc (eNot (joinE c))) cnt1) (fun rf cnt2 e2 => symA (cont (SITE (joinE c) rt rf)) pc cnt2 e2) _ _).
        * apply IHfa. cbn [den eAnd evalBinBool]. rewrite Hpc. reflexivity.
        * intros rf cnt2. apply IHc. auto.
    - cbn [symA]. eapply OffFn_pre; [apply IH; auto|].
      intro eff. unfold SameEn; cbn. cbn [den eAnd eOr eNot evalBinBool evalUniBool]. rewrite Hpc. cbn. repeat split; auto.
      now rewrite Bool.andb_true_r.
    - cbn [symA]. apply IH; auto.
    - cbn [symA]. apply OffFn_ret.
  Qed.
End Enabled.

(** * Existence d'un [SemAction] : les cas d'induction sur [AR] *)

Section ArEx.
  Variable rho : forall k, string -> type k.
  Variable oldRegs : RegsT.
  Variable decl : list (string * Kind).
  Hypothesis Hold : forall r k, In (r, k) decl ->
    M.find r oldRegs = Some (existT _ (SyntaxKind k) (rho k ("r_" ++ r))).

  Fixpoint lkW (r: string) (l: list (string * { k : FullKind & fullType type k })) : option { k : FullKind & fullType type k } :=
    match l with
    | nil => None
    | (r', v) :: t => if String.eqb r r' then Some v else lkW r t
    end.

  Lemma lkW_app r l1 l2 : lkW r (l1 ++ l2) = match lkW r l1 with Some v => Some v | None => lkW r l2 end.
  Proof. induction l1 as [|[r' v] t IH]; cbn; auto. destruct (String.eqb r r'); auto. Qed.

  Lemma lkW_in r l v : lkW r l = Some v -> In r (map fst l).
  Proof.
    induction l as [|[r' v'] t IH]; cbn; [discriminate|]. destruct (String.eqb r r') eqn:E.
    - apply String.eqb_eq in E. subst. left. reflexivity.
    - intro H. right. apply IH. exact H.
  Qed.

  Lemma lkW_notin r l : ~ In r (map fst l) -> lkW r l = None.
  Proof.
    induction l as [|[r' v'] t IH]; cbn; auto. intro H. destruct (String.eqb r r') eqn:E.
    - apply String.eqb_eq in E. subst. exfalso. apply H. left. reflexivity.
    - apply IH. intro H'. apply H. right. exact H'.
  Qed.

  Definition runE {l} (a: ActionT SE l) (pc: BExp) (cnt: nat) := snd (symA a pc cnt eff0).
  Definition runV {l} (a: ActionT SE l) (pc: BExp) (cnt: nat) := fst (fst (symA a pc cnt eff0)).

  Lemma Shift_en X D e : Shift X D e ->
    enW rho (e_writes e) = enW rho (e_writes X) ++ enW rho (e_writes D) /\
    enC rho (e_calls e) = enC rho (e_calls X) ++ enC rho (e_calls D) /\
    den rho (e_guard e) = (den rho (e_guard X) && den rho (e_guard D))%bool.
  Proof. intros (W & C & F & N & G). rewrite W, C, G, enW_app, enC_app. auto. Qed.

  Lemma nodup_split {A} (l1 l2: list A) : NoDup (l1 ++ l2) -> NoDup l1 /\ NoDup l2.
  Proof.
    induction l1 as [|a l1 IH]; cbn; intro H.
    - split; [constructor|exact H].
    - inversion H as [|? ? Hn H']; subst. destruct (IH H') as [A1 A2].
      split; [|exact A2]. constructor; [|exact A1]. intro Hi. apply Hn. apply in_or_app. left. exact Hi.
  Qed.

  Lemma nodup_app_disj {A} (l1 l2: list A) : NoDup (l1 ++ l2) -> forall x, In x l1 -> ~ In x l2.
  Proof.
    induction l1 as [|a l1 IH]; cbn.
    - intros _ x Hx. destruct Hx.
    - intros H x Hx. destruct Hx as [Hx|Hin].
      + subst a. inversion H as [|? ? Hn _]; subst. intro H2. apply Hn. apply in_or_app. right. exact H2.
      + inversion H as [|? ? _ Hn']; subst. exact (IH Hn' x Hin).
  Qed.

  Lemma combine lw1 lw2 (lc1 lc2: list (string * nat)) (upd1 upd2: UpdatesT) (calls1 calls2: MethsT) :
    (forall r, M.find r upd1 = lkW r lw1) -> (forall r, M.find r upd2 = lkW r lw2) ->
    (forall m, M.find m calls1 = None <-> ~ In m (map fst lc1)) ->
    (forall m, M.find m calls2 = None <-> ~ In m (map fst lc2)) ->
    NoDup (map fst (lw1 ++ lw2)) -> NoDup (map fst (lc1 ++ lc2)) ->
    M.Disj upd1 upd2 /\ M.Disj calls1 calls2 /\
    (forall r, M.find r (M.union upd1 upd2) = lkW r (lw1 ++ lw2)) /\
    (forall m, M.find m (M.union calls1 calls2) = None <-> ~ In m (map fst (lc1 ++ lc2))).
  Proof.
    intros W1 W2 C1 C2 Nw Nc. rewrite map_app in Nw, Nc.
    refine (conj _ (conj _ (conj _ _))).
    - intro k. destruct (M.find k upd1) eqn:E1.
      + right. intro HI. apply M.F.P.F.in_find_iff in HI. apply HI. rewrite W2.
        apply lkW_notin. rewrite W1 in E1. apply lkW_in in E1. exact (nodup_app_disj _ _ Nw k E1).
      + left. intro HI. apply M.F.P.F.in_find_iff in HI. congruence.
    - intro k. destruct (in_dec String.string_dec k (map fst lc1)) as [Hi|Hi].
      + right. intro HI. apply M.F.P.F.in_find_iff in HI. apply HI. apply C2. exact (nodup_app_disj _ _ Nc k Hi).
      + left. intro HI. apply M.F.P.F.in_find_iff in HI. apply HI. apply C1. exact Hi.
    - intro r. rewrite M.find_union, lkW_app, W1, W2. reflexivity.
    - intro m. rewrite map_app, M.find_union, in_app_iff.
      pose proof (C1 m) as hA. pose proof (C2 m) as hB.
      destruct (M.find m calls1) as [u|] eqn:E1.
      + split; [discriminate|]. intro H. exfalso. apply H. left.
        destruct (in_dec String.string_dec m (map fst lc1)) as [Hi|Hn]; [exact Hi|].
        pose proof (proj2 hA Hn) as Hc. discriminate Hc.
      + pose proof (proj1 hA eq_refl) as Hna. rewrite hB.
        split; intro H.
        * intros [H1|H2]; [exact (Hna H1)|exact (H H2)].
        * intro H2. apply H. right. exact H2.
  Qed.

  (** La conclusion de l'existence, pour l'action [a1] (symbolique) et [a2] (concrète). *)
  Definition Concl {l} (a1: ActionT SE l) (a2: ActionT type l) (pc: BExp) (cnt: nat) : Prop :=
    den rho pc = true -> den rho (e_guard (runE a1 pc cnt)) = true ->
    NoDup (map fst (enW rho (e_writes (runE a1 pc cnt)))) ->
    NoDup (map fst (enC rho (e_calls (runE a1 pc cnt)))) ->
    exists upd calls, SemAction oldRegs a2 upd calls (den rho (runV a1 pc cnt)) /\
      (forall r, M.find r upd = lkW r (enW rho (e_writes (runE a1 pc cnt)))) /\
      (forall m, M.find m calls = None <-> ~ In m (map fst (enC rho (e_calls (runE a1 pc cnt))))).

  Theorem ar_exists lret a1 a2 (H: AR rho decl lret a1 a2) : forall pc cnt, Concl a1 a2 pc cnt.
  Proof.
    induction H as [lret meth s m1 m2 c1 c2 E A IH | lret k e1 e2 c1 c2 E A IH | lret k c1 c2 A IH | lret r k c1 c2 Hin A IH
                   | lret r k e1 e2 a1 a2 E A IH | lret p1 p2 k ta1 ta2 fa1 fa2 c1 c2 E Ata IHta Afa IHfa Ac IHc
                   | lret p1 p2 a1 a2 E A IH | lret l1 l2 a1 a2 A IH | lret e1 e2 E];
      intros pc cnt; unfold Concl, runE, runV.
    - (* MCall *)
      cbn [symA]. intros Hpc Hg Hnd Hnc.
      destruct (symA_shift _ (c1 (SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string)) pc (S cnt)
                  (mkEff (e_guard eff0) (e_writes eff0) (e_calls eff0 ++ [(pc, meth, s, cnt, existT _ (Syntax.arg s) (joinE m1))]) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      apply Shift_en in Sh. destruct Sh as (Wsh & Csh & Gsh).
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      rewrite Gsh in Hg. rewrite Wsh in Hnd. rewrite Csh in Hnc.
      cbn [e_writes e_calls e_guard eff0 enW enC app] in Hg, Hnd, Hnc. rewrite Hpc in Hnc.
      cbn [den eTrue evalConstT] in Hg. cbn [andb orb negb] in Hg.
      cbn [map fst] in Hnc. inversion Hnc as [|? ? Hni Hnc']; subst.
      destruct (IH (SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string) (rho (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string) eq_refl pc (S cnt) Hpc Hg Hnd Hnc') as (upd & calls & S0 & W & C).
      assert (Hnone: M.find meth calls = None) by (apply C; exact Hni).
      exists upd, (M.add meth (existT _ s (evalExpr m2, rho (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string)) calls). rewrite Rv.
      refine (conj _ (conj _ _)).
      + eapply SemMCall; [exact Hnone|reflexivity|exact S0].
      + intro r'. rewrite W. rewrite Wsh. reflexivity.
      + intro m. rewrite Csh. cbn [e_calls eff0 app enC]. rewrite Hpc. cbn [map fst In].
        destruct (String.eqb m meth) eqn:Em.
        * apply String.eqb_eq in Em. subst. rewrite M.find_add_1. split; [discriminate|]. intro H0. exfalso. apply H0. left. reflexivity.
        * assert (Hn: m <> meth) by (intro; subst; rewrite String.eqb_refl in Em; discriminate).
          rewrite M.find_add_2 by exact Hn. rewrite C. split; intros H0 H1; apply H0; [destruct H1 as [H1|H1]; [exfalso; apply Hn; symmetry; exact H1|exact H1]|right; exact H1].
    - (* Let *)
      cbn [symA]. intros Hpc Hg Hnd Hnc.
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      destruct (IH (joinE e1) (evalExpr e2) Hj pc cnt Hpc Hg Hnd Hnc) as (upd & calls & S & W & C).
      exists upd, calls. split; [apply SemLet; exact S|auto].
    - (* Nondet *)
      cbn [symA]. intros Hpc Hg Hnd Hnc.
      destruct (IH (SVar k ("nd" ++ nstr cnt)) (rho k ("nd" ++ nstr cnt)) eq_refl pc (S cnt) Hpc Hg Hnd Hnc) as (upd & calls & S & W & C).
      exists upd, calls. split; [apply (SemReadNondet (SyntaxKind k) (rho k ("nd" ++ nstr cnt))); exact S|auto].
    - (* ReadReg *)
      cbn [symA]. intros Hpc Hg Hnd Hnc.
      destruct (IH (SVar k ("r_" ++ r)) (rho k ("r_" ++ r)) eq_refl pc cnt Hpc Hg Hnd Hnc) as (upd & calls & S & W & C).
      exists upd, calls. split; [eapply SemReadReg; [exact (Hold r k Hin)|exact S]|auto].
    - (* WriteReg *)
      cbn [symA]. intros Hpc Hg Hnd Hnc.
      destruct (symA_shift _ a1 pc cnt (mkEff (e_guard eff0) (e_writes eff0 ++ [(pc, r, existT _ k (joinE e1))]) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      apply Shift_en in Sh. destruct Sh as (Wsh & Csh & Gsh).
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      rewrite Gsh in Hg. rewrite Wsh in Hnd. rewrite Csh in Hnc.
      cbn [e_writes e_calls e_guard eff0 enW enC app] in Hg, Hnd, Hnc. rewrite Hpc in Hnd.
      cbn [den eTrue evalConstT] in Hg. cbn [andb orb negb] in Hg. 
      cbn [map fst] in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst.
      destruct (IH pc cnt Hpc Hg Hnd' Hnc) as (upd & calls & S & W & C).
      assert (Hnone: M.find r upd = None) by (rewrite W; apply lkW_notin; exact Hni).
      exists (M.add r (existT _ (SyntaxKind k) (evalExpr e2)) upd), calls. rewrite Rv.
      refine (conj _ (conj _ _)).
      + eapply SemWriteReg; [exact Hnone|reflexivity|exact S].
      + intro r'. rewrite Wsh. cbn [e_writes eff0 enW app]. rewrite Hpc. cbn [app lkW].
        destruct (String.eqb r' r) eqn:Er.
        * apply String.eqb_eq in Er. subst. rewrite M.find_add_1. rewrite Hj. reflexivity.
        * assert (Hn: r' <> r) by (intro; subst; rewrite String.eqb_refl in Er; discriminate).
          rewrite M.find_add_2 by exact Hn. rewrite W. reflexivity.
      + intro m. rewrite Csh. cbn. apply C.
    - (* IfElse *)
      intros Hpc Hg Hnd Hnc.
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      cbn [symA] in Hg, Hnd, Hnc |- *. revert Hg Hnd Hnc.
      destruct (symA ta1 (eAnd pc (joinE p1)) cnt eff0) as [[rt cnt1] d1] eqn:Eta.
      destruct (symA fa1 (eAnd pc (eNot (joinE p1))) cnt1 d1) as [[rf cnt2] e2] eqn:Efa.
      intros Hg Hnd Hnc.
      cbn [fst snd] in Hg, Hnd, Hnc |- *.
      destruct (symA_shift _ (c1 (SITE (joinE p1) rt rf)) pc cnt2 e2) as (Rv & Rc & Sh).
      apply Shift_en in Sh. destruct Sh as (Wsh & Csh & Gsh).
      rewrite Gsh in Hg. rewrite Wsh in Hnd. rewrite Csh in Hnc. rewrite Rv.
      destruct (den rho (joinE p1)) eqn:Hc.
      + (* branche then *)
        assert (Hpc1: den rho (eAnd pc (joinE p1)) = true) by (cbn [den eAnd evalBinBool]; rewrite Hpc, Hc; reflexivity).
        assert (Hoff: den rho (eAnd pc (eNot (joinE p1))) = false) by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hc; reflexivity).
        pose proof (symA_off rho _ fa1 _ cnt1 Hoff d1) as Hse. rewrite Efa in Hse. cbn [snd] in Hse.
        destruct Hse as (SE1 & SE2 & SE3 & SE4).
        rewrite SE1 in Hnd. rewrite SE2 in Hnc. rewrite SE4 in Hg.
        apply andb_prop in Hg as [Hgd Hgc].
        pose proof (IHta (eAnd pc (joinE p1)) cnt) as IT. unfold Concl, runE, runV in IT. rewrite Eta in IT. cbn [fst snd] in IT.
        pose proof (IHc (SITE (joinE p1) rt rf) (den rho rt) (ltac:(cbn [den]; rewrite Hc; reflexivity)) pc cnt2) as IC. unfold Concl, runE, runV in IC.
        pose proof Hnd as Hnd0. pose proof Hnc as Hnc0.
        rewrite map_app in Hnd, Hnc.
        destruct (nodup_split _ _ Hnd) as [Nd1 Ndc]. destruct (nodup_split _ _ Hnc) as [Nc1 Ncc].
        destruct (IT Hpc1 Hgd Nd1 Nc1) as (u1 & cs1 & S1 & W1 & C1).
        destruct (IC Hpc Hgc Ndc Ncc) as (u2 & cs2 & S2 & W2 & C2).
        destruct (combine _ _ _ _ u1 u2 cs1 cs2 W1 W2 C1 C2 Hnd0 Hnc0) as (HD1 & HD2 & W3 & C3).
        exists (M.union u1 u2), (M.union cs1 cs2). refine (conj _ (conj _ _)).
        * eapply SemIfElseTrue; [exact HD1|exact HD2|symmetry; exact Hj|exact S1|exact S2|reflexivity|reflexivity].
        * intro r. rewrite Wsh, SE1. exact (W3 r).
        * intro m. rewrite Csh, SE2. exact (C3 m).
      + (* branche else *)
        assert (Hoff: den rho (eAnd pc (joinE p1)) = false) by (cbn [den eAnd evalBinBool]; rewrite Hc; apply Bool.andb_false_r).
        assert (Hpc2: den rho (eAnd pc (eNot (joinE p1))) = true) by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hc; reflexivity).
        pose proof (symA_off rho _ ta1 _ cnt Hoff eff0) as Hse. rewrite Eta in Hse. cbn [snd] in Hse.
        destruct Hse as (O1 & O2 & O3 & O4).
        cbn [e_writes e_calls e_guard eff0 enW enC] in O1, O2, O4.
        destruct (symA_shift _ fa1 (eAnd pc (eNot (joinE p1))) cnt1 d1) as (Rv2 & Rc2 & Sh2).
        rewrite Efa in Rv2, Sh2. cbn [snd fst] in Rv2, Sh2.
        apply Shift_en in Sh2. destruct Sh2 as (Wsh2 & Csh2 & Gsh2).
        rewrite Wsh2, O1 in Hnd. rewrite Csh2, O2 in Hnc. rewrite Gsh2, O4 in Hg.
        cbn [app] in Hnd, Hnc. cbn [den eTrue evalConstT] in Hg. cbn [andb orb negb] in Hg.
        apply andb_prop in Hg as [Hgf Hgc].
        pose proof (IHfa (eAnd pc (eNot (joinE p1))) cnt1) as IF. unfold Concl, runE, runV in IF.
        pose proof (IHc (SITE (joinE p1) rt rf) (den rho rf) (ltac:(cbn [den]; rewrite Hc; reflexivity)) pc cnt2) as IC. unfold Concl, runE, runV in IC.
        pose proof Hnd as Hnd0. pose proof Hnc as Hnc0.
        rewrite map_app in Hnd, Hnc.
        destruct (nodup_split _ _ Hnd) as [Nd1 Ndc]. destruct (nodup_split _ _ Hnc) as [Nc1 Ncc].
        destruct (IF Hpc2 Hgf Nd1 Nc1) as (u1 & cs1 & S1 & W1 & C1).
        destruct (IC Hpc Hgc Ndc Ncc) as (u2 & cs2 & S2 & W2 & C2).
        destruct (combine _ _ _ _ u1 u2 cs1 cs2 W1 W2 C1 C2 Hnd0 Hnc0) as (HD1 & HD2 & W3 & C3).
        exists (M.union u1 u2), (M.union cs1 cs2). refine (conj _ (conj _ _)).
        * eapply SemIfElseFalse; [exact HD1|exact HD2|symmetry; exact Hj| |exact S2|reflexivity|reflexivity].
          rewrite <- Rv2 in S1. exact S1.
        * intro r. rewrite Wsh, Wsh2, O1. cbn [app]. exact (W3 r).
        * intro m. rewrite Csh, Csh2, O2. cbn [app]. exact (C3 m).
    - (* Assert *)
      cbn [symA]. intros Hpc Hg Hnd Hnc.
      destruct (symA_shift _ a1 pc cnt (mkEff (eAnd (e_guard eff0) (eOr (eNot pc) (joinE p1))) (e_writes eff0) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      apply Shift_en in Sh. destruct Sh as (Wsh & Csh & Gsh).
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      rewrite Gsh in Hg. rewrite Wsh in Hnd. rewrite Csh in Hnc.
      cbn [e_writes e_calls e_guard eff0 enW enC app] in Hg, Hnd, Hnc.
      cbn [den eAnd eOr eNot eTrue evalBinBool evalUniBool evalConstT] in Hg. rewrite Hpc, Hj in Hg. cbn [andb orb negb] in Hg.
      apply andb_prop in Hg as [Hp Hg].
      destruct (IH pc cnt Hpc Hg Hnd Hnc) as (upd & calls & S & W & C).
      exists upd, calls. rewrite Rv. split; [|split].
      + apply SemAssertTrue; [exact Hp|exact S].
      + intro r. rewrite W. rewrite Wsh. reflexivity.
      + intro m. rewrite Csh. cbn. apply C.
    - (* Displ *)
      cbn [symA]. exact (fun Hpc Hg Hnd Hnc => match IH pc cnt Hpc Hg Hnd Hnc with ex_intro _ upd (ex_intro _ calls (conj Sm (conj W C))) => ex_intro _ upd (ex_intro _ calls (conj (SemDispl _ Sm) (conj W C))) end).
    - (* Return *)
      cbn [symA]. intros Hpc Hg Hnd Hnc.
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      exists (M.empty _), (M.empty _). refine (conj _ (conj _ _)).
      + apply SemReturn; exact Hj.
      + intro r. rewrite M.find_empty. reflexivity.
      + intro m. rewrite M.find_empty. split; [intros _ HI; cbn in HI; exact HI|intros _; reflexivity].
  Qed.
End ArEx.
