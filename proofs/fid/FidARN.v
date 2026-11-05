(** T3, étape 3 (docs/t3-fidelite-cadrage.md §5.9) : couche additive pour les registres natifs [readVal.*].
    [ARN] reprend [AR] (FidSound.v, inchangé) et ajoute la lecture et l'écriture d'un registre natif
    de genre [option (SExp (Bit 32))] côté symbolique et [option (type (Bit 32))] côté concret, reliés par
    [RnO] : [Some e] à [Some w] quand [den rho e = w], [None] à [None]. *)

From Coq Require Import String List.
Require Import Kami.Lib.Word Kami.Syntax Kami.Lib.FMap Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidRun fid.FidAR.
Local Open Scope string_scope.

Section ActRelN.
  Variable rho : forall k, string -> type k.
  Variable decl : list (string * Kind).
  Variable ndecl : list string.

  Inductive RnO : option (SExp (Bit 32)) -> option (type (Bit 32)) -> Prop :=
  | RnNone : RnO None None
  | RnSome e w : den rho e = w -> RnO (Some e) (Some w).

  Inductive ARN : forall lret, ActionT SE lret -> ActionT type lret -> Prop :=
  | ANMCall lret meth s m1 m2 c1 c2 : ER rho (fun T a b => a = b) (SyntaxKind (arg s)) m1 m2 ->
      (forall v1 v2, den rho v1 = v2 -> ARN lret (c1 v1) (c2 v2)) ->
      ARN lret (MCall meth s m1 c1) (MCall meth s m2 c2)
  | ANLet lret k e1 e2 c1 c2 : ER rho (fun T a b => a = b) (SyntaxKind k) e1 e2 ->
      (forall v1 v2, den rho v1 = v2 -> ARN lret (c1 v1) (c2 v2)) ->
      ARN lret (@Let_ SE lret (SyntaxKind k) e1 c1) (@Let_ type lret (SyntaxKind k) e2 c2)
  | ANNondet lret k c1 c2 :
      (forall v1 v2, den rho v1 = v2 -> ARN lret (c1 v1) (c2 v2)) ->
      ARN lret (@ReadNondet SE lret (SyntaxKind k) c1) (@ReadNondet type lret (SyntaxKind k) c2)
  | ANReadReg lret r k c1 c2 : In (r, k) decl ->
      (forall v1 v2, den rho v1 = v2 -> ARN lret (c1 v1) (c2 v2)) ->
      ARN lret (@ReadReg SE lret r (SyntaxKind k) c1) (@ReadReg type lret r (SyntaxKind k) c2)
  | ANReadRegN lret r c1 c2 : In r ndecl ->
      (forall v1 v2, RnO v1 v2 -> ARN lret (c1 v1) (c2 v2)) ->
      ARN lret (@ReadReg SE lret r (@NativeKind (option (SExp (Bit 32))) None) c1)
               (@ReadReg type lret r (@NativeKind (option (type (Bit 32))) None) c2)
  | ANWriteReg lret r k e1 e2 a1 a2 : ER rho (fun T a b => a = b) (SyntaxKind k) e1 e2 -> ARN lret a1 a2 ->
      ARN lret (@WriteReg SE lret r (SyntaxKind k) e1 a1) (@WriteReg type lret r (SyntaxKind k) e2 a2)
  | ANWriteNone lret r a1 a2 : ARN lret a1 a2 ->
      ARN lret (@WriteReg SE lret r (@NativeKind (option (SExp (Bit 32))) None) (Var SE (@NativeKind (option (SExp (Bit 32))) None) None) a1)
               (@WriteReg type lret r (@NativeKind (option (type (Bit 32))) None) (Var type (@NativeKind (option (type (Bit 32))) None) None) a2)
  | ANWriteSome lret r x1 x2 a1 a2 : den rho x1 = x2 -> ARN lret a1 a2 ->
      ARN lret (@WriteReg SE lret r (@NativeKind (option (SExp (Bit 32))) None) (Var SE (@NativeKind (option (SExp (Bit 32))) None) (Some x1)) a1)
               (@WriteReg type lret r (@NativeKind (option (type (Bit 32))) None) (Var type (@NativeKind (option (type (Bit 32))) None) (Some x2)) a2)
  | ANIfElse lret p1 p2 k ta1 ta2 fa1 fa2 c1 c2 : ER rho (fun T a b => a = b) (SyntaxKind Bool) p1 p2 ->
      ARN k ta1 ta2 -> ARN k fa1 fa2 ->
      (forall v1 v2, den rho v1 = v2 -> ARN lret (c1 v1) (c2 v2)) ->
      ARN lret (@IfElse SE lret p1 k ta1 fa1 c1) (@IfElse type lret p2 k ta2 fa2 c2)
  | ANAssert lret p1 p2 a1 a2 : ER rho (fun T a b => a = b) (SyntaxKind Bool) p1 p2 -> ARN lret a1 a2 ->
      ARN lret (Assert_ p1 a1) (Assert_ p2 a2)
  | ANDispl lret l1 l2 a1 a2 : ARN lret a1 a2 -> ARN lret (Displ l1 a1) (Displ l2 a2)
  | ANReturn lret e1 e2 : ER rho (fun T a b => a = b) (SyntaxKind lret) e1 e2 -> ARN lret (Return e1) (Return e2).
End ActRelN.

Definition ndecl : list string := "readVal.pgm" :: nil.

Definition ARNrule (nm: string) := forall rho,
  match rule_of nm with
  | Some r => ARN rho decl ndecl Void (Kami.Lib.Struct.attrType r SE) (Kami.Lib.Struct.attrType r type)
  | None => True
  end.

Lemma den_cast rho n m (P: n = m) (x1: SExp (Bit n)) (x2: type (Bit n)) :
  den rho x1 = x2 ->
  den rho (match P in _ = m' return SExp (Bit m') with eq_refl => x1 end) =
  (match P in _ = m' return type (Bit m') with eq_refl => x2 end).
Proof. intro H. destruct P. exact H. Qed.

Ltac cast_tac :=
  match goal with
  | |- context [match ?P in _ = _ return _ with eq_refl => _ end] =>
      let H := fresh "PP" in generalize P as H; intro H;
      let E := fresh "EE" in assert (E: H = eq_refl) by apply Peano_dec.UIP_nat;
      rewrite E; cbn
  end.

Ltac ern_tac := repeat first
  [ apply ERVar; first [assumption | cast_tac; assumption] | apply ERConst
  | match goal with |- ER _ _ _ (@ReadField _ ?n ?ls ?i _) _ => eapply (@ERReadField _ _ n ls i) end
  | eapply ER_cast | constructor ].
Ltac arn_tac :=
  repeat first
    [ apply ANReturn; ern_tac
    | apply ANNondet; intros ? ? ?
    | apply ANLet; [ern_tac|intros ? ? ?]
    | apply ANWriteNone
    | apply ANWriteSome; [first [assumption | cast_tac; assumption]|]
    | apply ANWriteReg; [ern_tac|]
    | apply ANAssert; [ern_tac|]
    | apply ANDispl
    | apply ANMCall; [ern_tac|intros ? ? ?]
    | apply ANIfElse; [ern_tac| | |intros ? ? ?]
    | apply ANReadRegN; [vm_compute; tauto|]; intros ? ? ?; match goal with H: RnO _ _ _ |- _ => destruct H end
    | eapply ANReadReg; [vm_compute; tauto|intros ? ? ?] ].
Ltac prove_rulen := intro rho; vm_compute; arn_tac.

Lemma arn_instFetchRsIgnore : ARNrule "instFetchRsIgnore". Proof. prove_rulen. Qed.
Lemma arn_instFetchRq : ARNrule "instFetchRq". Proof. prove_rulen. Qed.
Lemma arn_instFetchRs : ARNrule "instFetchRs". Proof. prove_rulen. Qed.
Lemma arn_pgmInitRs : ARNrule "pgmInitRs". Proof. prove_rulen. Qed.
Lemma arn_pgmInitRsEnd : ARNrule "pgmInitRsEnd". Proof. prove_rulen. Qed.
