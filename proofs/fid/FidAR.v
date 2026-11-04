(** T3, étape 3 : la relation [AR] (FidSound.v) entre les deux instanciations d'une règle PHOAS est démontrée pour
    les règles du processeur de Kami aplati ([FidRun.flat]) dont l'action n'emploie pas de registre natif : elle ne
    se déduit pas d'une paramétricité de Kami, mais de la forme calculée de chaque règle ([vm_compute]) que le tactique
    [ar_tac] parcourt constructeur par constructeur ([er_tac] pour les expressions).  Restent à traiter : les règles à
    registres natifs (lecture [readVal.*] des mémoires programme : [instFetchRsIgnore], [instFetchRq], [instFetchRs],
    [pgmInitRs], [pgmInitRsEnd]) et les deux gros retraits [wbNm], [wbNmZ] (délai de la tactique). *)

From Coq Require Import String List.
Require Import Kami.Syntax Kami.Lib.Word Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidRun.
Local Open Scope string_scope.

Definition rl : list (Attribute (Action Void)) := ltac:(let x := eval vm_compute in (getRules flat) in exact x).
Definition decl_of (m: Modules) : list (string * Kind) :=
  flat_map (fun r => match attrType r with
                     | RegInitCustom (existT _ fk _) => match fk with SyntaxKind k => cons (attrName r, k) nil | _ => nil end
                     | RegInitDefault fk => match fk with SyntaxKind k => cons (attrName r, k) nil | _ => nil end
                     end) (getRegInits m).
Definition decl : list (string * Kind) := ltac:(let x := eval vm_compute in (decl_of flat) in exact x).
Definition rule_of (nm: string) := find (fun r => String.eqb (attrName r) nm) rl.

Definition ARrule (nm: string) := forall rho,
  match rule_of nm with
  | Some r => AR rho decl Void (attrType r SE) (attrType r type)
  | None => True
  end.

(** Un changement de largeur par une égalité d'entiers (la largeur d'adresse d'instruction de [KamiProc]) :
    la même preuve des deux côtés. *)
Lemma ER_cast rho Rn n m (P: n = m) (e1: Expr SE (SyntaxKind (Bit n))) (e2: Expr type (SyntaxKind (Bit n))) :
  ER rho Rn (SyntaxKind (Bit n)) e1 e2 ->
  ER rho Rn (SyntaxKind (Bit m)) (match P in _ = m' return Expr SE (SyntaxKind (Bit m')) with eq_refl => e1 end)
                                (match P in _ = m' return Expr type (SyntaxKind (Bit m')) with eq_refl => e2 end).
Proof. intro H. destruct P. exact H. Qed.

Ltac er_tac := repeat first
  [ apply ERVar; assumption | apply ERConst
  | match goal with |- ER _ _ _ (@ReadField _ ?n ?ls ?i _) _ => eapply (@ERReadField _ _ n ls i) end
  | eapply ER_cast
  | constructor ].
Ltac ar_tac :=
  repeat first
    [ apply ARReturn; er_tac
    | apply ARNondet; intros ? ? ?
    | apply ARLet; [er_tac|intros ? ? ?]
    | apply ARWriteReg; [er_tac|]
    | apply ARAssert; [er_tac|]
    | apply ARDispl
    | apply ARMCall; [er_tac|intros ? ? ?]
    | apply ARIfElse; [er_tac| | |intros ? ? ?]
    | eapply ARReadReg; [vm_compute; tauto|intros ? ? ?] ].
Ltac prove_rule := intro rho; vm_compute; ar_tac.

Lemma ar_irqSample : ARrule "irqSample". Proof. prove_rule. Qed.
Lemma ar_execBypass : ARrule "execBypass". Proof. prove_rule. Qed.
Lemma ar_pgmInitRq : ARrule "pgmInitRq". Proof. prove_rule. Qed.
Lemma ar_pgmInitRqEnd : ARrule "pgmInitRqEnd". Proof. prove_rule. Qed.
Lemma ar_wrongEpoch : ARrule "wrongEpoch". Proof. prove_rule. Qed.
Lemma ar_decodeLd : ARrule "decodeLd". Proof. prove_rule. Qed.
Lemma ar_decodeSt : ARrule "decodeSt". Proof. prove_rule. Qed.
Lemma ar_decodeNm : ARrule "decodeNm". Proof. prove_rule. Qed.
Lemma ar_modifyPc : ARrule "modifyPc". Proof. prove_rule. Qed.
Lemma ar_execNm : ARrule "execNm". Proof. prove_rule. Qed.
Lemma ar_reqLd : ARrule "reqLd". Proof. prove_rule. Qed.
Lemma ar_reqSt : ARrule "reqSt". Proof. prove_rule. Qed.
Lemma ar_repSt : ARrule "repSt". Proof. prove_rule. Qed.
Lemma ar_repLdZ : ARrule "repLdZ". Proof. prove_rule. Qed.
Lemma ar_repLd : ARrule "repLd". Proof. prove_rule. Qed.
Lemma ar_reqStF : ARrule "reqStF". Proof. prove_rule. Qed.
Lemma ar_reqLdF : ARrule "reqLdF". Proof. prove_rule. Qed.
