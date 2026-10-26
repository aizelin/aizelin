(** * T14.4 (1) : construction explicite des pas du pipeline [p4mm]

    Un [Step] de [p4mm] (un [ConcatMod]) est une liste de sous-pas : la règle qui tire et une méthode par appel qu'elle
    fait, le tout « bien caché » (chaque appel interne est servi par la méthode correspondante, avec le même argument et
    le même retour).  On le construit par [SubstepsInd] : la règle d'abord ([chain_rule], sa sémantique fixe les
    arguments et les retours des appels), puis une méthode par appel ([chain_meth], qui lit l'argument et le retour
    attendus dans la carte des appels et maintient l'invariant « toute définition est servie à l'identique »,
    [M.Sub (defs l) (calls l)]) ; [step_of_chain] en déduit [Step] ([wellHidden] : les définitions s'annulent par
    [subtractKV_sub_empty], les appels internes restants sont exclus par un test booléen sur les listes de clés).
    Les lemmes [xxx_fires] construisent le pas d'une règle à partir des valeurs des registres et des gardes. *)

From Coq Require Import Bool String List ZArith Lia.
Require Import Kami.Lib.CommonTactics Kami.Lib.ilist Kami.Lib.Word.
Require Import Kami.Lib.Struct Kami.Lib.FMap Kami.Lib.StringEq Kami.Lib.Indexer.
Require Import Kami.Syntax Kami.Semantics Kami.SemFacts Kami.Notations Kami.Tactics.
Require Import Kami.PrimFifo Kami.PrimBram.
Require Import Kami.Ex.MemTypes Kami.Ex.MemAsync Kami.Ex.NativeFifo Kami.Ex.Btb.
Require Import Kami.Ex.SC Kami.Ex.IsaRv32 Kami.Ex.ProcThreeStage Kami.Ex.ProcFetch Kami.Ex.ProcFetchDecode.
Require Import Kami.Ex.ProcMemCorrect.
Require Import processor.KamiProc.
Require Import processor.KamiPipeRel.
Import ListNotations.

Local Open Scope Z_scope.
Local Notation nwidth := (Z.to_nat width).

Section Pipe.
  Context {instrMemSizeLg memSizeLg: Z}.
  Hypothesis (Hiaddr: 3 <= instrMemSizeLg <= 30).
  Variables (memInit: MemInit (Z.to_nat memSizeLg))
            (rv32MMIO: AbsMMIO nwidth).

  Definition p4mm := KamiProc.p4mm Hiaddr memInit rv32MMIO.
  Local Notation niaddr := (Z.to_nat instrMemSizeLg).

  (** ** Les listes du module, calculées une fois pour toutes *)
  Definition defsL := Eval vm_compute in (getDefs p4mm).
  Lemma defs_list: getDefs p4mm = defsL.
  Proof. vm_compute; reflexivity. Qed.
  Definition rulesB := Eval simpl in (getRules p4mm).
  Lemma rules_eq: getRules p4mm = rulesB.
  Proof. reflexivity. Qed.
  Definition defsB := Eval simpl in (getDefsBodies p4mm).
  Lemma defsB_eq: getDefsBodies p4mm = defsB.
  Proof. reflexivity. Qed.

  (** ** La chaîne de sous-pas *)
  Definition emptyLabel: LabelT := {| annot := None; defs := M.empty _; calls := M.empty _ |}.

  (** La règle, premier sous-pas. *)
  Lemma cons_rule: forall o r (a: Action Void) u cs,
      In {| attrName := r; attrType := a |} (getRules p4mm) ->
      SemAction o (a type) u cs WO ->
      SubstepsInd p4mm o u {| annot := Some (Some r); defs := M.empty _; calls := cs |}.
  Proof.
    intros o r a u cs Hin Hsem.
    eapply SubstepsCons with (u := M.empty _) (l := emptyLabel) (su := u) (scs := cs) (sul := Rle (Some r)).
    - constructor.
    - eapply SingleRule; eassumption.
    - split; [apply M.Disj_empty_2|]. split; [apply M.Disj_empty_2|]. exact I.
    - symmetry; apply M.union_empty_L.
    - unfold mergeLabel, getLabel, emptyLabel; cbv beta iota.
      rewrite M.union_empty_L, M.union_empty_R; reflexivity.
  Qed.

  (** Une méthode appelée par la règle : son argument et son retour sont ceux inscrits dans la carte des appels. *)
  Lemma cons_meth: forall o u l (f: DefMethT)
                          (argV: type (arg (projT1 (attrType f)))) (retV: type (ret (projT1 (attrType f)))) su scs,
      SubstepsInd p4mm o u l ->
      In f (getDefsBodies p4mm) ->
      M.find (attrName f) (calls l) = Some (existT _ (projT1 (attrType f)) (argV, retV)) ->
      SemAction o (projT2 (attrType f) type argV) su scs retV ->
      M.Disj su u ->
      M.Disj scs (calls l) ->
      M.find (attrName f) (defs l) = None ->
      SubstepsInd p4mm o (M.union u su)
                  {| annot := annot l;
                     defs := M.add (attrName f) (existT _ (projT1 (attrType f)) (argV, retV)) (defs l);
                     calls := M.union scs (calls l) |}.
  Proof.
    intros o u l f argV retV su scs Hss Hin Hfind Hsem Hdu Hdc Hdef.
    eapply SubstepsCons with (su := su) (scs := scs)
                             (sul := Meth (Some {| attrName := attrName f; attrType := existT _ _ (argV, retV) |})).
    - exact Hss.
    - eapply SingleMeth; [exact Hin | exact Hsem | reflexivity].
    - split; [exact Hdu|]. split; [exact Hdc|].
      destruct l as [la ld lc]; simpl in *.
      destruct la; cbv beta iota; apply M.F.P.F.not_find_in_iff; exact Hdef.
    - reflexivity.
    - destruct l as [la ld lc]; unfold mergeLabel, getLabel; cbv beta iota.
      rewrite M.union_add, M.union_empty_L; reflexivity.
  Qed.

  (** La chaîne avec son invariant : toute définition est servie à l'identique. *)
  Definition Chain (o u: RegsT) (l: LabelT) := SubstepsInd p4mm o u l /\ M.Sub (defs l) (calls l).

  Lemma chain_rule: forall o r (a: Action Void) u cs,
      In {| attrName := r; attrType := a |} (getRules p4mm) ->
      SemAction o (a type) u cs WO ->
      Chain o u {| annot := Some (Some r); defs := M.empty _; calls := cs |}.
  Proof. intros; split; [eapply cons_rule; eassumption | apply M.Sub_empty_1]. Qed.

  Lemma chain_meth: forall o u l (f: DefMethT)
                           (argV: type (arg (projT1 (attrType f)))) (retV: type (ret (projT1 (attrType f)))) su scs,
      Chain o u l ->
      In f (getDefsBodies p4mm) ->
      M.find (attrName f) (calls l) = Some (existT _ (projT1 (attrType f)) (argV, retV)) ->
      SemAction o (projT2 (attrType f) type argV) su scs retV ->
      M.Disj su u ->
      M.Disj scs (calls l) ->
      M.find (attrName f) (defs l) = None ->
      Chain o (M.union u su)
            {| annot := annot l;
               defs := M.add (attrName f) (existT _ (projT1 (attrType f)) (argV, retV)) (defs l);
               calls := M.union scs (calls l) |}.
  Proof.
    intros o u l f argV retV su scs [Hss Hsub] Hin Hfind Hsem Hdu Hdc Hdef.
    split; [eapply cons_meth; eassumption|].
    unfold M.Sub in *; intros k w Hk; simpl in *.
    destruct (string_dec k (attrName f)) as [Heq|Hne].
    - subst k. rewrite M.find_add_1 in Hk. inversion Hk; subst w.
      apply M.Disj_find_union_2; [exact Hdc | exact Hfind].
    - rewrite M.find_add_2 in Hk by exact Hne.
      apply M.Disj_find_union_2; [exact Hdc | apply Hsub; exact Hk].
  Qed.

  (** Test booléen : toute clé de [defsL] (méthodes du module) présente dans [kc] (sur-approximation des appels) est
      dans [kd] (sous-approximation des définitions) — les appels internes restants sont tous servis. *)
  Definition served (kc kd: list string): bool :=
    forallb (fun k => negb (string_in k kc) || string_in k kd) defsL.

  Lemma step_of_chain: forall o u l kc kd,
      Chain o u l ->
      M.KeysSubset (calls l) kc ->
      M.KeysSupset (defs l) kd ->
      served kc kd = true ->
      Step p4mm o u (hide l).
  Proof.
    intros o u l kc kd [Hss Hsub] Hkc Hkd Hsv.
    apply step_consistent; constructor; [exact Hss|].
    destruct l as [la ld lc].
    cbv beta iota delta [defs calls annot hide wellHidden] in Hsub, Hkc, Hkd |- *.
    rewrite defs_list. split.
    - rewrite M.subtractKV_sub_empty by exact Hsub. apply M.KeysDisj_empty.
    - intros k Hk Hin.
      apply M.F.P.F.in_find_iff in Hin.
      rewrite M.subtractKV_find in Hin.
      destruct (M.find k lc) as [v|] eqn:Hc; [|apply Hin; reflexivity].
      assert (Hkc': In k kc) by (apply Hkc; apply M.F.P.F.in_find_iff; rewrite Hc; discriminate).
      assert (Hkd': In k kd).
      { unfold served in Hsv. rewrite forallb_forall in Hsv. specialize (Hsv k Hk).
        destruct (string_in k kc) eqn:E1; [|apply string_in_false in E1; contradiction].
        destruct (string_in k kd) eqn:E2; [apply string_in_true; exact E2 | discriminate]. }
      specialize (Hkd k Hkd'). apply M.F.P.F.in_find_iff in Hkd.
      destruct (M.find k ld) as [w|] eqn:Hd; [|apply Hkd; reflexivity].
      specialize (Hsub k w Hd). rewrite Hsub in Hc; inversion Hc; subst v.
      destruct (signIsEq w w); [apply Hin; reflexivity | contradiction].
  Qed.

  (** ** Tactiques *)
  (* liste des clés d'une carte explicite *)
  Ltac mkeys m :=
    lazymatch m with
    | M.add ?k _ ?r => let l := mkeys r in constr:(k :: l)
    | M.union ?a ?b => let la := mkeys a in let lb := mkeys b in constr:(List.app la lb)
    | M.empty _ => constr:(@nil string)
    end.
  Ltac in_list := simpl; repeat (first [left; reflexivity | right]).
  Ltac mkeysubset :=
    repeat first [refine (M.KeysSubset_union _ _) | exact (M.KeysSubset_empty _)
                  | (refine (M.KeysSubset_add _ _); [| in_list])].
  Ltac min_add :=
    repeat first [(apply M.F.P.F.add_in_iff; left; reflexivity) | (apply M.F.P.F.add_in_iff; right)].
  Ltac mkeysupset :=
    let k := fresh "k" in let Hk := fresh "Hk" in
    unfold M.KeysSupset; intros k Hk; simpl in Hk;
    repeat (destruct Hk as [Hk|Hk]; [subst k; min_add|]); contradiction.
  Ltac mproj := cbv beta iota delta [calls defs annot].
  Ltac mdisj :=
    mproj;
    lazymatch goal with
    | |- M.Disj ?m1 ?m2 =>
      let k1 := mkeys m1 in let k2 := mkeys m2 in
      refine (@M.DisjList_KeysSubset_Disj _ _ _ k1 k2 _ _ _);
      [apply disjList_check; reflexivity | mkeysubset | mkeysubset]
    end.
  (* appartenance d'une règle (corps déjà fixé) ou d'une méthode (par son nom, chaîne littérale) *)
  Ltac in_rules := rewrite rules_eq; unfold rulesB; simpl; repeat (first [left; reflexivity | right]).
  Ltac in_defs nm :=
    rewrite defsB_eq; unfold defsB; simpl;
    repeat lazymatch goal with
           | |- ?x = _ \/ _ =>
             let n := eval vm_compute in (attrName x) in
             tryif constr_eq n nm then (left; reflexivity) else right
           | |- ?x = _ =>
             let n := eval vm_compute in (attrName x) in
             tryif constr_eq n nm then reflexivity else fail 97 "in_defs: methode introuvable"
           end.
  (* déroulement d'un corps d'action ; les gardes et branches concrètes se décident par calcul *)
  Ltac kread := eapply SemReadReg; [eassumption|].
  Ltac kstep :=
    cbv beta;
    lazymatch goal with
    | |- SemAction _ (ReadReg _ _ _) _ _ _ => kread
    | |- SemAction _ (Let_ _ _) _ _ _ => eapply SemLet
    | |- SemAction _ (WriteReg _ _ _) _ _ _ => eapply SemWriteReg; [shelve | reflexivity |]
    | |- SemAction _ (Return _) _ _ _ => eapply SemReturn; reflexivity
    | |- SemAction _ (Displ _ _) _ _ _ => eapply SemDispl
    | |- SemAction _ (Assert_ _ _) _ _ _ => eapply SemAssertTrue; [reflexivity|]
    | |- SemAction _ (IfElse _ _ _ _) _ _ _ =>
      first [eapply SemIfElseTrue; [shelve | shelve | reflexivity | | | reflexivity | reflexivity]
            | eapply SemIfElseFalse; [shelve | shelve | reflexivity | | | reflexivity | reflexivity]]
    | |- SemAction _ _ _ _ _ => progress unfold ProcThreeStage.commitPcP, ProcThreeStage.commitPc
    end.
  Ltac ksteps := repeat kstep.
  Ltac kassert tac := cbv beta; eapply SemAssertTrue; [tac|].
  Tactic Notation "kcall" constr(v) := cbv beta; eapply SemMCall with (mret := v); [shelve | reflexivity |].
  Ltac kif Hb :=
    cbv beta;
    lazymatch type of Hb with
    | _ = true => eapply SemIfElseTrue; [shelve | shelve | exact Hb | | | reflexivity | reflexivity]
    | _ = false => eapply SemIfElseFalse; [shelve | shelve | exact Hb | | | reflexivity | reflexivity]
    end.
  (* corps d'une méthode : [projT2 (attrType f) type argV] -> l'action *)
  Ltac kbody :=
    cbn [projT2 attrType]; cbv beta;
    unfold PrimFifo.fifoEnq, PrimFifo.fifoDeq, PrimFifo.fifoIsFull, PrimFifo.fifoClear,
      PrimBram.bramPutRq, PrimBram.bramGetRs, NativeFifo.nativeEnq, NativeFifo.nativeDeq;
    cbv beta; ksteps.
  (* les buts mis de côté : [find = None] dans des cartes explicites (par calcul), disjonctions *)
  Ltac kside := first [reflexivity | mdisj].
  Ltac mflat_in H :=
    repeat first [rewrite M.union_add in H | rewrite M.union_empty_L in H | rewrite M.union_empty_R in H].
  (* la chaîne : une méthode par appel de la carte [cs] (de l'extérieur vers l'intérieur), la règle au fond *)
  Ltac kserve Hsem cs nm :=
    lazymatch cs with
    | M.add ?mn _ ?rest =>
      let mn2 := eval vm_compute in mn in
      eapply chain_meth;
      [ kserve Hsem rest nm | in_defs mn2 | reflexivity | kbody | mdisj | mdisj | reflexivity ]
    | M.empty _ => eapply chain_rule with (r := nm); [in_rules | exact Hsem]
    end.
  Ltac kstep_of Hsem nm :=
    mflat_in Hsem;
    lazymatch type of Hsem with
    | SemAction _ _ _ ?cs _ =>
      do 2 eexists; split;
      [ eapply step_of_chain;
        [ kserve Hsem cs nm
        | mproj; lazymatch goal with |- M.KeysSubset ?m ?kc => let k := mkeys m in unify kc k; mkeysubset end
        | mproj; lazymatch goal with |- M.KeysSupset ?m ?kd => let k := mkeys m in unify kd k; mkeysupset end
        | vm_compute; reflexivity ]
      | reflexivity ]
    end.
  (* le corps d'une règle, lu dans [rulesB] *)
  Ltac rule_body nm :=
    let rs := eval unfold rulesB in rulesB in
    let rec find l :=
        lazymatch l with
        | {| attrName := nm; attrType := ?a |} :: _ => a
        | _ :: ?t => find t
        end in
    find rs.

  (** ** Gardes *)
  Lemma evalEq_true k (e1 e2 : Expr type (SyntaxKind k)) :
    evalExpr e1 = evalExpr e2 -> evalExpr (Eq e1 e2) = true.
  Proof. intros H. simpl. destruct (isEq k (evalExpr e1) (evalExpr e2)); [reflexivity | contradiction]. Qed.
  Lemma evalEq_false k (e1 e2 : Expr type (SyntaxKind k)) :
    evalExpr e1 <> evalExpr e2 -> evalExpr (Eq e1 e2) = false.
  Proof. intros H. simpl. destruct (isEq k (evalExpr e1) (evalExpr e2)); [contradiction | reflexivity]. Qed.
  Lemma evalNeg_true (e : Expr type (SyntaxKind Bool)) : evalExpr e = false -> evalExpr (UniBool NegB e) = true.
  Proof. intros H. simpl. rewrite H. reflexivity. Qed.
  Lemma evalNegEq_true k (e1 e2 : Expr type (SyntaxKind k)) :
    evalExpr e1 <> evalExpr e2 -> evalExpr (UniBool NegB (Eq e1 e2)) = true.
  Proof. intros H. apply evalNeg_true, evalEq_false, H. Qed.

  (** ** Notations des instances concrètes *)
  Local Notation exec := (IsaRv32.rv32Exec nwidth).
  Local Notation d2eEltK := (Struct (@d2eEltI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx)).
  Local Notation e2wEltK := (Struct (@e2wEltI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx)).
  Local Notation e2wDecInst := (@e2wDecInstI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation e2wVal := (@e2wValI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eOpType := (@d2eOpTypeI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eDst := (@d2eDstI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eEpoch := (@d2eEpochI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eCurPc := (@d2eCurPcI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eNextPc := (@d2eNextPcI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eRawInst := (@d2eRawInstI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eVal1 := (@d2eVal1I nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eVal2 := (@d2eVal2I nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation rfK := (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)).
  Local Notation sbK := (SyntaxKind (Vector Bool rv32RfIdx)).
  Local Notation pcK := (SyntaxKind (Pc nwidth)).

  (** Le prochain pc décidé par l'étage d'écriture pour une instruction [Nm] (le [npc] de [commitPcP]), et le test de
      redirection [npc != npcp]. *)
  Definition nmNpc (rfv: fullType type rfK) (privv: fullType type (SyntaxKind rv32PrivK)) (mtipv: bool)
             (d2ev: fullType type (SyntaxKind d2eEltK)) : fullType type pcK :=
    evalExpr (ITE (Var type (SyntaxKind Bool)
                       (evalExpr (@privIs _ _ _ _ exec type privv mtipv (evalExpr (d2eVal1 d2ev)) (evalExpr (d2eVal2 d2ev))
                                           (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eRawInst d2ev)))))
                  (Var type pcK
                       (evalExpr (@privNpc _ _ _ _ exec type privv mtipv (evalExpr (d2eVal1 d2ev)) (evalExpr (d2eVal2 d2ev))
                                            (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eRawInst d2ev)))))
                  (@getNextPc _ _ _ _ exec type rfv (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eRawInst d2ev)))).
  Definition redirect (npcv npcpv: fullType type pcK) : bool :=
    evalExpr (UniBool NegB (Eq (Var type pcK npcv) (Var type pcK npcpv))).

  (** ** [wbNmZ] : écriture d'une instruction [Nm] de destination [x0] *)
  Lemma wbNmZ_fires (o: RegsT) (rfv: fullType type rfK) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (eev: bool) (sbv: fullType type sbK) (privv: fullType type (SyntaxKind rv32PrivK)) (mtipv: bool) (b: bool) :
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.e2w"%string o = Some (existT _ (SyntaxKind e2wEltK) e2weltv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "sbFlags"%string o = Some (existT _ sbK sbv) ->
    M.find "priv"%string o = Some (existT _ (SyntaxKind rv32PrivK) privv) ->
    M.find "mtip"%string o = Some (existT _ (SyntaxKind Bool) mtipv) ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    evalExpr (d2eEpoch (evalExpr (e2wDecInst e2weltv))) = eev ->
    evalExpr (d2eOpType (evalExpr (e2wDecInst e2weltv))) = opNm ->
    evalExpr (d2eDst (evalExpr (e2wDecInst e2weltv))) = $0 ->
    redirect (nmNpc rfv privv mtipv (evalExpr (e2wDecInst e2weltv)))
             (evalExpr (d2eNextPc (evalExpr (e2wDecInst e2weltv)))) = b ->
    exists u l, Step p4mm o u l /\ annot l = Some (Some "wbNmZ"%string).
  Proof.
    intros Hstall Hrf He2wf He2we Heev Hsb Hpriv Hmtip Hw2df Hep Hop Hdst Hb.
    unfold redirect, nmNpc in Hb.
    destruct b.
    - (* redirection *)
      let a := rule_body "wbNmZ"%string in
      eassert (Hsem: SemAction o (a type) _ _ WO).
      { kread. kassert reflexivity.
        kcall rfv. kcall e2weltv. kstep. kstep. kcall eev.
        kassert ltac:(apply evalEq_true; exact Hep).
        kassert ltac:(apply evalEq_true; exact Hop).
        kstep. kassert ltac:(apply evalEq_true; exact Hdst).
        kcall (WO). ksteps. kif Hb.
        - kcall (WO). kcall (WO). kstep.
        - kstep. }
      kstep_of Hsem "wbNmZ"%string.
      Unshelve. all: kside.
    - (* pas de redirection *)
      let a := rule_body "wbNmZ"%string in
      eassert (Hsem: SemAction o (a type) _ _ WO).
      { kread. kassert reflexivity.
        kcall rfv. kcall e2weltv. kstep. kstep. kcall eev.
        kassert ltac:(apply evalEq_true; exact Hep).
        kassert ltac:(apply evalEq_true; exact Hop).
        kstep. kassert ltac:(apply evalEq_true; exact Hdst).
        kcall (WO). ksteps. kif Hb.
        - kstep.
        - kstep. }
      kstep_of Hsem "wbNmZ"%string.
      Unshelve. all: kside.
  Qed.
End Pipe.
