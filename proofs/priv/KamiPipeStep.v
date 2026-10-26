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
    | _ => fail 95 "mkeys:" m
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
    | |- ?G => fail 91 "mdisj:" G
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
  (* Marqueur : la valeur de retour choisie pour un appel externe (le module n'a pas la méthode). *)
  Definition extRet (m: string) {k} (v: type k) := True.
  (* déroulement d'un corps d'action : lectures par les hypothèses [find], appels avec retour existentiel (fixé ensuite
     par le corps de la méthode) ou par le marqueur [extRet], gardes et branches par calcul ou par une hypothèse
     [evalExpr _ = true/false] (à conversion près) *)
  Ltac kread := eapply SemReadReg; [eassumption|].
  Ltac kcall_ext :=
    lazymatch goal with
    | Hext: extRet ?nm ?v |- SemAction _ (MCall ?m _ _ _) _ _ _ =>
      let m2 := eval vm_compute in m in
      tryif constr_eq m2 nm then (eapply SemMCall with (mret := v); [shelve | reflexivity |]) else fail
    end.
  Ltac kstep :=
    cbv beta;
    lazymatch goal with
    | |- SemAction _ (ReadReg _ _ _) _ _ _ => kread
    | |- SemAction _ (Let_ _ _) _ _ _ => eapply SemLet
    | |- SemAction _ (WriteReg _ _ _) _ _ _ => eapply SemWriteReg; [shelve | reflexivity |]
    | |- SemAction _ (Return _) _ _ _ => eapply SemReturn; reflexivity
    | |- SemAction _ (Displ _ _) _ _ _ => eapply SemDispl
    | |- SemAction _ (MCall _ _ _ _) _ _ _ => first [kcall_ext | eapply SemMCall; [shelve | reflexivity |]]
    | |- SemAction _ (Assert_ ?p _) _ _ _ =>
      eapply SemAssertTrue; [first [reflexivity | match goal with H: evalExpr _ = true |- _ => exact H end
                                    | fail 96 "assert non dechargee:" p] |]
    | |- SemAction _ (IfElse _ _ _ _) _ _ _ =>
      first [ match goal with H: evalExpr _ = true |- _ =>
                              eapply SemIfElseTrue; [shelve | shelve | exact H | | | reflexivity | reflexivity] end
            | match goal with H: evalExpr _ = false |- _ =>
                              eapply SemIfElseFalse; [shelve | shelve | exact H | | | reflexivity | reflexivity] end
            | eapply SemIfElseTrue; [shelve | shelve | reflexivity | | | reflexivity | reflexivity]
            | eapply SemIfElseFalse; [shelve | shelve | reflexivity | | | reflexivity | reflexivity] ]
    | |- SemAction _ _ _ _ _ => progress unfold ProcThreeStage.commitPcP, ProcThreeStage.commitPc
    end.
  Ltac ksteps := repeat kstep.
  (* corps d'une méthode : [projT2 (attrType f) type argV] -> l'action *)
  Ltac kbody :=
    cbn [projT2 attrType]; cbv beta;
    unfold PrimFifo.fifoEnq, PrimFifo.fifoDeq, PrimFifo.fifoIsFull, PrimFifo.fifoClear,
      PrimBram.bramPutRq, PrimBram.bramGetRs, NativeFifo.nativeEnq, NativeFifo.nativeDeq;
    cbv beta; ksteps;
    lazymatch goal with |- SemAction _ ?a _ _ _ => fail 89 "kbody reste:" a | _ => idtac end.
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
    | _ => fail 94 "kserve:" cs
    end.
  Ltac kstep_of Hsem nm :=
    mflat_in Hsem;
    lazymatch type of Hsem with
    | SemAction _ _ _ ?cs _ =>
      do 2 eexists; split;
      [ eapply step_of_chain;
        [ kserve Hsem cs nm
        | mproj; lazymatch goal with |- M.KeysSubset ?m ?kc => let k := mkeys m in unify kc k; mkeysubset | |- ?G => fail 93 "kc:" G end
        | mproj; lazymatch goal with |- M.KeysSupset ?m ?kd => let k := mkeys m in unify kd k; mkeysupset | |- ?G => fail 92 "kd:" G end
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
        | _ => fail 90 "rule_body:" nm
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
  Local Notation d2eAddr := (@d2eAddrI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eEpoch := (@d2eEpochI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eCurPc := (@d2eCurPcI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eNextPc := (@d2eNextPcI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eRawInst := (@d2eRawInstI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eVal1 := (@d2eVal1I nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eVal2 := (@d2eVal2I nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation rfK := (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)).
  Local Notation sbK := (SyntaxKind (Vector Bool rv32RfIdx)).
  Local Notation pcK := (SyntaxKind (Pc nwidth)).

  Local Notation dec := (IsaRv32.rv32Dec nwidth).
  Local Notation instK := (SyntaxKind (Data rv32InstBytes)).
  Local Notation idxK := (SyntaxKind (Bit rv32RfIdx)).
  Local Notation dataK := (SyntaxKind (Data rv32DataBytes)).
  Local Notation rqK := (NativeFifo.listEltK (Struct (MemAsync.RqFromProc nwidth rv32DataBytes)) type).
  Local Notation rsK := (NativeFifo.listEltK (Struct (MemAsync.RsToProc rv32DataBytes)) type).
  Local Notation rqT := (fullType type (SyntaxKind (Struct (MemAsync.RqFromProc nwidth rv32DataBytes)))).
  Local Notation rsT := (fullType type (SyntaxKind (Struct (MemAsync.RsToProc rv32DataBytes)))).
  Local Notation VB := (Var type (SyntaxKind Bool)).
  Local Notation VP := (Var type pcK).

  (** Le prochain pc décidé par l'étage d'écriture : [npc] de [commitPcP] (pour [Nm] : selon [privIs]/[privNpc] ;
      pour une faute : [faultNpc]) et de [commitPc] ([getNextPc]). *)
  Definition npcOf (isPv: bool) (npcPv: fullType type pcK) (rfv: fullType type rfK) (ppcv: fullType type pcK)
             (rawInstv: fullType type instK) : fullType type pcK :=
    evalExpr (ITE (VB isPv) (VP npcPv) (@getNextPc _ _ _ _ exec type rfv ppcv rawInstv)).
  Definition nmNpc (rfv: fullType type rfK) (privv: fullType type (SyntaxKind rv32PrivK)) (mtipv: bool)
             (d2ev: fullType type (SyntaxKind d2eEltK)) : fullType type pcK :=
    npcOf (evalExpr (@privIs _ _ _ _ exec type privv mtipv (evalExpr (d2eVal1 d2ev)) (evalExpr (d2eVal2 d2ev))
                              (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eRawInst d2ev))))
          (evalExpr (@privNpc _ _ _ _ exec type privv mtipv (evalExpr (d2eVal1 d2ev)) (evalExpr (d2eVal2 d2ev))
                               (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eRawInst d2ev))))
          rfv (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eRawInst d2ev)).
  Definition faultNpcOf (privv: fullType type (SyntaxKind rv32PrivK)) (rfv: fullType type rfK)
             (ppcv: fullType type pcK) (rawInstv: fullType type instK) : fullType type pcK :=
    npcOf (evalExpr ($$true)%kami_expr) (evalExpr (@faultNpc _ _ _ _ exec type privv)) rfv ppcv rawInstv.
  Definition plainNpc (rfv: fullType type rfK) (ppcv: fullType type pcK) (rawInstv: fullType type instK)
    : fullType type pcK := evalExpr (@getNextPc _ _ _ _ exec type rfv ppcv rawInstv).
  (** Le drapeau du tableau de bord à l'indice [i]. *)
  Definition sbAt (sbv: fullType type sbK) (i: fullType type idxK) : bool := evalExpr (#sbv@[#i])%kami_expr.

  (** La forme commune des conclusions. *)
  Definition fires (o: RegsT) (r: string) := exists u l, Step p4mm o u l /\ annot l = Some (Some r).

  Ltac kfires o nm :=
    let a := rule_body nm in
    eassert (Hsem: SemAction o (a type) _ _ WO) by ksteps;
    kstep_of Hsem nm.

  (** ** L'étage d'écriture *)

  (** [wbNmZ] : instruction [Nm] de destination [x0]. *)
  Lemma wbNmZ_fires (o: RegsT) (rfv: fullType type rfK) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (d2ev: fullType type (SyntaxKind d2eEltK))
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
    d2ev = evalExpr (e2wDecInst e2weltv) ->
    evalExpr (#(evalExpr (d2eEpoch d2ev)) == VB eev)%kami_expr = true ->
    evalExpr (d2eOpType d2ev == $$opNm)%kami_expr = true ->
    evalExpr (#(evalExpr (d2eDst d2ev)) == $0)%kami_expr = true ->
    evalExpr (VP (nmNpc rfv privv mtipv d2ev) != VP (evalExpr (d2eNextPc d2ev)))%kami_expr = b ->
    fires o "wbNmZ".
  Proof.
    intros Hstall Hrf He2wf He2we Heev Hsb Hpriv Hmtip Hw2df Hd2e Hep Hop Hdst Hb; subst d2ev.
    unfold nmNpc, npcOf in Hb. unfold fires.
    destruct b; kfires o "wbNmZ"%string. Unshelve. all: kside.
  Qed.

  (** [wbNm] : instruction [Nm] de destination non nulle. *)
  Lemma wbNm_fires (o: RegsT) (rfv: fullType type rfK) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (d2ev: fullType type (SyntaxKind d2eEltK))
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
    d2ev = evalExpr (e2wDecInst e2weltv) ->
    evalExpr (#(evalExpr (d2eEpoch d2ev)) == VB eev)%kami_expr = true ->
    evalExpr (d2eOpType d2ev == $$opNm)%kami_expr = true ->
    evalExpr (#(evalExpr (d2eDst d2ev)) != $0)%kami_expr = true ->
    evalExpr (VP (nmNpc rfv privv mtipv d2ev) != VP (evalExpr (d2eNextPc d2ev)))%kami_expr = b ->
    fires o "wbNm".
  Proof.
    intros Hstall Hrf He2wf He2we Heev Hsb Hpriv Hmtip Hw2df Hd2e Hep Hop Hdst Hb; subst d2ev.
    unfold nmNpc, npcOf in Hb. unfold fires.
    destruct b; kfires o "wbNm"%string. Unshelve. all: kside.
  Qed.

  (** [wrongEpoch] : instruction d'époque périmée, écartée. *)
  Lemma wrongEpoch_fires (o: RegsT) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (d2ev: fullType type (SyntaxKind d2eEltK)) (eev: bool) (sbv: fullType type sbK) (b: bool) :
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.e2w"%string o = Some (existT _ (SyntaxKind e2wEltK) e2weltv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "sbFlags"%string o = Some (existT _ sbK sbv) ->
    d2ev = evalExpr (e2wDecInst e2weltv) ->
    evalExpr (#(evalExpr (d2eEpoch d2ev)) != VB eev)%kami_expr = true ->
    evalExpr (d2eOpType d2ev == $$opLd || d2eOpType d2ev == $$opNm)%kami_expr = b ->
    fires o "wrongEpoch".
  Proof.
    intros Hstall He2wf He2we Heev Hsb Hd2e Hep Hb; subst d2ev. unfold fires.
    destruct b; kfires o "wrongEpoch"%string. Unshelve. all: kside.
  Qed.

  (** [reqLd] : requête de chargement (pas de faute PMP). *)
  Lemma reqLd_fires (o: RegsT) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (d2ev: fullType type (SyntaxKind d2eEltK)) (eev: bool)
        (privv: fullType type (SyntaxKind rv32PrivK)) (rqs: fullType type rqK) :
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.e2w"%string o = Some (existT _ (SyntaxKind e2wEltK) e2weltv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "priv"%string o = Some (existT _ (SyntaxKind rv32PrivK) privv) ->
    M.find "elt.rqFromProc"%string o = Some (existT _ rqK rqs) ->
    d2ev = evalExpr (e2wDecInst e2weltv) ->
    evalExpr (#(evalExpr (d2eEpoch d2ev)) == VB eev)%kami_expr = true ->
    evalExpr (d2eOpType d2ev == $$opLd)%kami_expr = true ->
    evalExpr (!(@memFault _ _ _ _ exec type privv (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eAddr d2ev))
                          (evalExpr (d2eRawInst d2ev))))%kami_expr = true ->
    fires o "reqLd".
  Proof.
    intros Hstall He2wf He2we Heev Hpriv Hrq Hd2e Hep Hop Hf; subst d2ev. unfold fires.
    kfires o "reqLd"%string. Unshelve. all: kside.
  Qed.

  (** [reqSt] : requête de rangement (pas de faute PMP). *)
  Lemma reqSt_fires (o: RegsT) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (d2ev: fullType type (SyntaxKind d2eEltK)) (eev: bool)
        (privv: fullType type (SyntaxKind rv32PrivK)) (rqs: fullType type rqK) :
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.e2w"%string o = Some (existT _ (SyntaxKind e2wEltK) e2weltv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "priv"%string o = Some (existT _ (SyntaxKind rv32PrivK) privv) ->
    M.find "elt.rqFromProc"%string o = Some (existT _ rqK rqs) ->
    d2ev = evalExpr (e2wDecInst e2weltv) ->
    evalExpr (#(evalExpr (d2eEpoch d2ev)) == VB eev)%kami_expr = true ->
    evalExpr (d2eOpType d2ev == $$opSt)%kami_expr = true ->
    evalExpr (!(@memFault _ _ _ _ exec type privv (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eAddr d2ev))
                          (evalExpr (d2eRawInst d2ev))))%kami_expr = true ->
    fires o "reqSt".
  Proof.
    intros Hstall He2wf He2we Heev Hpriv Hrq Hd2e Hep Hop Hf; subst d2ev. unfold fires.
    kfires o "reqSt"%string. Unshelve. all: kside.
  Qed.

  (** [reqLdF] : chargement refusé par la PMP (trap). *)
  Lemma reqLdF_fires (o: RegsT) (rfv: fullType type rfK) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (d2ev: fullType type (SyntaxKind d2eEltK)) (eev: bool) (sbv: fullType type sbK)
        (privv: fullType type (SyntaxKind rv32PrivK)) (b: bool) :
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.e2w"%string o = Some (existT _ (SyntaxKind e2wEltK) e2weltv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "sbFlags"%string o = Some (existT _ sbK sbv) ->
    M.find "priv"%string o = Some (existT _ (SyntaxKind rv32PrivK) privv) ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    d2ev = evalExpr (e2wDecInst e2weltv) ->
    evalExpr (#(evalExpr (d2eEpoch d2ev)) == VB eev)%kami_expr = true ->
    evalExpr (d2eOpType d2ev == $$opLd)%kami_expr = true ->
    evalExpr (@memFault _ _ _ _ exec type privv (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eAddr d2ev))
                        (evalExpr (d2eRawInst d2ev))) = true ->
    evalExpr (VP (faultNpcOf privv rfv (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eRawInst d2ev)))
              != VP (evalExpr (d2eNextPc d2ev)))%kami_expr = b ->
    fires o "reqLdF".
  Proof.
    intros Hstall Hrf He2wf He2we Heev Hsb Hpriv Hw2df Hd2e Hep Hop Hf Hb; subst d2ev.
    unfold faultNpcOf, npcOf in Hb. unfold fires.
    destruct b; kfires o "reqLdF"%string. Unshelve. all: kside.
  Qed.

  (** [reqStF] : rangement refusé par la PMP (trap). *)
  Lemma reqStF_fires (o: RegsT) (rfv: fullType type rfK) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (d2ev: fullType type (SyntaxKind d2eEltK)) (eev: bool) (sbv: fullType type sbK)
        (privv: fullType type (SyntaxKind rv32PrivK)) (b: bool) :
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.e2w"%string o = Some (existT _ (SyntaxKind e2wEltK) e2weltv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "sbFlags"%string o = Some (existT _ sbK sbv) ->
    M.find "priv"%string o = Some (existT _ (SyntaxKind rv32PrivK) privv) ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    d2ev = evalExpr (e2wDecInst e2weltv) ->
    evalExpr (#(evalExpr (d2eEpoch d2ev)) == VB eev)%kami_expr = true ->
    evalExpr (d2eOpType d2ev == $$opSt)%kami_expr = true ->
    evalExpr (@memFault _ _ _ _ exec type privv (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eAddr d2ev))
                        (evalExpr (d2eRawInst d2ev))) = true ->
    evalExpr (VP (faultNpcOf privv rfv (evalExpr (d2eCurPc d2ev)) (evalExpr (d2eRawInst d2ev)))
              != VP (evalExpr (d2eNextPc d2ev)))%kami_expr = b ->
    fires o "reqStF".
  Proof.
    intros Hstall Hrf He2wf He2we Heev Hsb Hpriv Hw2df Hd2e Hep Hop Hf Hb; subst d2ev.
    unfold faultNpcOf, npcOf in Hb. unfold fires.
    destruct b; kfires o "reqStF"%string. Unshelve. all: kside.
  Qed.

  (** [repLd] : réponse d'un chargement, destination non nulle. *)
  Lemma repLd_fires (o: RegsT) (rfv: fullType type rfK) (stv: fullType type (SyntaxKind d2eEltK))
        (sbv: fullType type sbK) (eev: bool) (r: rsT) (rs: fullType type rsK) (b: bool) :
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "stalled"%string o = Some (existT _ (SyntaxKind d2eEltK) stv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "sbFlags"%string o = Some (existT _ sbK sbv) ->
    M.find "elt.rsToProc"%string o = Some (existT _ rsK (r :: rs)) ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    evalExpr (d2eOpType stv == $$opLd)%kami_expr = true ->
    evalExpr (#(evalExpr (d2eDst stv)) != $0)%kami_expr = true ->
    evalExpr (VP (plainNpc rfv (evalExpr (d2eCurPc stv)) (evalExpr (d2eRawInst stv)))
              != VP (evalExpr (d2eNextPc stv)))%kami_expr = b ->
    fires o "repLd".
  Proof.
    intros Hstall Hrf Hst Heev Hsb Hrs Hw2df Hop Hdst Hb. unfold plainNpc in Hb. unfold fires.
    destruct b; kfires o "repLd"%string. Unshelve. all: kside.
  Qed.

  (** [repLdZ] : réponse d'un chargement vers [x0]. *)
  Lemma repLdZ_fires (o: RegsT) (rfv: fullType type rfK) (stv: fullType type (SyntaxKind d2eEltK))
        (sbv: fullType type sbK) (eev: bool) (r: rsT) (rs: fullType type rsK) (b: bool) :
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "stalled"%string o = Some (existT _ (SyntaxKind d2eEltK) stv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "sbFlags"%string o = Some (existT _ sbK sbv) ->
    M.find "elt.rsToProc"%string o = Some (existT _ rsK (r :: rs)) ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    evalExpr (d2eOpType stv == $$opLd)%kami_expr = true ->
    evalExpr (#(evalExpr (d2eDst stv)) == $0)%kami_expr = true ->
    evalExpr (VP (plainNpc rfv (evalExpr (d2eCurPc stv)) (evalExpr (d2eRawInst stv)))
              != VP (evalExpr (d2eNextPc stv)))%kami_expr = b ->
    fires o "repLdZ".
  Proof.
    intros Hstall Hrf Hst Heev Hsb Hrs Hw2df Hop Hdst Hb. unfold plainNpc in Hb. unfold fires.
    destruct b; kfires o "repLdZ"%string. Unshelve. all: kside.
  Qed.

  (** [repSt] : réponse d'un rangement. *)
  Lemma repSt_fires (o: RegsT) (rfv: fullType type rfK) (stv: fullType type (SyntaxKind d2eEltK))
        (eev: bool) (r: rsT) (rs: fullType type rsK) (b: bool) :
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "stalled"%string o = Some (existT _ (SyntaxKind d2eEltK) stv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "elt.rsToProc"%string o = Some (existT _ rsK (r :: rs)) ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    evalExpr (d2eOpType stv == $$opSt)%kami_expr = true ->
    evalExpr (VP (plainNpc rfv (evalExpr (d2eCurPc stv)) (evalExpr (d2eRawInst stv)))
              != VP (evalExpr (d2eNextPc stv)))%kami_expr = b ->
    fires o "repSt".
  Proof.
    intros Hstall Hrf Hst Heev Hrs Hw2df Hop Hb. unfold plainNpc in Hb. unfold fires.
    destruct b; kfires o "repSt"%string. Unshelve. all: kside.
  Qed.

  (** ** L'étage d'exécution *)

  (** [execNm] : exécution d'une instruction [Nm]. *)
  Lemma execNm_fires (o: RegsT) (rfv: fullType type rfK) (d2ev: fullType type (SyntaxKind d2eEltK)) :
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "full.d2e"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.d2e"%string o = Some (existT _ (SyntaxKind d2eEltK) d2ev) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    evalExpr (d2eOpType d2ev == $$opNm)%kami_expr = true ->
    fires o "execNm".
  Proof.
    intros Hrf Hd2ef Hd2e He2wf Hop. unfold fires.
    kfires o "execNm"%string. Unshelve. all: kside.
  Qed.

  (** [execBypass] : passage d'une instruction mémoire. *)
  Lemma execBypass_fires (o: RegsT) (rfv: fullType type rfK) (d2ev: fullType type (SyntaxKind d2eEltK)) :
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "full.d2e"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.d2e"%string o = Some (existT _ (SyntaxKind d2eEltK) d2ev) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    evalExpr (d2eOpType d2ev != $$opNm)%kami_expr = true ->
    fires o "execBypass".
  Proof.
    intros Hrf Hd2ef Hd2e He2wf Hop. unfold fires.
    kfires o "execBypass"%string. Unshelve. all: kside.
  Qed.
End Pipe.
