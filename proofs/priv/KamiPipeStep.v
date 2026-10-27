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
  Local Notation ofsK := (SyntaxKind (Bit niaddr)).
  Local Notation pgmK := (SyntaxKind (Vector (Data rv32InstBytes) niaddr)).
  Local Notation rvK := (PrimBram.bramReadValK (Data rv32InstBytes) type).
  Local Notation btbTK := (SyntaxKind (Vector (Bit nwidth) 3)).
  Local Notation btbGK := (SyntaxKind (Vector (Bit (nwidth - 3)) 3)).
  Local Notation btbVK := (SyntaxKind (Vector Bool 3)).
  Local Notation f2dK := (SyntaxKind (Struct (@f2dEltI nwidth rv32InstBytes))).
  Local Notation w2dK := (SyntaxKind (ProcThreeStage.w2dElt nwidth)).
  Local Notation memK := (SyntaxKind (Vector (Bit BitsPerByte) (Z.to_nat memSizeLg))).
  Local Notation f2dRawInst := (@f2dRawInstI nwidth rv32InstBytes type).
  Local Notation f2dCurPc := (@f2dCurPcI nwidth rv32InstBytes type).
  Local Notation f2dNextPc := (@f2dNextPcI nwidth rv32InstBytes type).
  Local Notation f2dEpoch := (@f2dEpochI nwidth rv32InstBytes type).
  Local Notation VO := (Var type ofsK).
  Local Notation V3 := (Var type (SyntaxKind (Bit 3))).
  Local Notation VT := (Var type (SyntaxKind (Bit (nwidth - 3)))).
  Local Notation V2 := (Var type (SyntaxKind (Bit 2))).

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


  (** ** Lemmes de tir étendus : la vue de l'état courant et la post-condition sur l'état suivant

      La mesure de progrès (T14.4, [KamiPipeProg]) lit treize valeurs : phase, longueurs des deux files mémoire,
      drapeaux des quatre FIFO d'étage, époque des éléments d2e/e2w et époque d'exécution, lecture du cache en attente,
      drapeau [pcUpdated]. [View] les lit dans l'état courant ; [Post] les donne dans l'état suivant ; [firesE] est
      [fires] avec cette post-condition, prouvée en réduisant [M.find] dans la carte des mises à jour construite. *)
  Definition isSomeR (v: fullType type rvK) : bool := match v with Some _ => true | None => false end.

  Definition View (o: RegsT) (pinit: bool) (inq: fullType type rqK) (outq: fullType type rsK) (w2df e2wf: bool)
             (e2w: fullType type (SyntaxKind e2wEltK)) (d2ef: bool) (d2e: fullType type (SyntaxKind d2eEltK))
             (f2df eev: bool) (rv: fullType type rvK) (pcu: bool) : Prop :=
    M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) pinit) /\
    M.find "elt.rqFromProc"%string o = Some (existT _ rqK inq) /\
    M.find "elt.rsToProc"%string o = Some (existT _ rsK outq) /\
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) w2df) /\
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) e2wf) /\
    M.find "elt.e2w"%string o = Some (existT _ (SyntaxKind e2wEltK) e2w) /\
    M.find "full.d2e"%string o = Some (existT _ (SyntaxKind Bool) d2ef) /\
    M.find "elt.d2e"%string o = Some (existT _ (SyntaxKind d2eEltK) d2e) /\
    M.find "full.f2d"%string o = Some (existT _ (SyntaxKind Bool) f2df) /\
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) /\
    M.find "readVal.pgm"%string o = Some (existT _ rvK rv) /\
    M.find "pcUpdated"%string o = Some (existT _ (SyntaxKind Bool) pcu).

  Definition Post (o': RegsT) (pinit: bool) (inqN outqN: nat) (w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu: bool) : Prop :=
    M.find "pinit"%string o' = Some (existT _ (SyntaxKind Bool) pinit) /\
    (exists l, M.find "elt.rqFromProc"%string o' = Some (existT _ rqK l) /\ length l = inqN) /\
    (exists l, M.find "elt.rsToProc"%string o' = Some (existT _ rsK l) /\ length l = outqN) /\
    M.find "full.w2d"%string o' = Some (existT _ (SyntaxKind Bool) w2df) /\
    M.find "full.e2w"%string o' = Some (existT _ (SyntaxKind Bool) e2wf) /\
    (exists e, M.find "elt.e2w"%string o' = Some (existT _ (SyntaxKind e2wEltK) e) /\
               evalExpr (d2eEpoch (evalExpr (e2wDecInst e))) = e2wEp) /\
    M.find "full.d2e"%string o' = Some (existT _ (SyntaxKind Bool) d2ef) /\
    (exists d, M.find "elt.d2e"%string o' = Some (existT _ (SyntaxKind d2eEltK) d) /\ evalExpr (d2eEpoch d) = d2eEp) /\
    M.find "full.f2d"%string o' = Some (existT _ (SyntaxKind Bool) f2df) /\
    M.find "eEpoch"%string o' = Some (existT _ (SyntaxKind Bool) eev) /\
    (exists v, M.find "readVal.pgm"%string o' = Some (existT _ rvK v) /\ isSomeR v = rvS) /\
    M.find "pcUpdated"%string o' = Some (existT _ (SyntaxKind Bool) pcu).

  Definition firesE (o: RegsT) (r: string) (P: RegsT -> Prop) :=
    exists u l, Step p4mm o u l /\ annot l = Some (Some r) /\ P (M.union u o).

  Lemma firesE_fires: forall o r P, firesE o r P -> fires o r.
  Proof. intros o r P (u & l & Hs & Ha & _); exists u, l; auto. Qed.

  Local Notation e2wEp e := (evalExpr (d2eEpoch (evalExpr (e2wDecInst e)))).
  Local Notation d2eEp d := (evalExpr (d2eEpoch d)).

  (* clés préfixées ("elt.rqFromProc" écrit [withPrefix …] dans les méthodes) *)
  Ltac kkeys :=
    repeat match goal with
           | |- context [withPrefix ?a ?b] => let s := eval cbv in (withPrefix a b) in change (withPrefix a b) with s
           end.
  Ltac kfind_red :=
    kkeys;
    repeat first [rewrite M.find_union | rewrite M.find_add_1 | rewrite M.find_add_2 by discriminate | rewrite M.find_empty].
  Ltac kpost_one :=
    first [ eexists; split; [kfind_red; first [eassumption | reflexivity]
                            | repeat match goal with |- context [evalExpr (Var type ?k ?v)] => change (evalExpr (Var type k v)) with v end;
                              try unfold NativeFifo.listEnq, NativeFifo.listDeq; try rewrite app_length; reflexivity]
          | kfind_red; first [eassumption | reflexivity]
          | lazymatch goal with |- ?G => fail 97 "kpost:" G end ].
  Ltac kpost HV :=
    unfold Post; destruct HV as (?V1 & ?V2 & ?V3 & ?V4 & ?V5 & ?V6 & ?V7 & ?V8 & ?V9 & ?V10 & ?V11 & ?V12);
    repeat match goal with |- _ /\ _ => split end; kpost_one.
  Ltac kstep_ofE Hsem nm HV :=
    mflat_in Hsem;
    lazymatch type of Hsem with
    | SemAction _ _ _ ?cs _ =>
      do 2 eexists; split;
      [ eapply step_of_chain;
        [ kserve Hsem cs nm
        | mproj; lazymatch goal with |- M.KeysSubset ?m ?kc => let k := mkeys m in unify kc k; mkeysubset | |- ?G => fail 93 "kc:" G end
        | mproj; lazymatch goal with |- M.KeysSupset ?m ?kd => let k := mkeys m in unify kd k; mkeysupset | |- ?G => fail 92 "kd:" G end
        | vm_compute; reflexivity ]
      | split; [reflexivity | kpost HV] ]
    end.
  Ltac kfiresE o nm HV :=
    let a := rule_body nm in
    eassert (Hsem: SemAction o (a type) _ _ WO) by ksteps;
    kstep_ofE Hsem nm HV.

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
  Lemma wrongEpoch_firesE (o: RegsT) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (d2ev: fullType type (SyntaxKind d2eEltK)) (eev: bool) (sbv: fullType type sbK) (b: bool)
        pinitv inqv outqv w2dfv d2efv d2ev0 f2dfv rvv pcuv :
    View o pinitv inqv outqv w2dfv true e2weltv d2efv d2ev0 f2dfv eev rvv pcuv ->
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.e2w"%string o = Some (existT _ (SyntaxKind e2wEltK) e2weltv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "sbFlags"%string o = Some (existT _ sbK sbv) ->
    d2ev = evalExpr (e2wDecInst e2weltv) ->
    evalExpr (#(evalExpr (d2eEpoch d2ev)) != VB eev)%kami_expr = true ->
    evalExpr (d2eOpType d2ev == $$opLd || d2eOpType d2ev == $$opNm)%kami_expr = b ->
    firesE o "wrongEpoch" (fun o' => Post o' pinitv (length inqv) (length outqv) w2dfv false (e2wEp e2weltv) d2efv (d2eEp d2ev0) f2dfv eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hstall He2wf He2we Heev Hsb Hd2e Hep Hb; subst d2ev. unfold firesE.
    destruct b; kfiresE o "wrongEpoch"%string HV. Unshelve. all: kside.
  Qed.

  (** [reqLd] : requête de chargement (pas de faute PMP). *)
  Lemma reqLd_firesE (o: RegsT) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (d2ev: fullType type (SyntaxKind d2eEltK)) (eev: bool)
        (privv: fullType type (SyntaxKind rv32PrivK)) (rqs: fullType type rqK)
        pinitv outqv w2dfv d2efv d2ev0 f2dfv rvv pcuv :
    View o pinitv rqs outqv w2dfv true e2weltv d2efv d2ev0 f2dfv eev rvv pcuv ->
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
    firesE o "reqLd" (fun o' => Post o' pinitv (length rqs + 1) (length outqv) w2dfv false (e2wEp e2weltv) d2efv (d2eEp d2ev0) f2dfv eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hstall He2wf He2we Heev Hpriv Hrq Hd2e Hep Hop Hf; subst d2ev. unfold firesE.
    kfiresE o "reqLd"%string HV. Unshelve. all: kside.
  Qed.

  (** [reqSt] : requête de rangement (pas de faute PMP). *)
  Lemma reqSt_firesE (o: RegsT) (e2weltv: fullType type (SyntaxKind e2wEltK))
        (d2ev: fullType type (SyntaxKind d2eEltK)) (eev: bool)
        (privv: fullType type (SyntaxKind rv32PrivK)) (rqs: fullType type rqK)
        pinitv outqv w2dfv d2efv d2ev0 f2dfv rvv pcuv :
    View o pinitv rqs outqv w2dfv true e2weltv d2efv d2ev0 f2dfv eev rvv pcuv ->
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
    firesE o "reqSt" (fun o' => Post o' pinitv (length rqs + 1) (length outqv) w2dfv false (e2wEp e2weltv) d2efv (d2eEp d2ev0) f2dfv eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hstall He2wf He2we Heev Hpriv Hrq Hd2e Hep Hop Hf; subst d2ev. unfold firesE.
    kfiresE o "reqSt"%string HV. Unshelve. all: kside.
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
  Lemma repLd_firesE (o: RegsT) (rfv: fullType type rfK) (stv: fullType type (SyntaxKind d2eEltK))
        (sbv: fullType type sbK) (eev: bool) (r: rsT) (rs: fullType type rsK) (b: bool)
        pinitv inqv e2wfv e2wv d2efv d2ev0 f2dfv rvv pcuv :
    View o pinitv inqv (r :: rs) false e2wfv e2wv d2efv d2ev0 f2dfv eev rvv pcuv ->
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
    firesE o "repLd" (fun o' => Post o' pinitv (length inqv) (length rs) b e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev0) f2dfv (if b then negb eev else eev) (isSomeR rvv) pcuv).
  Proof.
    intros HV Hstall Hrf Hst Heev Hsb Hrs Hw2df Hop Hdst Hb. unfold plainNpc in Hb. unfold firesE.
    destruct b; kfiresE o "repLd"%string HV. Unshelve. all: kside.
  Qed.

  (** [repLdZ] : réponse d'un chargement vers [x0]. *)
  Lemma repLdZ_firesE (o: RegsT) (rfv: fullType type rfK) (stv: fullType type (SyntaxKind d2eEltK))
        (sbv: fullType type sbK) (eev: bool) (r: rsT) (rs: fullType type rsK) (b: bool)
        pinitv inqv e2wfv e2wv d2efv d2ev0 f2dfv rvv pcuv :
    View o pinitv inqv (r :: rs) false e2wfv e2wv d2efv d2ev0 f2dfv eev rvv pcuv ->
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
    firesE o "repLdZ" (fun o' => Post o' pinitv (length inqv) (length rs) b e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev0) f2dfv (if b then negb eev else eev) (isSomeR rvv) pcuv).
  Proof.
    intros HV Hstall Hrf Hst Heev Hsb Hrs Hw2df Hop Hdst Hb. unfold plainNpc in Hb. unfold firesE.
    destruct b; kfiresE o "repLdZ"%string HV. Unshelve. all: kside.
  Qed.

  (** [repSt] : réponse d'un rangement. *)
  Lemma repSt_firesE (o: RegsT) (rfv: fullType type rfK) (stv: fullType type (SyntaxKind d2eEltK))
        (eev: bool) (r: rsT) (rs: fullType type rsK) (b: bool)
        pinitv inqv e2wfv e2wv d2efv d2ev0 f2dfv rvv pcuv :
    View o pinitv inqv (r :: rs) false e2wfv e2wv d2efv d2ev0 f2dfv eev rvv pcuv ->
    M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "stalled"%string o = Some (existT _ (SyntaxKind d2eEltK) stv) ->
    M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) eev) ->
    M.find "elt.rsToProc"%string o = Some (existT _ rsK (r :: rs)) ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    evalExpr (d2eOpType stv == $$opSt)%kami_expr = true ->
    evalExpr (VP (plainNpc rfv (evalExpr (d2eCurPc stv)) (evalExpr (d2eRawInst stv)))
              != VP (evalExpr (d2eNextPc stv)))%kami_expr = b ->
    firesE o "repSt" (fun o' => Post o' pinitv (length inqv) (length rs) b e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev0) f2dfv (if b then negb eev else eev) (isSomeR rvv) pcuv).
  Proof.
    intros HV Hstall Hrf Hst Heev Hrs Hw2df Hop Hb. unfold plainNpc in Hb. unfold firesE.
    destruct b; kfiresE o "repSt"%string HV. Unshelve. all: kside.
  Qed.

  (** ** L'étage d'exécution *)

  (** [execNm] : exécution d'une instruction [Nm]. *)
  Lemma execNm_firesE (o: RegsT) (rfv: fullType type rfK) (d2ev: fullType type (SyntaxKind d2eEltK))
        pinitv inqv outqv w2dfv e2wv f2dfv eev rvv pcuv :
    View o pinitv inqv outqv w2dfv false e2wv true d2ev f2dfv eev rvv pcuv ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "full.d2e"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.d2e"%string o = Some (existT _ (SyntaxKind d2eEltK) d2ev) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    evalExpr (d2eOpType d2ev == $$opNm)%kami_expr = true ->
    firesE o "execNm" (fun o' => Post o' pinitv (length inqv) (length outqv) w2dfv true (d2eEp d2ev) false (d2eEp d2ev) f2dfv eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hrf Hd2ef Hd2e He2wf Hop. unfold firesE.
    kfiresE o "execNm"%string HV. Unshelve. all: kside.
  Qed.

  (** [execBypass] : passage d'une instruction mémoire. *)
  Lemma execBypass_firesE (o: RegsT) (rfv: fullType type rfK) (d2ev: fullType type (SyntaxKind d2eEltK))
        pinitv inqv outqv w2dfv e2wv f2dfv eev rvv pcuv :
    View o pinitv inqv outqv w2dfv false e2wv true d2ev f2dfv eev rvv pcuv ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "full.d2e"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.d2e"%string o = Some (existT _ (SyntaxKind d2eEltK) d2ev) ->
    M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    evalExpr (d2eOpType d2ev != $$opNm)%kami_expr = true ->
    firesE o "execBypass" (fun o' => Post o' pinitv (length inqv) (length outqv) w2dfv true (d2eEp d2ev) false (d2eEp d2ev) f2dfv eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hrf Hd2ef Hd2e He2wf Hop. unfold firesE.
    kfiresE o "execBypass"%string HV. Unshelve. all: kside.
  Qed.

  (** ** Le fetcher (cache d'instructions BRAM, BTB) *)

  (** Les deux champs d'une redirection [w2d], l'index et l'étiquette BTB d'un pc. *)
  Definition w2dPrev (w: fullType type w2dK) : fullType type pcK :=
    evalExpr (#w!(ProcThreeStage.W2DStr nwidth)@."prevPc")%kami_expr.
  Definition w2dNext (w: fullType type w2dK) : fullType type pcK :=
    evalExpr (#w!(ProcThreeStage.W2DStr nwidth)@."nextPc")%kami_expr.
  Definition btbIdx (pcv: fullType type pcK) : fullType type (SyntaxKind (Bit 3)) :=
    evalExpr (getBTBIndex type pcv).
  Definition btbTag (pcv: fullType type pcK) : fullType type (SyntaxKind (Bit (nwidth - 3))) :=
    evalExpr (getBTBTag type pcv).

  (** [pgmInitRq] : requête de chargement du programme (pas la dernière). *)
  Lemma pgmInitRq_firesE (o: RegsT) (ofsv: fullType type ofsK) (rqs: fullType type rqK)
        outqv w2dfv e2wfv e2wv d2efv d2ev f2dfv eev rvv pcuv :
    View o false rqs outqv w2dfv e2wfv e2wv d2efv d2ev f2dfv eev rvv pcuv ->
    M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "pinitRq"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "pinitRqOfs"%string o = Some (existT _ ofsK ofsv) ->
    M.find "elt.rqFromProc"%string o = Some (existT _ rqK rqs) ->
    evalExpr ((UniBit (Inv _) (VO ofsv)) != $0)%kami_expr = true ->
    firesE o "pgmInitRq" (fun o' => Post o' false (length rqs + 1) (length outqv) w2dfv e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev) f2dfv eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hpinit Hprq Hofs Hrq Hg. unfold firesE.
    kfiresE o "pgmInitRq"%string HV. Unshelve. all: kside.
  Qed.

  (** [pgmInitRqEnd] : dernière requête de chargement. *)
  Lemma pgmInitRqEnd_firesE (o: RegsT) (ofsv: fullType type ofsK) (rqs: fullType type rqK)
        outqv w2dfv e2wfv e2wv d2efv d2ev f2dfv eev rvv pcuv :
    View o false rqs outqv w2dfv e2wfv e2wv d2efv d2ev f2dfv eev rvv pcuv ->
    M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "pinitRq"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "pinitRqOfs"%string o = Some (existT _ ofsK ofsv) ->
    M.find "elt.rqFromProc"%string o = Some (existT _ rqK rqs) ->
    evalExpr ((UniBit (Inv _) (VO ofsv)) == $0)%kami_expr = true ->
    firesE o "pgmInitRqEnd" (fun o' => Post o' false (length rqs + 1) (length outqv) w2dfv e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev) f2dfv eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hpinit Hprq Hofs Hrq Hg. unfold firesE.
    kfiresE o "pgmInitRqEnd"%string HV. Unshelve. all: kside.
  Qed.

  (** [pgmInitRs] : réponse de chargement, écrite dans le BRAM (pas la dernière). *)
  Lemma pgmInitRs_firesE (o: RegsT) (ofsv: fullType type ofsK) (r: rsT) (rs: fullType type rsK)
        (pgmv: fullType type pgmK)
        inqv w2dfv e2wfv e2wv d2efv d2ev f2dfv eev rvv pcuv :
    View o false inqv (r :: rs) w2dfv e2wfv e2wv d2efv d2ev f2dfv eev rvv pcuv ->
    M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "pinitRsOfs"%string o = Some (existT _ ofsK ofsv) ->
    M.find "elt.rsToProc"%string o = Some (existT _ rsK (r :: rs)) ->
    M.find "bram.pgm"%string o = Some (existT _ pgmK pgmv) ->
    evalExpr ((UniBit (Inv _) (VO ofsv)) != $0)%kami_expr = true ->
    firesE o "pgmInitRs" (fun o' => Post o' false (length inqv) (length rs) w2dfv e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev) f2dfv eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hpinit Hofs Hrs Hpgm Hg. unfold firesE.
    kfiresE o "pgmInitRs"%string HV. Unshelve. all: kside.
  Qed.

  (** [pgmInitRsEnd] : dernière réponse, fin du chargement. *)
  Lemma pgmInitRsEnd_firesE (o: RegsT) (ofsv: fullType type ofsK) (r: rsT) (rs: fullType type rsK)
        (pgmv: fullType type pgmK)
        inqv w2dfv e2wfv e2wv d2efv d2ev f2dfv eev rvv pcuv :
    View o false inqv (r :: rs) w2dfv e2wfv e2wv d2efv d2ev f2dfv eev rvv pcuv ->
    M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "pinitRsOfs"%string o = Some (existT _ ofsK ofsv) ->
    M.find "elt.rsToProc"%string o = Some (existT _ rsK (r :: rs)) ->
    M.find "bram.pgm"%string o = Some (existT _ pgmK pgmv) ->
    evalExpr ((UniBit (Inv _) (VO ofsv)) == $0)%kami_expr = true ->
    firesE o "pgmInitRsEnd" (fun o' => Post o' true (length inqv) (length rs) w2dfv e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev) f2dfv eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hpinit Hofs Hrs Hpgm Hg. unfold firesE.
    kfiresE o "pgmInitRsEnd"%string HV. Unshelve. all: kside.
  Qed.

  (** [modifyPc] : redirection du pc (consomme [w2d], vide [f2d], entraîne le BTB). *)
  Lemma modifyPc_firesE (o: RegsT) (w2dv: fullType type w2dK) (fev: bool)
        (tgv: fullType type btbTK) (vlv: fullType type btbVK) (tgsv: fullType type btbGK) (b1 b2: bool)
        inqv outqv e2wfv e2wv d2efv d2ev f2dfv eev rvv pcuv :
    View o true inqv outqv true e2wfv e2wv d2efv d2ev f2dfv eev rvv pcuv ->
    M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.w2d"%string o = Some (existT _ w2dK w2dv) ->
    M.find "fEpoch"%string o = Some (existT _ (SyntaxKind Bool) fev) ->
    M.find "btbTargets"%string o = Some (existT _ btbTK tgv) ->
    M.find "btbValid"%string o = Some (existT _ btbVK vlv) ->
    M.find "btbTags"%string o = Some (existT _ btbGK tgsv) ->
    evalExpr (VP (w2dNext w2dv) != (VP (w2dPrev w2dv) + $1))%kami_expr = b1 ->
    evalExpr (VT (btbTag (w2dPrev w2dv)) == #tgsv@[V3 (btbIdx (w2dPrev w2dv))])%kami_expr = b2 ->
    firesE o "modifyPc" (fun o' => Post o' true (length inqv) (length outqv) false e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev) false eev (isSomeR rvv) true).
  Proof.
    intros HV Hpinit Hw2df Hw2d Hfe Htg Hvl Htgs Hb1 Hb2.
    unfold w2dNext, w2dPrev, btbTag, btbIdx in *. unfold firesE.
    destruct b1; [|destruct b2]; kfiresE o "modifyPc"%string HV. Unshelve. all: kside.
  Qed.

  (** [instFetchRq] : requête de lecture d'instruction au BRAM. *)
  Lemma instFetchRq_firesE (o: RegsT) (pcv: fullType type pcK) (fev: bool) (pgmv: fullType type pgmK)
        inqv outqv w2dfv e2wfv e2wv d2efv d2ev f2dfv eev pcuv :
    View o true inqv outqv w2dfv e2wfv e2wv d2efv d2ev f2dfv eev None pcuv ->
    M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "pc"%string o = Some (existT _ pcK pcv) ->
    M.find "fEpoch"%string o = Some (existT _ (SyntaxKind Bool) fev) ->
    M.find "bram.pgm"%string o = Some (existT _ pgmK pgmv) ->
    M.find "readVal.pgm"%string o = Some (existT _ rvK None) ->
    firesE o "instFetchRq" (fun o' => Post o' true (length inqv) (length outqv) w2dfv e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev) f2dfv eev true false).
  Proof.
    intros HV Hpinit Hpc Hfe Hpgm Hrv. unfold firesE.
    kfiresE o "instFetchRq"%string HV. Unshelve. all: kside.
  Qed.

  (** [instFetchRs] : réponse du BRAM, prédiction BTB, mise en file [f2d]. *)
  Lemma instFetchRs_firesE (o: RegsT) (pcv: fullType type pcK) (fev: bool) (v: fullType type instK)
        (tgv: fullType type btbTK) (vlv: fullType type btbVK) (tgsv: fullType type btbGK) (b: bool)
        inqv outqv w2dfv e2wfv e2wv d2efv d2ev eev :
    View o true inqv outqv w2dfv e2wfv e2wv d2efv d2ev false eev (Some v) false ->
    M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "pcUpdated"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "readVal.pgm"%string o = Some (existT _ rvK (Some v)) ->
    M.find "pc"%string o = Some (existT _ pcK pcv) ->
    M.find "btbTargets"%string o = Some (existT _ btbTK tgv) ->
    M.find "btbValid"%string o = Some (existT _ btbVK vlv) ->
    M.find "btbTags"%string o = Some (existT _ btbGK tgsv) ->
    M.find "fEpoch"%string o = Some (existT _ (SyntaxKind Bool) fev) ->
    M.find "full.f2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    evalExpr (#vlv@[V3 (btbIdx pcv)] && (VT (btbTag pcv) == #tgsv@[V3 (btbIdx pcv)]))%kami_expr = b ->
    firesE o "instFetchRs" (fun o' => Post o' true (length inqv) (length outqv) w2dfv e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev) true eev false false).
  Proof.
    intros HV Hpinit Hpcu Hrv Hpc Htg Hvl Htgs Hfe Hf2df Hb.
    unfold btbTag, btbIdx in *. unfold firesE.
    destruct b; kfiresE o "instFetchRs"%string HV. Unshelve. all: kside.
  Qed.

  (** [instFetchRsIgnore] : réponse du BRAM écartée après une redirection. *)
  Lemma instFetchRsIgnore_firesE (o: RegsT) (v: fullType type instK)
        inqv outqv w2dfv e2wfv e2wv d2efv d2ev f2dfv eev :
    View o true inqv outqv w2dfv e2wfv e2wv d2efv d2ev f2dfv eev (Some v) true ->
    M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "pcUpdated"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "readVal.pgm"%string o = Some (existT _ rvK (Some v)) ->
    firesE o "instFetchRsIgnore" (fun o' => Post o' true (length inqv) (length outqv) w2dfv e2wfv (e2wEp e2wv) d2efv (d2eEp d2ev) f2dfv eev false false).
  Proof.
    intros HV Hpinit Hpcu Hrv. unfold firesE.
    kfiresE o "instFetchRsIgnore"%string HV. Unshelve. all: kside.
  Qed.

  (** ** Le décodeur *)

  (** [decodeLd] : décodage d'un chargement. *)
  Lemma decodeLd_firesE (o: RegsT) (f2dv: fullType type f2dK) (rawInstv: fullType type instK)
        (rfv: fullType type rfK) (sbv: fullType type sbK)
        pinitv inqv outqv e2wfv e2wv d2ev eev rvv pcuv :
    View o pinitv inqv outqv false e2wfv e2wv false d2ev true eev rvv pcuv ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "full.f2d"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.f2d"%string o = Some (existT _ f2dK f2dv) ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "sbFlags"%string o = Some (existT _ sbK sbv) ->
    M.find "full.d2e"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    rawInstv = evalExpr (f2dRawInst f2dv) ->
    evalExpr (V2 (evalExpr (@getOptype _ _ _ _ dec type rawInstv)) == $$opLd)%kami_expr = true ->
    evalExpr (!(VB (sbAt sbv (evalExpr (@getLdSrc _ _ _ _ dec type rawInstv)))
                || VB (sbAt sbv (evalExpr (@getLdDst _ _ _ _ dec type rawInstv)))))%kami_expr = true ->
    firesE o "decodeLd" (fun o' => Post o' pinitv (length inqv) (length outqv) false e2wfv (e2wEp e2wv) true (evalExpr (f2dEpoch f2dv)) false eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hw2df Hf2df Hf2d Hrf Hsb Hd2ef Hraw Hop Hsbg; subst rawInstv. unfold sbAt in Hsbg. unfold firesE.
    assert (Hw: evalExpr (!(VB false))%kami_expr = true) by reflexivity.
    kfiresE o "decodeLd"%string HV. Unshelve. all: kside.
  Qed.

  (** [decodeSt] : décodage d'un rangement. *)
  Lemma decodeSt_firesE (o: RegsT) (f2dv: fullType type f2dK) (rawInstv: fullType type instK)
        (rfv: fullType type rfK) (sbv: fullType type sbK)
        pinitv inqv outqv e2wfv e2wv d2ev eev rvv pcuv :
    View o pinitv inqv outqv false e2wfv e2wv false d2ev true eev rvv pcuv ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "full.f2d"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.f2d"%string o = Some (existT _ f2dK f2dv) ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "sbFlags"%string o = Some (existT _ sbK sbv) ->
    M.find "full.d2e"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    rawInstv = evalExpr (f2dRawInst f2dv) ->
    evalExpr (V2 (evalExpr (@getOptype _ _ _ _ dec type rawInstv)) == $$opSt)%kami_expr = true ->
    evalExpr (!(VB (sbAt sbv (evalExpr (@getStSrc _ _ _ _ dec type rawInstv)))
                || VB (sbAt sbv (evalExpr (@getStVSrc _ _ _ _ dec type rawInstv)))))%kami_expr = true ->
    firesE o "decodeSt" (fun o' => Post o' pinitv (length inqv) (length outqv) false e2wfv (e2wEp e2wv) true (evalExpr (f2dEpoch f2dv)) false eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hw2df Hf2df Hf2d Hrf Hsb Hd2ef Hraw Hop Hsbg; subst rawInstv. unfold sbAt in Hsbg. unfold firesE.
    assert (Hw: evalExpr (!(VB false))%kami_expr = true) by reflexivity.
    kfiresE o "decodeSt"%string HV. Unshelve. all: kside.
  Qed.

  (** [decodeNm] : décodage d'une instruction sans accès mémoire. *)
  Lemma decodeNm_firesE (o: RegsT) (f2dv: fullType type f2dK) (rawInstv: fullType type instK)
        (rfv: fullType type rfK) (sbv: fullType type sbK)
        pinitv inqv outqv e2wfv e2wv d2ev eev rvv pcuv :
    View o pinitv inqv outqv false e2wfv e2wv false d2ev true eev rvv pcuv ->
    M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    M.find "full.f2d"%string o = Some (existT _ (SyntaxKind Bool) true) ->
    M.find "elt.f2d"%string o = Some (existT _ f2dK f2dv) ->
    M.find "rf"%string o = Some (existT _ rfK rfv) ->
    M.find "sbFlags"%string o = Some (existT _ sbK sbv) ->
    M.find "full.d2e"%string o = Some (existT _ (SyntaxKind Bool) false) ->
    rawInstv = evalExpr (f2dRawInst f2dv) ->
    evalExpr (V2 (evalExpr (@getOptype _ _ _ _ dec type rawInstv)) == $$opNm)%kami_expr = true ->
    evalExpr (!(VB (sbAt sbv (evalExpr (@getSrc1 _ _ _ _ dec type rawInstv)))
                || VB (sbAt sbv (evalExpr (@getSrc2 _ _ _ _ dec type rawInstv)))
                || VB (sbAt sbv (evalExpr (@getDst _ _ _ _ dec type rawInstv)))))%kami_expr = true ->
    firesE o "decodeNm" (fun o' => Post o' pinitv (length inqv) (length outqv) false e2wfv (e2wEp e2wv) true (evalExpr (f2dEpoch f2dv)) false eev (isSomeR rvv) pcuv).
  Proof.
    intros HV Hw2df Hf2df Hf2d Hrf Hsb Hd2ef Hraw Hop Hsbg; subst rawInstv. unfold sbAt in Hsbg. unfold firesE.
    assert (Hw: evalExpr (!(VB false))%kami_expr = true) by reflexivity.
    kfiresE o "decodeNm"%string HV. Unshelve. all: kside.
  Qed.

  (** ** La mémoire asynchrone ([mid]) *)
  Local Notation RqS := (MemAsync.RqFromProc nwidth rv32DataBytes).
  Definition rqAddr (r: rqT) : fullType type (SyntaxKind (Bit nwidth)) := evalExpr (#r!RqS@."addr")%kami_expr.

  (** [processLd] : exécution d'un chargement par la mémoire (RAM ou MMIO, réponse quelconque). *)
  Lemma processLd_fires (o: RegsT) (r: rqT) (rs: fullType type rqK) (rss: fullType type rsK)
        (memv: fullType type memK) (mmioRep: rsT) (b: bool) :
    M.find "elt.rqFromProc"%string o = Some (existT _ rqK (r :: rs)) ->
    M.find "elt.rsToProc"%string o = Some (existT _ rsK rss) ->
    M.find "mem"%string o = Some (existT _ memK memv) ->
    evalExpr (!(#r!RqS@."op"))%kami_expr = true ->
    evalExpr (@isMMIO _ rv32MMIO type (rqAddr r)) = b ->
    fires o "processLd".
  Proof.
    intros Hrq Hrs Hmem Hop Hb. unfold rqAddr in Hb. unfold fires.
    pose proof (I : extRet "mmioExec"%string mmioRep) as Hext.
    destruct b; kfires o "processLd"%string. Unshelve. all: kside.
  Qed.

  (** [processSt] : exécution d'un rangement par la mémoire (RAM ou MMIO, réponse quelconque). *)
  Lemma processSt_fires (o: RegsT) (r: rqT) (rs: fullType type rqK) (rss: fullType type rsK)
        (memv: fullType type memK) (mmioRep: rsT) (b: bool) :
    M.find "elt.rqFromProc"%string o = Some (existT _ rqK (r :: rs)) ->
    M.find "elt.rsToProc"%string o = Some (existT _ rsK rss) ->
    M.find "mem"%string o = Some (existT _ memK memv) ->
    evalExpr (#r!RqS@."op")%kami_expr = true ->
    evalExpr (!(#r!RqS@."op"))%kami_expr = false ->
    evalExpr (@isMMIO _ rv32MMIO type (rqAddr r)) = b ->
    fires o "processSt".
  Proof.
    intros Hrq Hrs Hmem Hop Hopn Hb. unfold rqAddr in Hb. unfold fires.
    pose proof (I : extRet "mmioExec"%string mmioRep) as Hext.
    destruct b; kfires o "processSt"%string. Unshelve. all: kside.
  Qed.
End Pipe.
