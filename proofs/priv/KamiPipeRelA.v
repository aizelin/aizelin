(** * T14.3, niveau A : [fetchICache] (fetch avec cache d'instructions BRAM et BTB) ⊑ [fetcher]

    Rejeu de [ProcFCorrect.fetchICache_refines_fetcher] sous la forme d'une simulation par pas ([KamiPipeRel.StepSim]) :
    la fonction d'états est [fetchICache_regMap], la correspondance des règles [fetchICache_ruleMap] (toutes deux
    publiques dans Kami), l'invariant [fetchICache_inv_ok].  Le script de preuve règle par règle est celui de Kami. *)

From Coq Require Import Bool String List.
Require Import Kami.Lib.CommonTactics Kami.Lib.ilist Kami.Lib.Word.
Require Import Kami.Lib.Struct Kami.Lib.FMap Kami.Lib.StringEq Kami.Lib.Indexer.
Require Import Kami.Syntax Kami.Semantics Kami.SemFacts Kami.RefinementFacts Kami.Renaming Kami.Wf.
Require Import Kami.Inline Kami.InlineFacts Kami.Decomposition Kami.ModularFacts Kami.Notations Kami.Tactics.
Require Import Kami.Ex.MemTypes Kami.Ex.MemAsync Kami.Ex.NativeFifo.
Require Import Kami.Ex.SC Kami.Ex.ProcDec Kami.Ex.ProcThreeStage Kami.Ex.ProcFetch Kami.Ex.ProcFetchDecode.
Require Import Kami.Ex.ProcFInl Kami.Ex.ProcFInv Kami.Ex.ProcFCorrect.
Require Import Eqdep.
Require Import processor.KamiPipeRel.

Set Implicit Arguments.

Section LevelA.
  Variables addrSize iaddrSize instBytes dataBytes: nat.
  Variable (fetch: AbsFetch addrSize iaddrSize instBytes dataBytes).
  Variable (f2dElt: Kind).
  Variable (f2dPack:
              forall ty,
                Expr ty (SyntaxKind (Data instBytes)) -> (* rawInst *)
                Expr ty (SyntaxKind (Pc addrSize)) -> (* curPc *)
                Expr ty (SyntaxKind (Pc addrSize)) -> (* nextPc *)
                Expr ty (SyntaxKind Bool) -> (* epoch *)
                Expr ty (SyntaxKind f2dElt)).
  Hypothesis
    (Hf2dpackExt:
       forall rawInst1 curPc1 nextPc1 epoch1 rawInst2 curPc2 nextPc2 epoch2,
         evalExpr rawInst1 = evalExpr rawInst2 ->
         evalExpr curPc1 = evalExpr curPc2 ->
         evalExpr nextPc1 = evalExpr nextPc2 ->
         evalExpr epoch1 = evalExpr epoch2 ->
         evalExpr (f2dPack rawInst1 curPc1 nextPc1 epoch1) =
         evalExpr (f2dPack rawInst2 curPc2 nextPc2 epoch2)).
  Context {indexSize tagSize: nat}.
  Variables (getIndex: forall ty, fullType ty (SyntaxKind (Bit addrSize)) ->
                                  Expr ty (SyntaxKind (Bit indexSize)))
            (getTag: forall ty, fullType ty (SyntaxKind (Bit addrSize)) ->
                                Expr ty (SyntaxKind (Bit tagSize))).
  Variable (pcInit: ConstT (Pc addrSize)).

  Definition fetchICacheA := ProcFCorrect.fetchICache fetch f2dPack getIndex getTag pcInit.
  Definition fetchICacheInlA := ProcFInv.fetchICacheInl fetch f2dPack getIndex getTag pcInit.
  Definition fetcherA := ProcFCorrect.fetcher fetch f2dPack pcInit.
  Definition thetaA := fetchICache_regMap addrSize iaddrSize instBytes.
  Definition rmA := fetchICache_ruleMap (M.empty _).

  #[local] Hint Unfold fetchICache_ruleMap: MethDefs.
  #[local] Hint Unfold fetchICache_regMap: MapDefs.

  Ltac fetchICache_dest_tac :=
    repeat match goal with
           | [H: context[fetchICache_inv] |- _] => destruct H
           end;
    kinv_red.

  (** Le script de [ProcFCorrect.fetchICache_refines_fetcher], sous la forme de l'hypothèse de [stepMapZero]. *)
  Lemma fetchICache_substepRuleMap:
    forall oImp uImp rule csImp,
      reachable oImp fetchICacheInlA ->
      Substep fetchICacheInlA oImp uImp (Rle (Some rule)) csImp ->
      exists uSpec,
        Substep fetcherA (thetaA oImp) uSpec (Rle (rmA rule)) (liftToMap1 (@idElementwise _) csImp) /\
        M.union uSpec (thetaA oImp) = thetaA (M.union uImp oImp).
  Proof.
    unfold fetchICacheInlA, fetcherA, thetaA, rmA; intros.
    kinv_add fetchICache_inv_ok.
    kinv_add_end.
    kinvert.

    - kinv_action_dest.
      kinv_custom fetchICache_dest_tac.
      kinv_regmap_red.
      kinv_constr; kinv_eq; kinv_finish.

    - kinv_action_dest.
      kinv_custom fetchICache_dest_tac.
      kinv_regmap_red.
      kinv_constr; kinv_eq; kinv_finish.

    - kinv_action_dest.
      kinv_custom fetchICache_dest_tac.
      kinv_regmap_red.
      kinv_constr; kinv_eq; kinv_finish.

    - kinv_action_dest.
      kinv_custom fetchICache_dest_tac.
      kinv_regmap_red.
      kinv_constr; kinv_eq; kinv_finish.

    - kinv_action_dest.
      + kinv_custom fetchICache_dest_tac.
        kinv_regmap_red.
        kinv_constr; kinv_eq.
      + kinv_custom fetchICache_dest_tac.
        kinv_regmap_red.
        kinv_constr; kinv_eq.
      + kinv_custom fetchICache_dest_tac.
        kinv_regmap_red.
        kinv_constr; kinv_eq.

    - kinv_action_dest.
      kinv_custom fetchICache_dest_tac.
      kinv_regmap_red.
      kinv_constr; kinv_eq.

    - kinv_action_dest.
      + kinv_custom fetchICache_dest_tac.
        kinv_regmap_red.
        kinv_constr; kinv_eq.
        apply Hf2dpackExt; try reflexivity.
        simpl.
        destruct x0; [subst|discriminate].
        reflexivity.
      + kinv_custom fetchICache_dest_tac.
        kinv_regmap_red.
        kinv_constr; kinv_eq.
        apply Hf2dpackExt; try reflexivity.
        simpl.
        destruct x0; [subst|discriminate].
        reflexivity.

    - kinv_action_dest.
      kinv_custom fetchICache_dest_tac.
      kinv_regmap_red.
      kinv_constr; kinv_eq.
  Qed.

  Lemma fetchICacheInlA_defs: getDefsBodies fetchICacheInlA = nil.
  Proof. reflexivity. Qed.
  Lemma fetcherA_defs: getDefsBodies fetcherA = nil.
  Proof. reflexivity. Qed.

  Lemma thetaA_init: thetaA (initRegs (getRegInits fetchICacheInlA)) = initRegs (getRegInits fetcherA).
  Proof.
    unfold thetaA, fetchICacheInlA, fetcherA; try reflexivity; kdecompose_regmap_init.
  Qed.

  Definition RA := Rlev fetchICacheInlA fetcherA thetaA.
  Definition rrA := rrFunc rmA.

  Lemma stepSimA_inl: StepSim fetchICacheInlA fetcherA RA rrA.
  Proof. apply level_stepSim; [apply fetchICacheInlA_defs|apply fetcherA_defs|apply fetchICache_substepRuleMap]. Qed.

  (** Inlining : [fetchICacheInlA] est le module inliné de [fetchICacheA]. *)
  Lemma fetchICacheA_equiv: ModEquiv type typeUT fetchICacheA.
  Proof. unfold fetchICacheA; kequiv. Qed.
  Lemma fetchICacheA_nodup: NoDup (namesOf (getDefsBodies fetchICacheA)).
  Proof. apply Reflection.noDupStr_NoDup; reflexivity. Qed.
  (** [reflexivity] seul echoue : [SignatureT_dec (Bit addrSize) (Bit addrSize)] ne se reduit pas (tailles abstraites) ;
      [kinline_compute] (le calcul de [kinline_refine]) le reecrit par [signature_eq]. *)
  Lemma fetchICacheA_inlineF: snd (inlineF fetchICacheA) = true.
  Proof. unfold fetchICacheA, ProcFCorrect.fetchICache, ProcFInl.fetchICache; kinline_compute; reflexivity. Qed.
  Lemma fetchICacheA_inl_eq: fetchICacheInlA = fst (inlineF fetchICacheA).
  Proof.
    unfold fetchICacheInlA, ProcFInv.fetchICacheInl, ProcFInl.fetchICacheInl, fetchICacheA, ProcFCorrect.fetchICache, ProcFInl.fetchICache.
    kinline_compute; reflexivity.
  Qed.

  Definition RA' := Rcomp (Rinl fetchICacheA fetchICacheInlA) RA.
  Definition rrA' := rrcomp rrEq rrA.

  Lemma stepSimA: StepSim fetchICacheA fetcherA RA' rrA'.
  Proof.
    apply stepSim_trans with (mb:= fetchICacheInlA); [|apply stepSimA_inl].
    apply inline_stepSim; [apply fetchICacheA_equiv|apply fetchICacheA_nodup|apply fetchICacheA_inlineF|apply fetchICacheA_inl_eq].
  Qed.

  Lemma initA: RA' (initRegs (getRegInits fetchICacheA)) (initRegs (getRegInits fetcherA)).
  Proof.
    exists (initRegs (getRegInits fetchICacheInlA)); split.
    - apply inline_init; [apply fetchICacheA_inl_eq].
    - apply level_init, thetaA_init.
  Qed.

  (** Ensemble de règles : la règle de [fetcher] correspondante (ou aucune). *)
  Definition RSA: RuleSet := RScomp (fun r => Some r :: nil) (fun r => rmA r :: nil).

  Lemma rrA'_sound: RRSound rrA' RSA.
  Proof. apply rrcomp_sound; [apply rrEq_sound|apply rrFunc_sound]. Qed.
End LevelA.
