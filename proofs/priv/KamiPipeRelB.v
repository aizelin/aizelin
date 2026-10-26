(** * T14.3, niveau B : [fetchDecode] (fetcher ++ FIFO f2d ++ décodeur) ⊑ [fetchNDecode], et levée du niveau A

    Rejeu de [ProcFDCorrect.fetchDecode_refines_fetchNDecode] (fonction d'états [fetchDecode_regMap], règles
    [fetchDecode_ruleMap], invariant [fetchDecode_inv_ok]), puis levée de la simulation du niveau A à travers
    [++ (f2d ++ decoder)] ([fetchICacheDecode = fetchICache ++ (f2d ++ decoder)] simule [fetchDecode]) et composition :
    [fetchICacheDecode] simule [fetchNDecode]. *)

From Coq Require Import Bool String List.
Require Import Kami.Lib.CommonTactics Kami.Lib.ilist Kami.Lib.Word.
Require Import Kami.Lib.Struct Kami.Lib.FMap Kami.Lib.StringEq Kami.Lib.Indexer.
Require Import Kami.Syntax Kami.Semantics Kami.SemFacts Kami.RefinementFacts Kami.Renaming Kami.Wf.
Require Import Kami.Inline Kami.InlineFacts Kami.Decomposition Kami.ModularFacts Kami.Notations Kami.Tactics.
Require Import Kami.ModuleBoundEx.
Require Import Kami.PrimFifo.
Require Import Kami.Ex.MemTypes Kami.Ex.MemAsync Kami.Ex.NativeFifo.
Require Import Kami.Ex.SC Kami.Ex.ProcDec Kami.Ex.ProcThreeStage Kami.Ex.ProcFetch Kami.Ex.ProcFetchDecode.
Require Import Kami.Ex.ProcFInl Kami.Ex.ProcFInv Kami.Ex.ProcFCorrect.
Require Import Kami.Ex.ProcFDInl Kami.Ex.ProcFDInv Kami.Ex.ProcFDCorrect.
Require Import Eqdep.
Require Import processor.KamiPipeRel processor.KamiPipeRelA.

Set Implicit Arguments.

Section LevelB.
  Variables addrSize iaddrSize instBytes dataBytes rfIdx: nat.
  Variables (fetch: AbsFetch addrSize iaddrSize instBytes dataBytes)
            (dec: AbsDec addrSize instBytes dataBytes rfIdx).

  Variable (d2eElt: Kind).
  Variable (d2ePack:
              forall ty,
                Expr ty (SyntaxKind (Bit 2)) -> (* opTy *)
                Expr ty (SyntaxKind (Bit rfIdx)) -> (* dst *)
                Expr ty (SyntaxKind (Bit addrSize)) -> (* addr *)
                Expr ty (SyntaxKind (Array Bool dataBytes)) -> (* byteEn *)
                Expr ty (SyntaxKind (Data dataBytes)) -> (* val1 *)
                Expr ty (SyntaxKind (Data dataBytes)) -> (* val2 *)
                Expr ty (SyntaxKind (Data instBytes)) -> (* rawInst *)
                Expr ty (SyntaxKind (Pc addrSize)) -> (* curPc *)
                Expr ty (SyntaxKind (Pc addrSize)) -> (* nextPc *)
                Expr ty (SyntaxKind Bool) -> (* epoch *)
                Expr ty (SyntaxKind d2eElt)).

  Variable (f2dElt: Kind).
  Variable (f2dPack:
              forall ty,
                Expr ty (SyntaxKind (Data instBytes)) -> (* rawInst *)
                Expr ty (SyntaxKind (Pc addrSize)) -> (* curPc *)
                Expr ty (SyntaxKind (Pc addrSize)) -> (* nextPc *)
                Expr ty (SyntaxKind Bool) -> (* epoch *)
                Expr ty (SyntaxKind f2dElt)).
  Variables
    (f2dRawInst: forall ty, fullType ty (SyntaxKind f2dElt) ->
                            Expr ty (SyntaxKind (Data instBytes)))
    (f2dCurPc: forall ty, fullType ty (SyntaxKind f2dElt) ->
                          Expr ty (SyntaxKind (Pc addrSize)))
    (f2dNextPc: forall ty, fullType ty (SyntaxKind f2dElt) ->
                           Expr ty (SyntaxKind (Pc addrSize)))
    (f2dEpoch: forall ty, fullType ty (SyntaxKind f2dElt) ->
                          Expr ty (SyntaxKind Bool)).

  Hypotheses (Hf2dRawInst: forall rawInst curPc nextPc epoch,
                 evalExpr (f2dRawInst _ (evalExpr (f2dPack rawInst curPc nextPc epoch))) =
                 evalExpr rawInst)
             (Hf2dCurPc: forall rawInst curPc nextPc epoch,
                 evalExpr (f2dCurPc _ (evalExpr (f2dPack rawInst curPc nextPc epoch))) =
                 evalExpr curPc)
             (Hf2dNextPc: forall rawInst curPc nextPc epoch,
                 evalExpr (f2dNextPc _ (evalExpr (f2dPack rawInst curPc nextPc epoch))) =
                 evalExpr nextPc)
             (Hf2dEpoch: forall rawInst curPc nextPc epoch,
                 evalExpr (f2dEpoch _ (evalExpr (f2dPack rawInst curPc nextPc epoch))) =
                 evalExpr epoch)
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

  Definition fetchICacheDecodeB :=
    ProcFDCorrect.fetchICacheDecode fetch dec d2ePack f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch
                                    getIndex getTag pcInit.
  Definition fetchDecodeB :=
    ProcFDCorrect.fetchDecode fetch dec d2ePack f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch pcInit.
  Definition fetchDecodeInlB :=
    ProcFDInv.fetchDecodeInl fetch dec d2ePack f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch pcInit.
  Definition fetchNDecodeB := ProcFDCorrect.fetchNDecode fetch dec d2ePack pcInit.
  Definition thetaB := fetchDecode_regMap iaddrSize instBytes f2dCurPc.
  Definition rmB := fetchDecode_ruleMap (M.empty _).

  #[local] Hint Unfold fetchDecode_ruleMap: MethDefs.
  #[local] Hint Unfold fetchDecode_regMap: MapDefs.

  Ltac f2d_abs_tac :=
    try rewrite Hf2dRawInst in *;
    try rewrite Hf2dCurPc in *;
    try rewrite Hf2dNextPc in *;
    try rewrite Hf2dEpoch in *;
    repeat
      match goal with
      | [H: ?pinitv = false -> true = false |- ?pinitv = true] =>
        destruct pinitv; [reflexivity|specialize (H eq_refl); discriminate]
      end.

  Ltac fetchDecode_dest_tac :=
    repeat match goal with
           | [H: context[fetchDecode_inv] |- _] => destruct H
           end;
    kinv_red.

  (** Le script de [ProcFDCorrect.fetchDecode_refines_fetchNDecode]. *)
  Lemma fetchDecode_substepRuleMap:
    forall oImp uImp rule csImp,
      reachable oImp fetchDecodeInlB ->
      Substep fetchDecodeInlB oImp uImp (Rle (Some rule)) csImp ->
      exists uSpec,
        Substep fetchNDecodeB (thetaB oImp) uSpec (Rle (rmB rule)) (liftToMap1 (@idElementwise _) csImp) /\
        M.union uSpec (thetaB oImp) = thetaB (M.union uImp oImp).
  Proof.
    unfold fetchDecodeInlB, fetchNDecodeB, thetaB, rmB; intros.
    (* [kinv_add] ferait [apply inv in Hr], dont l'unificateur echoue sur [?f2dPack type ...] : on applique directement. *)
    match goal with
    | [Hre: reachable _ _ |- _] =>
      pose proof (fetchDecode_inv_ok Hf2dRawInst Hf2dCurPc Hf2dNextPc Hf2dEpoch Hre) as Hr
    end.
    kinv_add_end.
    kinvert.
    - kinv_magic_with fetchDecode_dest_tac f2d_abs_tac.
    - kinv_magic_with fetchDecode_dest_tac f2d_abs_tac.
    - kinv_magic_with fetchDecode_dest_tac f2d_abs_tac.
    - kinv_magic_with fetchDecode_dest_tac f2d_abs_tac.
    - kinv_magic_with fetchDecode_dest_tac f2d_abs_tac.
    - kinv_magic_with fetchDecode_dest_tac f2d_abs_tac.
    - kinv_magic_with fetchDecode_dest_tac f2d_abs_tac.
    - kinv_magic_with fetchDecode_dest_tac f2d_abs_tac.
    - kinv_magic_with fetchDecode_dest_tac f2d_abs_tac.
  Qed.

  Lemma fetchDecodeInlB_defs: getDefsBodies fetchDecodeInlB = nil.
  Proof. reflexivity. Qed.
  Lemma fetchNDecodeB_defs: getDefsBodies fetchNDecodeB = nil.
  Proof. reflexivity. Qed.

  Lemma thetaB_init: thetaB (initRegs (getRegInits fetchDecodeInlB)) = initRegs (getRegInits fetchNDecodeB).
  Proof.
    unfold thetaB, fetchDecodeInlB, fetchNDecodeB; try reflexivity; kdecompose_regmap_init.
  Qed.

  Definition RB := Rlev fetchDecodeInlB fetchNDecodeB thetaB.
  Definition rrB := rrFunc rmB.

  Lemma stepSimB_inl: StepSim fetchDecodeInlB fetchNDecodeB RB rrB.
  Proof. apply level_stepSim; [apply fetchDecodeInlB_defs|apply fetchNDecodeB_defs|apply fetchDecode_substepRuleMap]. Qed.

  Lemma fetchDecodeB_equiv: ModEquiv type typeUT fetchDecodeB.
  Proof. unfold fetchDecodeB; kequiv. Qed.
  Lemma fetchDecodeB_nodup: NoDup (namesOf (getDefsBodies fetchDecodeB)).
  Proof. apply Reflection.noDupStr_NoDup; reflexivity. Qed.
  Lemma fetchDecodeB_inlineF: snd (inlineF fetchDecodeB) = true.
  Proof. unfold fetchDecodeB, ProcFDCorrect.fetchDecode, ProcFDInl.fetchDecode; kinline_compute; reflexivity. Qed.
  Lemma fetchDecodeB_inl_eq: fetchDecodeInlB = fst (inlineF fetchDecodeB).
  Proof.
    unfold fetchDecodeInlB, ProcFDInv.fetchDecodeInl, ProcFDInl.fetchDecodeInl, fetchDecodeB, ProcFDCorrect.fetchDecode, ProcFDInl.fetchDecode.
    kinline_compute; reflexivity.
  Qed.

  Definition RB' := Rcomp (Rinl fetchDecodeB fetchDecodeInlB) RB.
  Definition rrB' := rrcomp rrEq rrB.

  Lemma stepSimB: StepSim fetchDecodeB fetchNDecodeB RB' rrB'.
  Proof.
    apply stepSim_trans with (mb:= fetchDecodeInlB); [|apply stepSimB_inl].
    apply inline_stepSim; [apply fetchDecodeB_equiv|apply fetchDecodeB_nodup|apply fetchDecodeB_inlineF|apply fetchDecodeB_inl_eq].
  Qed.

  Lemma initB: RB' (initRegs (getRegInits fetchDecodeB)) (initRegs (getRegInits fetchNDecodeB)).
  Proof.
    exists (initRegs (getRegInits fetchDecodeInlB)); split.
    - apply inline_init; [apply fetchDecodeB_inl_eq].
    - apply level_init, thetaB_init.
  Qed.

  Definition RSB: RuleSet := RScomp (fun r => Some r :: nil) (fun r => rmB r :: nil).
  Lemma rrB'_sound: RRSound rrB' RSB.
  Proof. apply rrcomp_sound; [apply rrEq_sound|apply rrFunc_sound]. Qed.

  (** Levée du niveau A : [fetchICacheDecode = fetchICache ++ (f2d ++ decoder)] simule
      [fetcher ++ (f2d ++ decoder) = fetchDecode]. *)
  Definition fetchICacheB := fetchICacheA fetch f2dPack getIndex getTag pcInit.
  Definition fetcherB := fetcherA fetch f2dPack pcInit.
  Definition FDprimeB :=
    (PrimFifo.fifoC PrimFifo.primPipelineFifoName f2dFifoName f2dElt
     ++ decoder dec d2ePack f2dRawInst f2dCurPc f2dNextPc f2dEpoch)%kami.

  Lemma fetchICacheDecodeB_eq: fetchICacheDecodeB = (fetchICacheB ++ FDprimeB)%kami.
  Proof. reflexivity. Qed.
  Lemma fetchDecodeB_eq: fetchDecodeB = (fetcherB ++ FDprimeB)%kami.
  Proof. reflexivity. Qed.

  Definition RAB := RA' fetch f2dPack getIndex getTag pcInit.
  Definition rrAB := rrA'.
  Definition RAm := Rmod fetchICacheB fetcherB FDprimeB RAB.
  Definition rrAm := rrMod fetchICacheB rrAB.

  Lemma RAB_regs: forall o s, RAB o s -> M.KeysSubset s (namesOf (getRegInits fetcherB)).
  Proof.
    intros o s H; eapply Rcomp_regs; [|exact H].
    intros; eapply Rlev_regs; [|eassumption].
    unfold fetcherA, ProcFCorrect.fetcher; kvr.
  Qed.

  Lemma stepSimAm: StepSim (fetchICacheB ++ FDprimeB)%kami (fetcherB ++ FDprimeB)%kami RAm rrAm.
  Proof.
    apply modular_stepSim with (R:= RAB) (rr:= rrAB);
      unfold fetchICacheB, fetcherB, FDprimeB, fetchICacheA, fetcherA.
    - kequiv.
    - kequiv.
    - kequiv.
    - kdisj_regs_ex 0.
    - kdisj_regs_ex 0.
    - kvr.
    - kvr.
    - kdisj_dms_ex 0.
    - kdisj_cms_icms_ex 0.
    - kdisj_icms_cms_ex 0.
    - kdisj_dms_ex 0.
    - kdisj_cms_icms_ex 0.
    - kdisj_icms_cms_ex 0.
    - kdisj_edms_cms_ex 0.
    - kdisj_ecms_dms_ex 0.
    - apply disjList_check; reflexivity.
    - exact RAB_regs.
    - apply stepSimA; assumption.
  Qed.

  Lemma initAm: RAm (initRegs (getRegInits (fetchICacheB ++ FDprimeB)%kami))
                    (initRegs (getRegInits (fetcherB ++ FDprimeB)%kami)).
  Proof.
    apply modular_init; unfold fetchICacheB, fetcherB, FDprimeB, fetchICacheA, fetcherA.
    - kdisj_regs_ex 0.
    - kdisj_regs_ex 0.
    - apply initA.
  Qed.

  (** Composition : [fetchICacheDecode] simule [fetchNDecode]. *)
  Definition RAB' := Rcomp RAm RB'.
  Definition rrAB' := rrcomp rrAm rrB'.

  Lemma stepSimAB: StepSim fetchICacheDecodeB fetchNDecodeB RAB' rrAB'.
  Proof.
    rewrite fetchICacheDecodeB_eq.
    apply stepSim_trans with (mb:= fetchDecodeB); [rewrite fetchDecodeB_eq; exact stepSimAm|exact stepSimB].
  Qed.

  Lemma initAB: RAB' (initRegs (getRegInits fetchICacheDecodeB)) (initRegs (getRegInits fetchNDecodeB)).
  Proof.
    exists (initRegs (getRegInits fetchDecodeB)); split.
    - rewrite fetchICacheDecodeB_eq, fetchDecodeB_eq; apply initAm.
    - apply initB.
  Qed.

  Definition RSAB: RuleSet := RScomp (RSmod fetchICacheB (RSA)) RSB.
  Lemma rrAB'_sound: RRSound rrAB' RSAB.
  Proof. apply rrcomp_sound; [apply rrMod_sound, rrA'_sound|apply rrB'_sound]. Qed.
End LevelB.
