(** * T14.3, niveau C : [p3st] (pipeline à trois étages) ⊑ [pdec], et levée du niveau AB

    Rejeu de [ProcThreeStDec.p3st_refines_pdec] (fonction d'états [p3st_pdec_regMap], règles [p3st_pdec_ruleMap],
    invariants [p3st_inv_ok], 21 règles), puis levée de la simulation du niveau AB (fetch + décodeur) à travers les
    huit autres modules du pipeline ([regFile], tableau de bord, FIFO d2e/w2d/e2w, exécution, époque, écriture) :
    [p4st = fetchICacheDecode ++ R] simule [fetchNDecode ++ R = p3st], et composition : [p4st] simule [pdec]. *)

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
Require Import Kami.Ex.ProcThreeStInl Kami.Ex.ProcThreeStInv Kami.Ex.ProcThreeStDec.
Require Import Kami.Ex.ProcFourStDec.
Require Import Eqdep.
Require Import processor.KamiPipeRel processor.KamiPipeRelA processor.KamiPipeRelB.

Set Implicit Arguments.

Section LevelC.
  Variables addrSize iaddrSize instBytes dataBytes rfIdx: nat.

  Variables (fetch: AbsFetch addrSize iaddrSize instBytes dataBytes)
            (dec: AbsDec addrSize instBytes dataBytes rfIdx)
            (exec: AbsExec addrSize instBytes dataBytes rfIdx).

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
  Variables
    (d2eOpType: forall ty, fullType ty (SyntaxKind d2eElt) ->
                           Expr ty (SyntaxKind (Bit 2)))
    (d2eDst: forall ty, fullType ty (SyntaxKind d2eElt) ->
                        Expr ty (SyntaxKind (Bit rfIdx)))
    (d2eAddr: forall ty, fullType ty (SyntaxKind d2eElt) ->
                         Expr ty (SyntaxKind (Bit addrSize)))
    (d2eByteEn: forall ty, fullType ty (SyntaxKind d2eElt) ->
                           Expr ty (SyntaxKind (Array Bool dataBytes)))
    (d2eVal1 d2eVal2: forall ty, fullType ty (SyntaxKind d2eElt) ->
                                 Expr ty (SyntaxKind (Data dataBytes)))
    (d2eRawInst: forall ty, fullType ty (SyntaxKind d2eElt) ->
                            Expr ty (SyntaxKind (Data instBytes)))
    (d2eCurPc: forall ty, fullType ty (SyntaxKind d2eElt) ->
                          Expr ty (SyntaxKind (Pc addrSize)))
    (d2eNextPc: forall ty, fullType ty (SyntaxKind d2eElt) ->
                           Expr ty (SyntaxKind (Pc addrSize)))
    (d2eEpoch: forall ty, fullType ty (SyntaxKind d2eElt) ->
                          Expr ty (SyntaxKind Bool)).

  Hypotheses
    (Hd2eOpType: forall opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch,
        evalExpr (d2eOpType _ (evalExpr (d2ePack opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch))) = evalExpr opType)
    (Hd2eDst: forall opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch,
        evalExpr (d2eDst _ (evalExpr (d2ePack opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch))) = evalExpr dst)
    (Hd2eAddr: forall opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch,
        evalExpr (d2eAddr _ (evalExpr (d2ePack opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch))) = evalExpr addr)
    (Hd2eByteEn: forall opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch,
        evalExpr (d2eByteEn _ (evalExpr (d2ePack opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch))) = evalExpr byteEn)
    (Hd2eVal1: forall opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch,
        evalExpr (d2eVal1 _ (evalExpr (d2ePack opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch))) = evalExpr val1)
    (Hd2eVal2: forall opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch,
        evalExpr (d2eVal2 _ (evalExpr (d2ePack opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch))) = evalExpr val2)
    (Hd2eRawInst: forall opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch,
        evalExpr (d2eRawInst _ (evalExpr (d2ePack opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch))) = evalExpr rawInst)
    (Hd2eCurPc: forall opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch,
        evalExpr (d2eCurPc _ (evalExpr (d2ePack opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch))) = evalExpr curPc)
    (Hd2eNextPc: forall opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch,
        evalExpr (d2eNextPc _ (evalExpr (d2ePack opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch))) = evalExpr nextPc)
    (Hd2eEpoch: forall opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch,
        evalExpr (d2eEpoch _ (evalExpr (d2ePack opType dst addr byteEn val1 val2 rawInst curPc nextPc epoch))) = evalExpr epoch).

  Variable (e2wElt: Kind).
  Variable (e2wPack:
              forall ty,
                Expr ty (SyntaxKind d2eElt) -> (* decInst *)
                Expr ty (SyntaxKind (Data dataBytes)) -> (* execVal *)
                Expr ty (SyntaxKind e2wElt)).
  Variables
    (e2wDecInst: forall ty, fullType ty (SyntaxKind e2wElt) ->
                            Expr ty (SyntaxKind d2eElt))
    (e2wVal: forall ty, fullType ty (SyntaxKind e2wElt) ->
                        Expr ty (SyntaxKind (Data dataBytes))).

  Hypotheses
    (He2wDecInst: forall decInst val,
        evalExpr (e2wDecInst _ (evalExpr (e2wPack decInst val))) = evalExpr decInst)
    (He2wVal: forall decInst val,
        evalExpr (e2wVal _ (evalExpr (e2wPack decInst val))) = evalExpr val).

  Variable (init: ProcInit addrSize dataBytes rfIdx).

  Definition p3stC := ProcThreeStDec.p3st
                        fetch dec exec
                        d2ePack d2eOpType d2eDst d2eAddr d2eByteEn d2eVal1 d2eVal2
                        d2eRawInst d2eCurPc d2eNextPc d2eEpoch
                        e2wPack e2wDecInst e2wVal init.
  Definition p3stInlC := ProcThreeStInv.p3stInl
                           fetch dec exec
                           d2ePack d2eOpType d2eDst d2eAddr d2eByteEn d2eVal1 d2eVal2
                           d2eRawInst d2eCurPc d2eNextPc d2eEpoch
                           e2wPack e2wDecInst e2wVal init.
  Definition pdecC := ProcThreeStDec.pdec fetch dec exec init.
  Definition thetaC := p3st_pdec_regMap iaddrSize exec d2eCurPc d2eEpoch e2wDecInst.
  Definition rmC := p3st_pdec_ruleMap (M.empty _).

  #[local] Hint Unfold p3st_pdec_ruleMap: MethDefs.
  #[local] Hint Unfold p3st_pdec_regMap: MapDefs.

  Ltac is_not_ife t :=
    match t with
    | context [if _ then _ else _] => fail 1
    | _ => idtac
    end.

  Ltac dest_if :=
    match goal with
    | [ |- context[if ?x then _ else _] ] =>
      let c := fresh "c" in is_not_ife x; remember x as c; destruct c
    | [H: context[if ?x then _ else _] |- _] =>
      let c := fresh "c" in is_not_ife x; remember x as c; destruct c
    end.

  Ltac d2e_abs_tac :=
    try rewrite Hd2eOpType in *;
    try rewrite Hd2eDst in *;
    try rewrite Hd2eAddr in *;
    try rewrite Hd2eVal1 in *;
    try rewrite Hd2eVal2 in *;
    try rewrite Hd2eRawInst in *;
    try rewrite Hd2eCurPc in *;
    try rewrite Hd2eNextPc in *;
    try rewrite Hd2eEpoch in *;
    try rewrite He2wDecInst in *;
    try rewrite He2wVal in *.

  Ltac kinv_bool :=
    repeat
      (try match goal with
           | [H: ?t = true |- _] => rewrite H in *
           | [H: ?t = false |- _] => rewrite H in *
           | [H: true = ?t |- _] => rewrite <-H in *
           | [H: false = ?t |- _] => rewrite <-H in *
           end; dest_if; kinv_simpl; intuition idtac).

  Ltac p3st_inv_tac := d2e_abs_tac; kinv_bool.

  Ltac p3st_dest_tac :=
    repeat match goal with
           | [H: context[p3st_pinit_inv] |- _] => destruct H
           | [H: context[p3st_epochs_inv] |- _] => destruct H
           | [H: context[p3st_pc_inv] |- _] => destruct H
           | [H: context[p3st_decode_inv] |- _] => destruct H
           | [H: context[p3st_stalled_inv] |- _] => destruct H
           | [H: context[p3st_raw_inv] |- _] => destruct H
           | [H: context[p3st_scoreboard_waw_inv] |- _] => destruct H
           | [H: context[p3st_exec_inv] |- _] => destruct H
           end;
    kinv_red.

  (** Le script de [ProcThreeStDec.p3st_refines_pdec] (21 règles). *)
  Lemma p3st_substepRuleMap:
    forall oImp uImp rule csImp,
      reachable oImp p3stInlC ->
      Substep p3stInlC oImp uImp (Rle (Some rule)) csImp ->
      exists uSpec,
        Substep pdecC (thetaC oImp) uSpec (Rle (rmC rule)) (liftToMap1 (@idElementwise _) csImp) /\
        M.union uSpec (thetaC oImp) = thetaC (M.union uImp oImp).
  Proof.
    unfold p3stInlC, pdecC, thetaC, rmC; intros.
    match goal with
    | [Hre: reachable _ _ |- _] =>
      pose proof (p3st_inv_ok Hd2eOpType Hd2eDst Hd2eAddr Hd2eByteEn Hd2eVal1 Hd2eVal2
                              Hd2eRawInst Hd2eCurPc Hd2eNextPc Hd2eEpoch He2wDecInst He2wVal Hre) as Hr
    end.
    kinv_add_end.
    kinvert.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
    - kinv_magic_with p3st_dest_tac p3st_inv_tac.
  Qed.

  Lemma p3stInlC_defs: getDefsBodies p3stInlC = nil.
  Proof. reflexivity. Qed.
  Lemma pdecC_defs: getDefsBodies pdecC = nil.
  Proof. reflexivity. Qed.

  Lemma thetaC_init: thetaC (initRegs (getRegInits p3stInlC)) = initRegs (getRegInits pdecC).
  Proof.
    unfold thetaC, p3stInlC, pdecC; try reflexivity; kdecompose_regmap_init.
  Qed.

  Definition RC := Rlev p3stInlC pdecC thetaC.
  Definition rrC := rrFunc rmC.

  Lemma stepSimC_inl: StepSim p3stInlC pdecC RC rrC.
  Proof. apply level_stepSim; [apply p3stInlC_defs|apply pdecC_defs|apply p3st_substepRuleMap]. Qed.

  Lemma p3stC_equiv: ModEquiv type typeUT p3stC.
  Proof. unfold p3stC; kequiv. Qed.
  Lemma p3stC_nodup: NoDup (namesOf (getDefsBodies p3stC)).
  Proof. apply Reflection.noDupStr_NoDup; reflexivity. Qed.
  Lemma p3stC_inlineF: snd (inlineF p3stC) = true.
  Proof. unfold p3stC, ProcThreeStDec.p3st; kinline_compute; reflexivity. Qed.
  Lemma p3stC_inl_eq: p3stInlC = fst (inlineF p3stC).
  Proof.
    unfold p3stInlC, ProcThreeStInv.p3stInl, ProcThreeStInl.p3stInl, p3stC, ProcThreeStDec.p3st.
    kinline_compute; reflexivity.
  Qed.

  Definition RC' := Rcomp (Rinl p3stC p3stInlC) RC.
  Definition rrC' := rrcomp rrEq rrC.

  Lemma stepSimC: StepSim p3stC pdecC RC' rrC'.
  Proof.
    apply stepSim_trans with (mb:= p3stInlC); [|apply stepSimC_inl].
    apply inline_stepSim; [apply p3stC_equiv|apply p3stC_nodup|apply p3stC_inlineF|apply p3stC_inl_eq].
  Qed.

  Lemma initC: RC' (initRegs (getRegInits p3stC)) (initRegs (getRegInits pdecC)).
  Proof.
    exists (initRegs (getRegInits p3stInlC)); split.
    - apply inline_init; [apply p3stC_inl_eq].
    - apply level_init, thetaC_init.
  Qed.

  Definition RSC: RuleSet := RScomp (fun r => Some r :: nil) (fun r => rmC r :: nil).
  Lemma rrC'_sound: RRSound rrC' RSC.
  Proof. apply rrcomp_sound; [apply rrEq_sound|apply rrFunc_sound]. Qed.

  (** Levée du niveau AB à travers le reste du pipeline : [p4st = fetchICacheDecode ++ R] simule [fetchNDecode ++ R = p3st]. *)
  Context {indexSize tagSize: nat}.
  Variables (getIndex: forall ty, fullType ty (SyntaxKind (Bit addrSize)) ->
                                  Expr ty (SyntaxKind (Bit indexSize)))
            (getTag: forall ty, fullType ty (SyntaxKind (Bit addrSize)) ->
                                Expr ty (SyntaxKind (Bit tagSize))).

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

  Definition fetchICacheDecodeC :=
    fetchICacheDecodeB fetch dec d2ePack f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch getIndex getTag (pcInit init).
  Definition fetchNDecodeC := fetchNDecodeB fetch dec d2ePack (pcInit init).
  Definition restC :=
    (regFile (rfInit init)
     ++ scoreBoard rfIdx
     ++ PrimFifo.fifo PrimFifo.primPipelineFifoName d2eFifoName d2eElt
     ++ PrimFifo.fifoF PrimFifo.primBypassFifoName w2dFifoName (w2dElt addrSize)
     ++ (executer exec d2eOpType d2eVal1 d2eVal2 d2eRawInst d2eCurPc e2wPack)
     ++ epoch
     ++ PrimFifo.fifo PrimFifo.primPipelineFifoName e2wFifoName e2wElt
     ++ (wb dec exec d2eOpType d2eDst d2eAddr d2eByteEn d2eVal1 d2eVal2 d2eRawInst
            d2eCurPc d2eNextPc d2eEpoch e2wDecInst e2wVal))%kami.
  Definition p4stC :=
    ProcFourStDec.p4st fetch dec exec getIndex getTag
                       f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch
                       d2ePack d2eOpType d2eDst d2eAddr d2eByteEn d2eVal1 d2eVal2
                       d2eRawInst d2eCurPc d2eNextPc d2eEpoch
                       e2wPack e2wDecInst e2wVal init.

  Lemma p4stC_eq: p4stC = (fetchICacheDecodeC ++ restC)%kami.
  Proof. reflexivity. Qed.
  Lemma p3stC_eq: p3stC = (fetchNDecodeC ++ restC)%kami.
  Proof. reflexivity. Qed.

  Definition RABC := RAB' fetch dec d2ePack f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch getIndex getTag (pcInit init).
  Definition rrABC := rrAB' fetch f2dPack getIndex getTag (pcInit init).

  Lemma RABC_regs: forall o s, RABC o s -> M.KeysSubset s (namesOf (getRegInits fetchNDecodeC)).
  Proof.
    intros o s H; eapply Rcomp_regs; [|exact H].
    intros s1 t H1; eapply Rcomp_regs; [|exact H1].
    intros; eapply Rlev_regs; [|eassumption].
    unfold fetchNDecodeB, ProcFDCorrect.fetchNDecode; kvr.
  Qed.

  Definition RABm := Rmod fetchICacheDecodeC fetchNDecodeC restC RABC.
  Definition rrABm := rrMod fetchICacheDecodeC rrABC.

  Lemma stepSimABm: StepSim (fetchICacheDecodeC ++ restC)%kami (fetchNDecodeC ++ restC)%kami RABm rrABm.
  Proof.
    apply modular_stepSim with (R:= RABC) (rr:= rrABC);
      unfold fetchICacheDecodeC, fetchNDecodeC, restC, fetchICacheDecodeB, fetchNDecodeB.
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
    - exact RABC_regs.
    - apply stepSimAB; assumption.
  Qed.

  Lemma initABm: RABm (initRegs (getRegInits (fetchICacheDecodeC ++ restC)%kami))
                      (initRegs (getRegInits (fetchNDecodeC ++ restC)%kami)).
  Proof.
    apply modular_init; unfold fetchICacheDecodeC, fetchNDecodeC, restC, fetchICacheDecodeB, fetchNDecodeB.
    - kdisj_regs_ex 0.
    - kdisj_regs_ex 0.
    - apply initAB.
  Qed.

  (** Composition : [p4st] simule [pdec]. *)
  Definition RABC' := Rcomp RABm RC'.
  Definition rrABC' := rrcomp rrABm rrC'.

  Lemma stepSimABC: StepSim p4stC pdecC RABC' rrABC'.
  Proof.
    rewrite p4stC_eq.
    apply stepSim_trans with (mb:= p3stC); [rewrite p3stC_eq; exact stepSimABm|exact stepSimC].
  Qed.

  Lemma initABC: RABC' (initRegs (getRegInits p4stC)) (initRegs (getRegInits pdecC)).
  Proof.
    exists (initRegs (getRegInits p3stC)); split.
    - rewrite p4stC_eq, p3stC_eq; apply initABm.
    - apply initC.
  Qed.

  Definition RSABC: RuleSet :=
    RScomp (RSmod fetchICacheDecodeC (RSAB fetch f2dPack getIndex getTag (pcInit init))) RSC.
  Lemma rrABC'_sound: RRSound rrABC' RSABC.
  Proof. apply rrcomp_sound; [apply rrMod_sound, rrAB'_sound|apply rrC'_sound]. Qed.
End LevelC.
