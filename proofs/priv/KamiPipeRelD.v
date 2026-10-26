(** * T14.3, niveau D et assemblage : [pdec ++ iom] ⊑ [pinst], puis [p4mm] simule [proc]

    Rejeu de [ProcDecSC.pdec_refines_pinst] (relation d'états [pdec_pinst_regRel], décomposition relationnelle
    [decompositionZeroR_NoRuleMap], invariant [procDec_inv_ok], 16 règles), puis levée du niveau ABC à travers
    [++ iom], composition ([p4stf = p4st ++ iom] simule [pinst]), levée à travers [++ mm] ([p4mma] simule [scmm]),
    inlining final ([scmm] vers [proc]) et instanciation concrète ([KamiProc.p4mm], [KamiProc.proc]) : la relation
    [PipeRel], la simulation par pas [p4mm_proc_stepSim], le transport des traces [p4mm_behavior_rel] et la table des
    règles [specRule]. *)

From Coq Require Import Bool String List Lia.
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
Require Import Kami.Ex.ProcDecInl Kami.Ex.ProcDecInv Kami.Ex.ProcDecSC.
Require Import Kami.Ex.ProcFourStDec Kami.Ex.ProcMemCorrect Kami.Ex.SCMMInl.
Require Import Eqdep.
Require Import processor.KamiProc.
Require Import processor.KamiPipeRel processor.KamiPipeRelA processor.KamiPipeRelB processor.KamiPipeRelC.

Set Implicit Arguments.

(** ** Niveau D : [pdec ++ iom] ⊑ [pinst] (ProcDecSC.v rejoué) *)

Section LevelD.
  Variables addrSize iaddrSize instBytes dataBytes rfIdx: nat.

  Variables (fetch: AbsFetch addrSize iaddrSize instBytes dataBytes)
            (dec: AbsDec addrSize instBytes dataBytes rfIdx)
            (exec: AbsExec addrSize instBytes dataBytes rfIdx).

  Variable (init: ProcInit addrSize dataBytes rfIdx).

  Definition pdecfD := ProcDecSC.pdec fetch dec exec init.
  Definition pdecInlD := ProcDecInv.pdecInl fetch dec exec init.
  Definition pinstD := ProcDecSC.pinst fetch dec exec init.
  Definition thetaRD := pdec_pinst_regRel fetch dec exec.

  #[local] Hint Unfold pdec_pinst_regRel: MapDefs.

  (** Les règles de [pinst] qu'une règle de [pdec ++ iom] peut déclencher (lues dans le script de Kami). *)
  Definition RSD: RuleSet :=
    fun r =>
      if String.eqb r "reqLdF"%string then Some "execLdF"%string :: nil
      else if String.eqb r "reqStF"%string then Some "execStF"%string :: nil
      else if String.eqb r "execNm"%string then Some "execNm"%string :: nil
      else if String.eqb r "execNmZ"%string then Some "execNmZ"%string :: nil
      else if String.eqb r "irqSample"%string then Some "irqSample"%string :: nil
      else if String.eqb r "processLd"%string then Some "execLd"%string :: Some "execLdZ"%string :: Some "pgmInit"%string :: Some "pgmInitEnd"%string :: nil
      else if String.eqb r "processSt"%string then Some "execSt"%string :: nil
      else None :: nil.
  Definition specRuleD := inRS RSD.

  Ltac procDec_inv_old :=
    try match goal with
        | [H: context[procDec_inv] |- _] => destruct H
        end;
    kinv_red; kinv_or3;
    (* decide the current state by giving contradictions for all other states *)
    kinv_red; kinv_contra;
    (* to simplity struct-related invariants *)
    repeat
      match goal with
      | [H: context[Vector_find] |- _] => unfold Vector_find in H; simpl in H
      end.

  Ltac nofault_tac :=
    apply Bool.negb_true_iff;
    match goal with
    | [Hn: mem_nofault_inv _ _ _ _ _ _ |- _] =>
        first [ apply (proj1 Hn) | apply (proj2 Hn) ]; first [assumption | kinv_finish | idtac]
    end.

  (** Le script de [ProcDecSC.pdec_refines_pinst] (16 règles), avec le test [specRuleD] en plus. *)
  (* [Hreach] nomme comme chez Kami ([Decomposition.ThetaRelNoRuleMap]) : les noms automatiques [H], [H0], [H1]
     du script recopie en dependent. *)
  Lemma pdec_substepRuleMapR:
    forall oImp uImp rule csImp (Hreach: reachable oImp pdecInlD),
      Substep pdecInlD oImp uImp (Rle (Some rule)) csImp ->
      forall oSpec, thetaRD oImp oSpec ->
        exists srule uSpec,
          Substep pinstD oSpec uSpec (Rle srule) (liftToMap1 (@idElementwise _) csImp) /\
          thetaRD (M.union uImp oImp) (M.union uSpec oSpec) /\
          specRuleD rule srule = true.
  Proof.
    unfold pdecInlD, pinstD, thetaRD; intros.
    kinv_add procDec_inv_ok.
    kinvert.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists None; kinv_constr.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists None; kinv_constr.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists None; kinv_constr.
      kinv_eq.
      + destruct x1; [discriminate|reflexivity].
      + rewrite wnot_not_zero_wplusone by assumption.
        destruct x1; [discriminate|].
        simpl; rewrite <-PeanoNat.Nat.add_assoc; reflexivity.
      + destruct x1; [discriminate|].
        simpl; rewrite <-Zmod.add_assoc, <-natToWord_S.
        reflexivity.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists None; kinv_constr.
      apply wnot_zero_wones in e; subst.
      rewrite wones_pow2_minus_one in H1.
      simpl; destruct x1 as [|rs ?]; [discriminate|].
      assert (x1 = nil); subst.
      { destruct x1; [reflexivity|].
        destruct pinitRqv; simpl in H1;
          pose proof (wordToNat_bound pinitRqOfsv); lia.
      }
      simpl; kinv_eq.
      + rewrite wones_pow2_minus_one.
        find_if_inside; [reflexivity|].
        elim n; pose proof (NatLib.pow2_zero iaddrSize); lia.
      + rewrite wones_wneg_one, Zmod.add_comm, Zmod.add_opp_same_r; reflexivity.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists None; kinv_constr.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists None; kinv_constr.

    (* J3b/A4.2 : reqLdF, reqStF *)
    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists (Some "execLdF"%string); kinv_constr;
        kinv_eq; kinv_finish.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists (Some "execStF"%string); kinv_constr;
        kinv_eq; kinv_finish.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists None; kinv_constr.
      destruct x; [discriminate|].
      destruct x; [|discriminate].
      simpl; subst; kinv_eq; kinv_finish.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists None; kinv_constr.
      destruct x; [discriminate|].
      destruct x; [|discriminate].
      simpl; subst; kinv_eq; kinv_finish.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists None; kinv_constr.
      destruct x; [discriminate|].
      destruct x; [|discriminate].
      simpl; subst; kinv_eq; kinv_finish.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists (Some "execNm"%string); kinv_constr;
        kinv_eq; kinv_finish.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      exists (Some "execNmZ"%string); kinv_constr;
        kinv_eq; kinv_finish.

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red.
      all: (exists (Some "irqSample"%string); kinv_constr).
      all: (match goal with
            | [ |- context[?e] ] => is_evar e; unify e x
            end; subst;
            first [meq | (destruct pinitv; [destruct oeltv|]; meq)]).
      all: (exfalso;
            match goal with
            | [H: ?o = _, Hq: Some _ = (?o @[_])%fmap |- _] => rewrite H in Hq
            end;
            mred).

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red; kinv_red.
      destruct pinitv.
      + match goal with H: true = true -> _ |- _ => specialize (H eq_refl) end;
          match goal with H: true = false -> _ |- _ => clear H end.
        kinv_custom procDec_inv_old.
        kinv_regmap_red.
        unfold type, ilist_to_fun_m in *; simpl in *.
        destruct x; [discriminate|].
        destruct x; [|discriminate].
        destruct (weq (evalExpr (getLdDst _ (pgmv (evalExpr (toIAddr _ pcv))))) $0).
        * exists (Some "execLdZ"%string); kinv_constr; kinv_eq; kinv_finish; nofault_tac.
        * exists (Some "execLd"%string); kinv_constr; kinv_eq; kinv_finish; nofault_tac.

      + match goal with H: false = false -> _ |- _ => specialize (H eq_refl) end;
          match goal with H: false = true -> _ |- _ => clear H end; kinv_red.
        unfold type, ilist_to_fun_m in *; simpl in *.
        destruct (Peano_dec.eq_nat_dec (#pinitRsOfsv + Datatypes.length x3)
                                       (NatLib.pow2 iaddrSize - 1)).
        * exists (Some "pgmInitEnd"%string); kinv_constr; kinv_eq.
          { simpl; rewrite e.
            destruct (PeanoNat.Nat.eq_dec _ _); [|reflexivity].
            pose proof (NatLib.pow2_zero iaddrSize); lia.
          }
          { cbn; find_if_inside; [reflexivity|].
            elim n.
            replace (pinitRsOfsv ^+ $(Datatypes.length x3)) with ((@Zmod.opp (2 ^ Z.of_nat iaddrSize) Zmod.one)).
            { apply bits.not_m1. }
            { rewrite <-natToWord_wordToNat with (w:= pinitRsOfsv).
              rewrite <-natToWord_plus.
              rewrite e.
              apply wones_natToWord.
            }
          }
          { destruct x; [discriminate|].
            simpl; simpl in H; dest; subst.
            kinv_eq.
            unfold type, ilist_to_fun_m in *; simpl in *.
            do 2 f_equal.
            rewrite H0; simpl.
            rewrite <-natToWord_wordToNat with (w:= pinitRsOfsv) at 2.
            rewrite <-natToWord_plus.
            f_equal; lia.
          }
          { apply eq_sym, drainInsts_enq. }
          { rewrite e.
            find_if_inside; [pose proof (NatLib.pow2_zero iaddrSize); lia|].
            find_if_inside; [reflexivity|].
            elim n0; unfold listEnq; rewrite app_length; simpl; lia.
          }
          { pose proof (NatLib.pow2_zero iaddrSize).
            rewrite <-natToWord_wordToNat with (w:= pinitRsOfsv).
            rewrite <-natToWord_plus.
            unfold listEnq; rewrite app_length; simpl.
            replace (#pinitRsOfsv + (Datatypes.length x3 + 1))
              with (NatLib.pow2 iaddrSize) by lia.
            apply eq_sym, natToWord_pow2.
          }
        * assert (#pinitRsOfsv + Datatypes.length x3 < NatLib.pow2 iaddrSize - 1)%nat.
          { assert (#pinitRsOfsv + Datatypes.length x3 < NatLib.pow2 iaddrSize)%nat.
            { rewrite <-PeanoNat.Nat.add_assoc, PeanoNat.Nat.add_comm with (n:= Datatypes.length x) in H0.
              simpl in H0; rewrite PeanoNat.Nat.add_assoc in H0.
              destruct x; [discriminate|simpl in H0].
              destruct pinitRqv; simpl in H0;
                pose proof (wordToNat_bound pinitRqOfsv); lia.
            }
            lia.
          }
          exists (Some "pgmInit"%string); kinv_constr; kinv_eq.
          { simpl; destruct (PeanoNat.Nat.eq_dec _ _); [lia|reflexivity]. }
          { cbn; find_if_inside; [|reflexivity].
            apply wnot_zero_wones in e.
            rewrite <-natToWord_wordToNat with (w:= pinitRsOfsv) in e.
            rewrite <-natToWord_plus, wones_natToWord in e.
            apply natToWord_inj in e; lia.
          }
          { destruct x; [discriminate|].
            simpl; simpl in H; dest; subst.
            kinv_eq.
            unfold type, ilist_to_fun_m in *; simpl in *.
            do 2 f_equal.
            rewrite H0; simpl.
            rewrite <-natToWord_wordToNat with (w:= pinitRsOfsv) at 2.
            rewrite <-natToWord_plus.
            f_equal; lia.
          }
          { apply eq_sym, drainInsts_enq. }
          { find_if_inside; [lia|].
            unfold listEnq; rewrite app_length; simpl.
            find_if_inside; [lia|].
            reflexivity.
          }
          { unfold listEnq; rewrite app_length; simpl.
            rewrite <-Zmod.add_assoc.
            rewrite <-natToWord_plus.
            reflexivity.
          }

    - kinv_action_dest.
      kinv_custom procDec_inv_old.
      kinv_regmap_red; kinv_red.
      unfold type, ilist_to_fun_m in *; simpl in *.
      destruct pinitv.
      + match goal with H: true = true -> _ |- _ => specialize (H eq_refl) end;
          match goal with H: true = false -> _ |- _ => clear H end.
        kinv_custom procDec_inv_old.
        kinv_regmap_red.
        destruct x; [discriminate|].
        destruct x; [|discriminate].
        exists (Some "execSt"%string); kinv_constr; kinv_eq; kinv_finish; nofault_tac.
      + exfalso.
        match goal with H: false = false -> _ |- _ => specialize (H eq_refl) end;
          match goal with H: false = true -> _ |- _ => clear H end; kinv_red.
        destruct x as [|rq ?]; [discriminate|].
        simpl in H; dest; subst.
        simpl in H4; discriminate.
  Qed.

  Lemma pdecInlD_defs: getDefsBodies pdecInlD = nil.
  Proof. reflexivity. Qed.
  Lemma pinstD_defs: getDefsBodies pinstD = nil.
  Proof. reflexivity. Qed.

  (** L'état initial (script de Kami). *)
  Lemma thetaRD_init: thetaRD (initRegs (getRegInits pdecInlD)) (initRegs (getRegInits pinstD)).
  Proof.
    unfold thetaRD, pdecInlD, pinstD.
    kdecompose_regrel_init.
    cbn; rewrite Zmod.add_0_r.
    meq.
    exfalso; rewrite wordToNat_wzero in e.
    pose proof (NatLib.pow2_zero iaddrSize); lia.
  Qed.

  Definition RD := Rrel pdecInlD pinstD thetaRD.
  Definition rrD := rrRel specRuleD.

  Lemma stepSimD_inl: StepSim pdecInlD pinstD RD rrD.
  Proof. apply levelR_stepSim; [apply pdecInlD_defs|apply pinstD_defs|apply pdec_substepRuleMapR]. Qed.

  Lemma pdecfD_equiv: ModEquiv type typeUT pdecfD.
  Proof. unfold pdecfD; kequiv. Qed.
  Lemma pdecfD_nodup: NoDup (namesOf (getDefsBodies pdecfD)).
  Proof. apply Reflection.noDupStr_NoDup; reflexivity. Qed.
  Lemma pdecfD_inlineF: snd (inlineF pdecfD) = true.
  Proof. unfold pdecfD, ProcDecSC.pdec; kinline_compute; reflexivity. Qed.
  Lemma pdecfD_inl_eq: pdecInlD = fst (inlineF pdecfD).
  Proof.
    unfold pdecInlD, ProcDecInv.pdecInl, ProcDecInl.pdecInl, pdecfD, ProcDecSC.pdec.
    kinline_compute; reflexivity.
  Qed.

  Definition RD' := Rcomp (Rinl pdecfD pdecInlD) RD.
  Definition rrD' := rrcomp rrEq rrD.

  Lemma stepSimD: StepSim pdecfD pinstD RD' rrD'.
  Proof.
    apply stepSim_trans with (mb:= pdecInlD); [|apply stepSimD_inl].
    apply inline_stepSim; [apply pdecfD_equiv|apply pdecfD_nodup|apply pdecfD_inlineF|apply pdecfD_inl_eq].
  Qed.

  Lemma initD: RD' (initRegs (getRegInits pdecfD)) (initRegs (getRegInits pinstD)).
  Proof.
    exists (initRegs (getRegInits pdecInlD)); split.
    - apply inline_init; [apply pdecfD_inl_eq].
    - apply levelR_init, thetaRD_init.
  Qed.

  Definition RSD': RuleSet := RScomp (fun r => Some r :: nil) RSD.
  Lemma rrD'_sound: RRSound rrD' RSD'.
  Proof. apply rrcomp_sound; [apply rrEq_sound|apply rrRel_sound]. Qed.
End LevelD.

(** ** Assemblage : [p4mm = ((p4st ++ iom) ++ mm)] simule [proc] (variables dans l'ordre de [ProcMemCorrect]) *)

Section Pipeline.
  Variables (addrSize maddrSize iaddrSize instBytes dataBytes rfIdx: nat)
            (Hdb: {pdb & dataBytes = S pdb}).

  Variables (fetch: AbsFetch addrSize iaddrSize instBytes dataBytes)
            (dec: AbsDec addrSize instBytes dataBytes rfIdx)
            (exec: AbsExec addrSize instBytes dataBytes rfIdx)
            (ammio: AbsMMIO addrSize).

  Context {indexSize tagSize: nat}.
  Variables (getIndex: forall ty, fullType ty (SyntaxKind (Bit addrSize)) ->
                                  Expr ty (SyntaxKind (Bit indexSize)))
            (getTag: forall ty, fullType ty (SyntaxKind (Bit addrSize)) ->
                                Expr ty (SyntaxKind (Bit tagSize))).

  Variable (procInit: ProcInit addrSize dataBytes rfIdx)
           (memInit: MemInit maddrSize).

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
                 evalExpr epoch).

  Hypothesis
    (Hf2dpackExt:
       forall rawInst1 curPc1 nextPc1 epoch1 rawInst2 curPc2 nextPc2 epoch2,
         evalExpr rawInst1 = evalExpr rawInst2 ->
         evalExpr curPc1 = evalExpr curPc2 ->
         evalExpr nextPc1 = evalExpr nextPc2 ->
         evalExpr epoch1 = evalExpr epoch2 ->
         evalExpr (f2dPack rawInst1 curPc1 nextPc1 epoch1) =
         evalExpr (f2dPack rawInst2 curPc2 nextPc2 epoch2)).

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

  (** Les modules de [ProcMemCorrect]. *)
  Definition p4stP :=
    ProcMemCorrect.p4st fetch dec exec getIndex getTag procInit
                        f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch
                        d2ePack d2eOpType d2eDst d2eAddr d2eByteEn d2eVal1 d2eVal2
                        d2eRawInst d2eCurPc d2eNextPc d2eEpoch
                        e2wPack e2wDecInst e2wVal.
  Definition iomP := ProcMemCorrect.iom addrSize dataBytes.
  Definition p4stfP :=
    ProcMemCorrect.p4stf fetch dec exec getIndex getTag procInit
                         f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch
                         d2ePack d2eOpType d2eDst d2eAddr d2eByteEn d2eVal1 d2eVal2
                         d2eRawInst d2eCurPc d2eNextPc d2eEpoch
                         e2wPack e2wDecInst e2wVal.
  Definition pinstP := ProcMemCorrect.pinst fetch dec exec procInit.
  Definition mmP := ProcMemCorrect.mm Hdb ammio memInit.
  Definition p4mmaP :=
    ProcMemCorrect.p4mma Hdb fetch dec exec ammio getIndex getTag procInit memInit
                         f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch
                         d2ePack d2eOpType d2eDst d2eAddr d2eByteEn d2eVal1 d2eVal2
                         d2eRawInst d2eCurPc d2eNextPc d2eEpoch
                         e2wPack e2wDecInst e2wVal.
  Definition scmmP := ProcMemCorrect.scmm Hdb fetch dec exec ammio procInit memInit.
  Definition procP := projT1 (scmmInl Hdb fetch dec exec ammio procInit memInit).

  (** Le niveau ABC instancié. *)
  Definition p4stABC :=
    p4stC fetch dec exec d2ePack d2eOpType d2eDst d2eAddr d2eByteEn d2eVal1 d2eVal2
          d2eRawInst d2eCurPc d2eNextPc d2eEpoch e2wPack e2wDecInst e2wVal procInit
          getIndex getTag f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch.
  Definition pdecABC := pdecC fetch dec exec procInit.
  Definition RABCP :=
    RABC' fetch dec exec d2ePack d2eOpType d2eDst d2eAddr d2eByteEn d2eVal1 d2eVal2
          d2eRawInst d2eCurPc d2eNextPc d2eEpoch e2wPack e2wDecInst e2wVal procInit
          getIndex getTag f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch.
  Definition rrABCP :=
    rrABC' fetch dec d2ePack procInit getIndex getTag f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch.
  Definition RSABCP :=
    RSABC fetch dec d2ePack procInit getIndex getTag f2dPack f2dRawInst f2dCurPc f2dNextPc f2dEpoch.

  Lemma p4stP_eq: p4stP = p4stABC.
  Proof. reflexivity. Qed.

  Lemma stepSimABCP: StepSim p4stABC pdecABC RABCP rrABCP.
  Proof. apply stepSimABC; assumption. Qed.

  (** Le niveau D instancié. *)
  Definition pdecfP := pdecfD fetch dec exec procInit.
  Definition pinstDP := pinstD fetch dec exec procInit.
  Definition RDP := RD' fetch dec exec procInit.
  Definition rrDP := rrD'.

  Lemma pinstP_eq: pinstP = pinstDP.
  Proof. reflexivity. Qed.

  (** Levée du niveau ABC à travers [++ iom] : [p4stf = p4st ++ iom] simule [pdec ++ iom = pdecf]. *)
  Lemma p4stfP_eq: p4stfP = (p4stABC ++ iomP)%kami.
  Proof. reflexivity. Qed.
  Lemma pdecfP_eq: pdecfP = (pdecABC ++ iomP)%kami.
  Proof. reflexivity. Qed.

  Lemma RABCP_regs: forall o s, RABCP o s -> M.KeysSubset s (namesOf (getRegInits pdecABC)).
  Proof.
    intros o s H; eapply Rcomp_regs; [|exact H].
    intros s1 t H1; eapply Rcomp_regs; [|exact H1].
    intros; eapply Rlev_regs; [|eassumption].
    unfold pdecC, ProcThreeStDec.pdec; kvr.
  Qed.

  Definition RABCm := Rmod p4stABC pdecABC iomP RABCP.
  Definition rrABCm := rrMod p4stABC rrABCP.

  Lemma stepSimABCm: StepSim (p4stABC ++ iomP)%kami (pdecABC ++ iomP)%kami RABCm rrABCm.
  Proof.
    apply modular_stepSim with (R:= RABCP) (rr:= rrABCP);
      unfold p4stABC, pdecABC, iomP, p4stC, pdecC, ProcMemCorrect.iom.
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
    - exact RABCP_regs.
    - exact stepSimABCP.
  Qed.

  Lemma initABCm: RABCm (initRegs (getRegInits (p4stABC ++ iomP)%kami)) (initRegs (getRegInits (pdecABC ++ iomP)%kami)).
  Proof.
    apply modular_init; unfold p4stABC, pdecABC, iomP, p4stC, pdecC, ProcMemCorrect.iom.
    - kdisj_regs_ex 0.
    - kdisj_regs_ex 0.
    - apply initABC.
  Qed.

  Definition RABCD := Rcomp RABCm RDP.
  Definition rrABCD := rrcomp rrABCm rrDP.

  Lemma stepSimABCD: StepSim p4stfP pinstP RABCD rrABCD.
  Proof.
    rewrite p4stfP_eq, pinstP_eq.
    apply stepSim_trans with (mb:= pdecfP); [rewrite pdecfP_eq; exact stepSimABCm|apply stepSimD].
  Qed.

  Lemma initABCD: RABCD (initRegs (getRegInits p4stfP)) (initRegs (getRegInits pinstP)).
  Proof.
    rewrite p4stfP_eq, pinstP_eq.
    exists (initRegs (getRegInits pdecfP)); split.
    - rewrite pdecfP_eq; apply initABCm.
    - apply initD.
  Qed.

  (** Levée à travers [++ mm] : [p4mma = p4stf ++ mm] simule [pinst ++ mm = scmm]. *)
  Lemma p4mmaP_eq: p4mmaP = (p4stfP ++ mmP)%kami.
  Proof. reflexivity. Qed.
  Lemma scmmP_eq: scmmP = (pinstP ++ mmP)%kami.
  Proof. reflexivity. Qed.

  Lemma RABCD_regs: forall o s, RABCD o s -> M.KeysSubset s (namesOf (getRegInits pinstP)).
  Proof.
    intros o s H; eapply Rcomp_regs; [|exact H].
    intros s1 t H1; eapply Rcomp_regs; [|exact H1].
    intros; eapply Rrel_regs; [|eassumption].
    unfold pinstD, ProcDecSC.pinst; kvr.
  Qed.

  Definition RABCDm := Rmod p4stfP pinstP mmP RABCD.
  Definition rrABCDm := rrMod p4stfP rrABCD.

  Lemma stepSimABCDm: StepSim (p4stfP ++ mmP)%kami (pinstP ++ mmP)%kami RABCDm rrABCDm.
  Proof.
    apply modular_stepSim with (R:= RABCD) (rr:= rrABCD);
      unfold p4stfP, pinstP, mmP, ProcMemCorrect.p4stf, ProcMemCorrect.pinst, ProcMemCorrect.mm.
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
    - exact RABCD_regs.
    - exact stepSimABCD.
  Qed.

  Lemma initABCDm: RABCDm (initRegs (getRegInits (p4stfP ++ mmP)%kami)) (initRegs (getRegInits (pinstP ++ mmP)%kami)).
  Proof.
    apply modular_init; unfold p4stfP, pinstP, mmP, ProcMemCorrect.p4stf, ProcMemCorrect.pinst, ProcMemCorrect.mm.
    - kdisj_regs_ex 0.
    - kdisj_regs_ex 0.
    - apply initABCD.
  Qed.

  (** Inlining final : [scmm] vers [proc = projT1 scmmInl]. *)
  Lemma scmmP_equiv: ModEquiv type typeUT scmmP.
  Proof. unfold scmmP; kequiv. Qed.
  Lemma scmmP_nodup: NoDup (namesOf (getDefsBodies scmmP)).
  Proof. apply Reflection.noDupStr_NoDup; reflexivity. Qed.
  Lemma scmmP_inlineF: snd (inlineF scmmP) = true.
  Proof. unfold scmmP, ProcMemCorrect.scmm; kinline_compute; reflexivity. Qed.
  Lemma procP_inl_eq: procP = fst (inlineF scmmP).
  Proof.
    unfold procP, SCMMInl.scmmInl, scmmP, ProcMemCorrect.scmm.
    kinline_compute; reflexivity.
  Qed.

  Definition RtotalP := Rcomp RABCDm (Rinl scmmP procP).
  Definition rrtotalP := rrcomp rrABCDm rrEq.

  Theorem pipeline_stepSim: StepSim p4mmaP procP RtotalP rrtotalP.
  Proof.
    rewrite p4mmaP_eq.
    apply stepSim_trans with (mb:= scmmP); [rewrite scmmP_eq; exact stepSimABCDm|].
    apply inline_stepSim; [apply scmmP_equiv|apply scmmP_nodup|apply scmmP_inlineF|apply procP_inl_eq].
  Qed.

  Theorem pipeline_init: RtotalP (initRegs (getRegInits p4mmaP)) (initRegs (getRegInits procP)).
  Proof.
    rewrite p4mmaP_eq.
    exists (initRegs (getRegInits scmmP)); split.
    - rewrite scmmP_eq; apply initABCDm.
    - apply inline_init; [apply procP_inl_eq].
  Qed.

  (** L'ensemble de règles de la chaîne. *)
  Definition RStotalP: RuleSet :=
    RScomp (RSmod p4stfP (RScomp (RSmod p4stABC RSABCP) RSD'))
           (fun r => Some r :: nil).

  Theorem pipeline_rules: RRSound rrtotalP RStotalP.
  Proof.
    apply rrcomp_sound; [|apply rrEq_sound].
    apply rrMod_sound; apply rrcomp_sound; [apply rrMod_sound; apply rrABC'_sound|apply rrD'_sound].
  Qed.
End Pipeline.

(** ** Instanciation : le processeur [KamiProc.p4mm] (extrait en Verilog) et sa spécification [KamiProc.proc] *)

Local Open Scope Z_scope.
Local Notation nwidth := (Z.to_nat width).

(** L'extensionnalite de l'emballage [f2dPackI] (le script de [ProcMemCorrect.p4mm_correct]), prouvee avec des tailles
    abstraites : avec [nwidth] concret, [simpl] reduirait [nwidth] dans le but et plus dans les hypotheses. *)
Lemma f2dPackI_ext:
  forall addrSize instBytes
         (rawInst1: Expr type (SyntaxKind (Data instBytes))) (curPc1 nextPc1: Expr type (SyntaxKind (Pc addrSize)))
         (epoch1: Expr type (SyntaxKind Bool))
         (rawInst2: Expr type (SyntaxKind (Data instBytes))) (curPc2 nextPc2: Expr type (SyntaxKind (Pc addrSize)))
         (epoch2: Expr type (SyntaxKind Bool)),
    evalExpr rawInst1 = evalExpr rawInst2 ->
    evalExpr curPc1 = evalExpr curPc2 ->
    evalExpr nextPc1 = evalExpr nextPc2 ->
    evalExpr epoch1 = evalExpr epoch2 ->
    evalExpr (f2dPackI rawInst1 curPc1 nextPc1 epoch1) = evalExpr (f2dPackI rawInst2 curPc2 nextPc2 epoch2).
Proof.
  intros.
  simpl; unfold ilist_to_fun_m; simpl.
  rewrite H, H0, H1, H2.
  reflexivity.
Qed.

Section Concrete.
  Context {instrMemSizeLg memSizeLg: Z}.
  Hypothesis (Hiaddr: 3 <= instrMemSizeLg <= 30).
  Variables (memInit: MemInit (Z.to_nat memSizeLg))
            (rv32MMIO: AbsMMIO nwidth).

  Definition p4mm := KamiProc.p4mm Hiaddr memInit rv32MMIO.
  Definition proc := KamiProc.proc Hiaddr memInit rv32MMIO.

  (** La relation d'états [p4mm] ↔ [proc] (mêmes paramètres que [ProcMemCorrect.p4mm]). *)
  Definition PipeRel: RegsT -> RegsT -> Prop :=
    RtotalP (existT _ _ eq_refl)
            (IsaRv32.rv32Fetch _ _ (width_inst_valid Hiaddr)) (IsaRv32.rv32Dec _) (IsaRv32.rv32Exec _)
            rv32MMIO getBTBIndex getBTBTag procInit memInit
            (@f2dPackI _ _) (@f2dRawInstI _ _) (@f2dCurPcI _ _) (@f2dNextPcI _ _) (@f2dEpochI _ _)
            (@d2ePackI _ _ _ _ _) (@d2eOpTypeI _ _ _ _ _) (@d2eDstI _ _ _ _ _) (@d2eAddrI _ _ _ _ _)
            (@d2eByteEnI _ _ _ _ _) (@d2eVal1I _ _ _ _ _) (@d2eVal2I _ _ _ _ _)
            (@d2eRawInstI _ _ _ _ _) (@d2eCurPcI _ _ _ _ _) (@d2eNextPcI _ _ _ _ _)
            (@d2eEpochI _ _ _ _ _) (@e2wPackI _ _ _ _ _) (@e2wDecInstI _ _ _ _ _) (@e2wValI _ _ _ _ _).
  Definition PipeRR: AnnotT -> AnnotT -> Prop :=
    rrtotalP (IsaRv32.rv32Fetch _ _ (width_inst_valid Hiaddr)) (IsaRv32.rv32Dec _) (IsaRv32.rv32Exec _)
             getBTBIndex getBTBTag procInit
             (@f2dPackI _ _) (@f2dRawInstI _ _) (@f2dCurPcI _ _) (@f2dNextPcI _ _) (@f2dEpochI _ _)
             (@d2ePackI _ _ _ _ _) (@d2eOpTypeI _ _ _ _ _) (@d2eDstI _ _ _ _ _) (@d2eAddrI _ _ _ _ _)
             (@d2eByteEnI _ _ _ _ _) (@d2eVal1I _ _ _ _ _) (@d2eVal2I _ _ _ _ _)
             (@d2eRawInstI _ _ _ _ _) (@d2eCurPcI _ _ _ _ _) (@d2eNextPcI _ _ _ _ _)
             (@d2eEpochI _ _ _ _ _) (@e2wPackI _ _ _ _ _) (@e2wDecInstI _ _ _ _ _) (@e2wValI _ _ _ _ _).
  Definition PipeRS: RuleSet :=
    RStotalP (IsaRv32.rv32Fetch _ _ (width_inst_valid Hiaddr)) (IsaRv32.rv32Dec _) (IsaRv32.rv32Exec _)
             getBTBIndex getBTBTag procInit
             (@f2dPackI _ _) (@f2dRawInstI _ _) (@f2dCurPcI _ _) (@f2dNextPcI _ _) (@f2dEpochI _ _)
             (@d2ePackI _ _ _ _ _) (@d2eOpTypeI _ _ _ _ _) (@d2eDstI _ _ _ _ _) (@d2eAddrI _ _ _ _ _)
             (@d2eByteEnI _ _ _ _ _) (@d2eVal1I _ _ _ _ _) (@d2eVal2I _ _ _ _ _)
             (@d2eRawInstI _ _ _ _ _) (@d2eCurPcI _ _ _ _ _) (@d2eNextPcI _ _ _ _ _)
             (@d2eEpochI _ _ _ _ _) (@e2wPackI _ _ _ _ _) (@e2wDecInstI _ _ _ _ _) (@e2wValI _ _ _ _ _).

  (** (b) Simulation par pas : tout pas de [p4mm] depuis un état relié est simulé par un pas de [proc]. *)
  Theorem p4mm_proc_stepSim: StepSim p4mm proc PipeRel PipeRR.
  Proof.
    unfold p4mm, proc, PipeRel, PipeRR, KamiProc.p4mm, KamiProc.proc, KamiProc.procInl, pprocInl, ProcMemCorrect.p4mm.
    apply pipeline_stepSim; auto; apply f2dPackI_ext.
  Qed.

  Theorem p4mm_proc_init: PipeRel (initRegs (getRegInits p4mm)) (initRegs (getRegInits proc)).
  Proof.
    unfold p4mm, proc, PipeRel, KamiProc.p4mm, KamiProc.proc, KamiProc.procInl, pprocInl, ProcMemCorrect.p4mm.
    apply pipeline_init; auto; try apply f2dPackI_ext.
  Qed.

  Theorem PipeRR_sound: RRSound PipeRR PipeRS.
  Proof. apply pipeline_rules. Qed.

  (** (a) Toute trace de [p4mm] est reliée à une trace équivalente de [proc], états compris. *)
  Theorem p4mm_behavior_rel:
    forall o t, Behavior p4mm o t ->
      exists s t', Behavior proc s t' /\ equivalentLabelSeq (liftToMap1 (@idElementwise _)) t t' /\
                   PipeRel o s /\ Forall2 PipeRR (map annot t) (map annot t').
  Proof. apply stepSim_behavior; [apply p4mm_proc_stepSim|apply p4mm_proc_init]. Qed.

  Theorem p4mm_reachable_rel:
    forall o, reachable o p4mm -> exists s, PipeRel o s /\ reachable s proc.
  Proof.
    intros o [t Hb].
    destruct (p4mm_behavior_rel Hb) as [s [t' [Hb' [_ [HR _]]]]].
    exists s; split; [exact HR|exists t'; exact Hb'].
  Qed.

  (** (b) détaillé : le pas de [proc] et sa règle. *)
  Theorem p4mm_step_rel:
    forall o s u l, PipeRel o s -> Step p4mm o u l ->
      exists u' l', Step proc s u' l' /\ eqvLabel l l' /\ PipeRel (M.union u o) (M.union u' s) /\
                    match annot l with
                    | Some (Some r) => exists sr, annot l' = Some sr /\ In sr (PipeRS r)
                    | Some None => annot l' = Some None
                    | None => annot l' = None
                    end.
  Proof. apply stepSim_rules with (rr:= PipeRR); [apply p4mm_proc_stepSim|apply PipeRR_sound]. Qed.

  (** La table des règles : quelle règle de [proc] une règle de [p4mm] déclenche. *)
  Definition specRule (r: string): list (option string) :=
    if String.eqb r "wbNm"%string then Some "execNm"%string :: nil
    else if String.eqb r "wbNmZ"%string then Some "execNmZ"%string :: nil
    else if String.eqb r "reqLdF"%string then Some "execLdF"%string :: nil
    else if String.eqb r "reqStF"%string then Some "execStF"%string :: nil
    else if String.eqb r "irqSample"%string then Some "irqSample"%string :: nil
    else if String.eqb r "processLd"%string then Some "execLd"%string :: Some "execLdZ"%string :: Some "pgmInit"%string :: Some "pgmInitEnd"%string :: nil
    else if String.eqb r "processSt"%string then Some "execSt"%string :: nil
    else None :: nil.

  Theorem PipeRS_table: forall r, In r (namesOf (getRules p4mm)) -> PipeRS r = specRule r.
  Proof.
    intros r Hin.
    vm_compute in Hin.
    repeat (destruct Hin as [Hin|Hin]; [subst r; vm_compute; reflexivity|]).
    contradiction.
  Qed.
End Concrete.
