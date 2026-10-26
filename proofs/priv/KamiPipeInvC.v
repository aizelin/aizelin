(** * T14.4 (2 bis) : deux invariants de progrès sur [p3stInl] (pipeline à trois étages inliné), style Kami

    Les invariants publics de Kami ([ProcThreeStInv]) disent qu'une instruction Ld/Nm en vol a son drapeau de tableau
    de bord levé ; le progrès demande la réciproque : un drapeau levé désigne une instruction Ld/Nm en vol (dans d2e,
    dans e2w ou en attente mémoire), sinon le décodage pourrait bloquer à jamais. Et l'instruction en attente mémoire
    est un Ld ou un St (pour choisir [repLd]/[repLdZ]/[repSt]). Même squelette de preuve que Kami
    ([kinvert], [kinv_dest_custom]) ; aucun patch de Kami. *)

From Coq Require Import Bool String List.
Require Import Kami.Lib.CommonTactics Kami.Lib.ilist Kami.Lib.Word.
Require Import Kami.Lib.Struct Kami.Lib.FMap Kami.Lib.StringEq Kami.Lib.Indexer.
Require Import Kami.Syntax Kami.Semantics Kami.SemFacts Kami.RefinementFacts Kami.Renaming Kami.Wf.
Require Import Kami.Inline Kami.InlineFacts Kami.Decomposition Kami.ModularFacts Kami.Notations Kami.Tactics.
Require Import Kami.PrimFifo.
Require Import Kami.Ex.MemTypes Kami.Ex.MemAsync Kami.Ex.NativeFifo.
Require Import Kami.Ex.SC Kami.Ex.ProcDec Kami.Ex.ProcThreeStage Kami.Ex.ProcThreeStInl Kami.Ex.ProcThreeStInv.
Require Import Eqdep ProofIrrelevance.

Set Implicit Arguments.

Section ProgInv.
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

  Definition p3stInl := ProcThreeStInv.p3stInl
                          fetch dec exec
                          d2ePack d2eOpType d2eDst d2eAddr d2eByteEn d2eVal1 d2eVal2
                          d2eRawInst d2eCurPc d2eNextPc d2eEpoch
                          e2wPack e2wDecInst e2wVal init.

  (** La valeur par défaut d'un vecteur, lue en un indice quelconque, est la valeur par défaut de l'élément. *)
  Lemma mapVec_replicate {A B: Type} (f: A -> B) (v: A) n: mapVec f (replicate v n) = replicate (f v) n.
  Proof. induction n; simpl; [reflexivity | rewrite IHn; reflexivity]. Qed.

  Lemma evalVec_replicate {A: Type} (v: A) n (w: word n): evalVec (replicate v n) w = v.
  Proof. induction n; simpl; [reflexivity | destruct (whd w); apply IHn]. Qed.

  (** Les trois types d'opérations sont deux à deux distincts (mots de 2 bits ; [congruence] ne le voit pas seul). *)
  Lemma opLd_opSt: opLd <> opSt.
  Proof. intro H; apply (f_equal (@wordToNat _)) in H; vm_compute in H; discriminate. Qed.
  Lemma opLd_opNm: opLd <> opNm.
  Proof. intro H; apply (f_equal (@wordToNat _)) in H; vm_compute in H; discriminate. Qed.
  Lemma opSt_opNm: opSt <> opNm.
  Proof. intro H; apply (f_equal (@wordToNat _)) in H; vm_compute in H; discriminate. Qed.

  (** [inFlight i fullv eltv] : l'étage est occupé par un Ld/Nm de destination [i]. *)
  Definition inFlight (i: fullType type (SyntaxKind (Bit rfIdx))) (fullv: fullType type (SyntaxKind Bool))
             (eltv: fullType type (SyntaxKind d2eElt)) :=
    fullv = true /\ (evalExpr (d2eOpType _ eltv) = opLd \/ evalExpr (d2eOpType _ eltv) = opNm) /\ evalExpr (d2eDst _ eltv) = i.

  Definition p3st_prog_inv_body
             (d2efullv: fullType type (SyntaxKind Bool))
             (d2eeltv: fullType type (SyntaxKind d2eElt))
             (e2wfullv: fullType type (SyntaxKind Bool))
             (e2weltv: fullType type (SyntaxKind e2wElt))
             (stallv: fullType type (SyntaxKind Bool))
             (stalledv: fullType type (SyntaxKind d2eElt))
             (sbv: fullType type (SyntaxKind (Vector Bool rfIdx))) :=
    (forall i, sbv i = true ->
               inFlight i d2efullv d2eeltv \/
               inFlight i e2wfullv (evalExpr (e2wDecInst _ e2weltv)) \/
               inFlight i stallv stalledv) /\ (stallv = true -> evalExpr (d2eOpType _ stalledv) = opLd \/ evalExpr (d2eOpType _ stalledv) = opSt).

  Record p3st_prog_inv (o: RegsT) : Prop :=
    { sbv7 : fullType type (SyntaxKind (Vector Bool rfIdx));
      Hsbv7 : M.find "sbFlags"%string o = Some (existT _ _ sbv7);

      d2eeltv7 : fullType type (SyntaxKind d2eElt);
      Hd2eeltv7 : M.find "d2e"--"elt"%string o = Some (existT _ _ d2eeltv7);
      d2efullv7 : fullType type (SyntaxKind Bool);
      Hd2efullv7 : M.find "d2e"--"full"%string o = Some (existT _ _ d2efullv7);

      e2weltv7 : fullType type (SyntaxKind e2wElt);
      He2weltv7 : M.find "e2w"--"elt"%string o = Some (existT _ _ e2weltv7);
      e2wfullv7 : fullType type (SyntaxKind Bool);
      He2wfullv7 : M.find "e2w"--"full"%string o = Some (existT _ _ e2wfullv7);

      stallv7 : fullType type (SyntaxKind Bool);
      Hstallv7 : M.find "stall"%string o = Some (existT _ _ stallv7);
      stalledv7 : fullType type (SyntaxKind d2eElt);
      Hstalledv7 : M.find "stalled"%string o = Some (existT _ _ stalledv7);

      Hinv7 : p3st_prog_inv_body d2efullv7 d2eeltv7 e2wfullv7 e2weltv7 stallv7 stalledv7 sbv7 }.

  #[local] Hint Unfold p3st_prog_inv_body inFlight : InvDefs.

  Ltac prog_inv_old :=
    repeat match goal with
           | [H: p3st_prog_inv _ |- _] => destruct H
           end;
    kinv_red.

  Ltac prog_inv_new :=
    econstructor;
    try (findReify; (reflexivity || eassumption); fail);
    kregmap_clear;
    kinv_red;
    repeat (match goal with | [ |- _ /\ _ ] => split end);
    try eassumption; intros; try reflexivity.

  Ltac d2e_abs_tac :=
    try rewrite Hd2eOpType in *;
    try rewrite Hd2eDst in *;
    try rewrite Hd2eAddr in *;
    try rewrite Hd2eByteEn in *;
    try rewrite Hd2eVal1 in *;
    try rewrite Hd2eVal2 in *;
    try rewrite Hd2eRawInst in *;
    try rewrite Hd2eCurPc in *;
    try rewrite Hd2eNextPc in *;
    try rewrite Hd2eEpoch in *;
    try rewrite He2wDecInst in *;
    try rewrite He2wVal in *.

  (** Deux types d'opération différents pour la même instruction : contradiction par calcul (les constantes arrivent
      tantôt pliées, tantôt dépliées en littéraux de mots, [congruence] ne les relie pas). *)
  Ltac op_clash :=
    match goal with
    | [H1: ?t = ?c1, H2: ?t = ?c2 |- _] =>
      let E := fresh "E" in
      assert (E: c1 = c2) by (rewrite <- H1; exact H2);
      apply (f_equal (@wordToNat _)) in E; vm_compute in E; discriminate E
    end.

  (** Clôture : les drapeaux après [sbInsert]/[sbRemove] sont [if weq i dst then _ else sbv i] ; on sépare les cas,
      on instancie l'hypothèse d'induction et on choisit le témoin. *)
  Ltac prog_solve :=
    intros;
    repeat match goal with
           | [ H: false = orb _ _ |- _ ] => symmetry in H
           | [ H: true = orb _ _ |- _ ] => symmetry in H
           | [ H: false = (if weq _ _ then _ else _) |- _ ] => symmetry in H
           | [ H: true = (if weq _ _ then _ else _) |- _ ] => symmetry in H
           | [ H: false = negb _ |- _ ] => symmetry in H
           | [ H: true = negb _ |- _ ] => symmetry in H
           | [ H: negb _ = true |- _ ] => apply negb_true_iff in H
           | [ H: negb _ = false |- _ ] => apply negb_false_iff in H
           | [ H: orb _ _ = true |- _ ] => apply orb_true_iff in H; destruct H
           | [ H: orb _ _ = false |- _ ] => apply orb_false_iff in H; destruct H
           | [ H: (if weq ?a ?b then _ else _) = _ |- _ ] => destruct (weq a b); subst
           | [ H: forall i, ?sb i = true -> _, Hi: ?sb ?j = true |- _ ] => specialize (H _ Hi)
           | [ H: ?x = true -> _, Hx: ?x = true |- _ ] => specialize (H Hx)
           | [ H: _ \/ _ |- _ ] => destruct H
           | [ H: _ /\ _ |- _ ] => destruct H
           end;
    unfold inFlight in *;
    pose proof opLd_opSt; pose proof opLd_opNm; pose proof opSt_opNm;
    unfold opLd, opSt, opNm in *;
    try discriminate; try congruence; try op_clash;
    intuition (subst; try discriminate; try congruence; try op_clash; eauto).

  Ltac prog_inv_tac := prog_inv_old; prog_inv_new; d2e_abs_tac; prog_solve.

  Lemma p3st_prog_inv_ok':
    forall init n ll,
      init = initRegs (getRegInits p3stInl) ->
      Multistep p3stInl init n ll ->
      p3st_prog_inv n.
  Proof using Hd2eOpType Hd2eDst Hd2eAddr Hd2eByteEn Hd2eVal1 Hd2eVal2 Hd2eRawInst Hd2eCurPc Hd2eNextPc Hd2eEpoch He2wDecInst He2wVal.
    induction 2.

    - prog_inv_old.
      unfold getRegInits, p3stInl, ProcThreeStInv.p3stInl, ProcThreeStInl.p3stInl, projT1.
      prog_inv_new; simpl in *; kinv_simpl; try (intros; discriminate).
      all: try (intros; match goal with [H: _ = true |- _] => rewrite ?mapVec_replicate, ?evalVec_replicate in H; simpl in H; discriminate end).

    - kinvert; [mred | mred | kinv_dest_custom prog_inv_tac ..].
  Qed.

  Lemma p3st_prog_inv_ok:
    forall o, reachable o p3stInl -> p3st_prog_inv o.
  Proof using Hd2eOpType Hd2eDst Hd2eAddr Hd2eByteEn Hd2eVal1 Hd2eVal2 Hd2eRawInst Hd2eCurPc Hd2eNextPc Hd2eEpoch He2wDecInst He2wVal.
    intros; inv H; inv H0.
    eapply p3st_prog_inv_ok'; eauto.
  Qed.
End ProgInv.
