(** * T14.4 (3) : le pipeline [p4mm] retire toujours une instruction en un nombre borné de pas

    Depuis tout état atteignable de [p4mm], une suite de pas est constructible dont le dernier déclenche une règle
    « retirante » ([wbNm], [wbNmZ], [reqLdF], [reqStF], [processLd], [processSt]), celle que
    [KamiPipeRelD.p4mm_step_rel] lit dans [proc] comme une règle d'exécution ([specRule] : execNm, execNmZ, execLdF,
    execStF, execLd/execLdZ/pgmInit/pgmInitEnd, execSt) ; en phase d'exécution ([pinit = true]) la suite compte au
    plus onze pas de service avant le pas retirant.

    Méthode : une mesure [Phi] sur treize valeurs de l'état (phase, longueurs des files mémoire, drapeaux des FIFO
    d'étage, époques) ; une stratégie qui choisit la règle selon l'état (requête mémoire en file → la mémoire la
    sert ; réponse en file → [rep*] ; correction du pc en attente → [modifyPc] ; e2w plein → écriture ou requête ;
    d2e plein → exécution ; f2d plein → décodage ; sinon fetch) ; chaque pas non retirant fait décroître [Phi]
    ([KamiPipeStep.*_firesE] donne l'état suivant) et les invariants ([KamiPipeInv.p4mm_kinv], [reachable_kinds])
    garantissent que la règle choisie est tirable. *)

From Coq Require Import Bool String List ZArith Lia.
Require Import Kami.Lib.CommonTactics Kami.Lib.ilist Kami.Lib.Word.
Require Import Kami.Lib.Struct Kami.Lib.FMap Kami.Lib.StringEq Kami.Lib.Indexer.
Require Import Kami.Syntax Kami.Semantics Kami.SemFacts Kami.Notations Kami.Tactics.
Require Import Kami.PrimFifo Kami.PrimBram.
Require Import Kami.Ex.MemTypes Kami.Ex.MemAsync Kami.Ex.NativeFifo.
Require Import Kami.Ex.SC Kami.Ex.IsaRv32 Kami.Ex.ProcThreeStage Kami.Ex.ProcFetch Kami.Ex.ProcFetchDecode.
Require Import Kami.Ex.ProcMemCorrect.
Require Import processor.KamiProc.
Require Import processor.KamiPipeRel processor.KamiPipeRelD.
Require Import processor.KamiPipeStep processor.KamiPipeInv.
Import ListNotations.

Local Notation nwidth := (Z.to_nat width).
Local Open Scope nat_scope.

Section Prog.
  Context {instrMemSizeLg memSizeLg: Z}.
  Hypothesis (Hiaddr: (3 <= instrMemSizeLg <= 30)%Z).
  Variables (memInit: MemInit (Z.to_nat memSizeLg))
            (rv32MMIO: AbsMMIO nwidth).

  Definition p4mm := KamiProc.p4mm Hiaddr memInit rv32MMIO.
  Definition proc := KamiProc.proc Hiaddr memInit rv32MMIO.
  Local Notation niaddr := (Z.to_nat instrMemSizeLg).

  (** Notations des instances concrètes (celles de [KamiPipeStep]). *)
  Local Notation exec := (IsaRv32.rv32Exec nwidth).
  Local Notation dec := (IsaRv32.rv32Dec nwidth).
  Local Notation d2eEltK := (Struct (@d2eEltI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx)).
  Local Notation e2wEltK := (Struct (@e2wEltI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx)).
  Local Notation e2wDecInst := (@e2wDecInstI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eOpType := (@d2eOpTypeI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eDst := (@d2eDstI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eAddr := (@d2eAddrI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eEpoch := (@d2eEpochI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eCurPc := (@d2eCurPcI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eRawInst := (@d2eRawInstI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation rfK := (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)).
  Local Notation sbK := (SyntaxKind (Vector Bool rv32RfIdx)).
  Local Notation pcK := (SyntaxKind (Pc nwidth)).
  Local Notation instK := (SyntaxKind (Data rv32InstBytes)).
  Local Notation rqK := (NativeFifo.listEltK (Struct (MemAsync.RqFromProc nwidth rv32DataBytes)) type).
  Local Notation rsK := (NativeFifo.listEltK (Struct (MemAsync.RsToProc rv32DataBytes)) type).
  Local Notation rsT := (fullType type (SyntaxKind (Struct (MemAsync.RsToProc rv32DataBytes)))).
  Local Notation RqS := (MemAsync.RqFromProc nwidth rv32DataBytes).
  Local Notation ofsK := (SyntaxKind (Bit niaddr)).
  Local Notation rvK := (PrimBram.bramReadValK (Data rv32InstBytes) type).
  Local Notation f2dK := (SyntaxKind (Struct (@f2dEltI nwidth rv32InstBytes))).
  Local Notation f2dEpoch := (@f2dEpochI nwidth rv32InstBytes type).
  Local Notation f2dRawInst := (@f2dRawInstI nwidth rv32InstBytes type).
  Local Notation VB := (Var type (SyntaxKind Bool)).
  Local Notation VO := (Var type ofsK).
  Local Notation V2 := (Var type (SyntaxKind (Bit 2))).
  Local Notation e2wEp e := (evalExpr (d2eEpoch (evalExpr (e2wDecInst e)))).
  Local Notation d2eEp d := (evalExpr (d2eEpoch d)).
  Local Notation FE := (KamiPipeStep.firesE Hiaddr memInit rv32MMIO).
  Local Notation PR := (PipeRel Hiaddr memInit rv32MMIO).
  Local Notation FR := (KamiPipeStep.fires Hiaddr memInit rv32MMIO).

  (** ** La mesure *)

  (** Coût du fetch quand f2d est vide : lecture du cache en attente ou non, pc modifié depuis ou non. *)
  Definition fetchCost (rvS pcu: bool) : nat := if rvS then (if pcu then 3 else 1) else 2.
  (** f2d : décodage, exécution, requête ; sinon fetch d'abord. *)
  Definition phiF (f2df rvS pcu: bool) : nat := if f2df then 3 else fetchCost rvS pcu + 3.
  (** d2e : exécution puis (bonne époque) écriture ou requête, ou (mauvaise époque) abandon puis la suite. *)
  Definition phiD (d2ef cd f2df rvS pcu: bool) : nat :=
    if d2ef then (if cd then 2 else 2 + phiF f2df rvS pcu) else phiF f2df rvS pcu.
  (** e2w : (bonne époque) au plus une requête avant le retrait, ou (mauvaise époque) abandon puis la suite. *)
  Definition phiE (e2wf ce d2ef cd f2df rvS pcu: bool) : nat :=
    if e2wf then (if ce then 1 else 1 + phiD d2ef cd f2df rvS pcu) else phiD d2ef cd f2df rvS pcu.
  (** Correction du pc en attente : [modifyPc], abandon des éléments en vol (tous de mauvaise époque), fetch (le pc
      vient de changer), décodage, exécution, requête. *)
  Definition phiW (e2wf d2ef rvS: bool) : nat :=
    1 + (if e2wf then 1 else 0) + (if d2ef then 2 else 0) + (if rvS then 3 else 2) + 3.
  (** Phase d'exécution. *)
  Definition phiRun (inqN outqN: nat) (w2df e2wf ce d2ef cd f2df rvS pcu: bool) : nat :=
    match inqN with
    | S _ => O
    | O => match outqN with
           | S _ => 1 + Nat.max (phiE e2wf ce d2ef cd f2df rvS pcu) (phiW e2wf d2ef rvS)
           | O => if w2df then phiW e2wf d2ef rvS else phiE e2wf ce d2ef cd f2df rvS pcu
           end
    end.
  (** Phase de chargement : requête en file → la mémoire la sert ; réponse en file → [pgmInitRs*] ; sinon
      [pgmInitRq*] (une requête de plus). *)
  Definition phiInit (inqN outqN: nat) : nat :=
    match inqN with S _ => O | O => match outqN with O => 2 | S n => 3 + n end end.
  Definition Phi (pinit: bool) (inqN outqN: nat) (w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu: bool) : nat :=
    if pinit then phiRun inqN outqN w2df e2wf (Bool.eqb e2wEp eev) d2ef (Bool.eqb d2eEp eev) f2df rvS pcu
    else 12 + phiInit inqN outqN.

  Lemma phiRun_bound: forall inqN outqN w2df e2wf ce d2ef cd f2df rvS pcu,
      phiRun inqN outqN w2df e2wf ce d2ef cd f2df rvS pcu <= 11.
  Proof.
    intros. unfold phiRun, phiE, phiD, phiF, phiW, fetchCost.
    destruct inqN, outqN, w2df, e2wf, ce, d2ef, cd, f2df, rvS, pcu; simpl; lia.
  Qed.

  (** Décroissance de la mesure : on sépare d'abord les booléens variables (dont la branche [b] des règles), on
      réduit les [if] ainsi décidés sans toucher aux termes de Kami, on abstrait les atomes restants ([Bool.eqb] des
      époques, [isSomeR]) puis on énumère. *)
  Ltac phi_lt :=
    unfold Phi, phiRun, phiE, phiD, phiF, phiW, fetchCost, phiInit;
    repeat match goal with |- context [if ?b then _ else _] => is_var b; destruct b end;
    cbn beta iota delta [Datatypes.length Nat.add isSomeR];
    repeat match goal with
           | |- context [Bool.eqb ?x ?y] => generalize (Bool.eqb x y); intro
           | |- context [isSomeR ?v] => generalize (isSomeR v); intro
           end;
    repeat match goal with
           | |- context [if ?c then _ else _] => destruct c
           | |- context [match ?n with O => _ | S _ => _ end] => destruct n
           end; cbn beta iota delta [Datatypes.length Nat.add isSomeR]; lia.

  (** ** Règles retirantes et suites de pas *)
  Definition retiring (r: string) : bool :=
    orb (orb (orb (orb (orb (String.eqb r "wbNm") (String.eqb r "wbNmZ")) (String.eqb r "reqLdF")) (String.eqb r "reqStF"))
             (String.eqb r "processLd")) (String.eqb r "processSt").

  (** [Retires n o] : depuis [o], [n] pas de service puis un pas qui déclenche une règle retirante. *)
  Inductive Retires : nat -> RegsT -> Prop :=
  | RetNow: forall o u l r, Step p4mm o u l -> annot l = Some (Some r) -> retiring r = true -> Retires 0 o
  | RetLater: forall n o u l, Step p4mm o u l -> Retires n (M.union u o) -> Retires (S n) o.

  Lemma reachable_step: forall o u l, reachable o p4mm -> Step p4mm o u l -> reachable (M.union u o) p4mm.
  Proof.
    intros o u l [sigma Hb] Hs. inversion Hb as [a n Hms]; subst.
    exists (l :: sigma). constructor. econstructor; eassumption.
  Qed.

  (** ** Petits lemmes sur les gardes *)
  Lemma evalNeg_false (e: Expr type (SyntaxKind Bool)) : evalExpr e = true -> evalExpr (UniBool NegB e) = false.
  Proof. intros H; simpl; rewrite H; reflexivity. Qed.

  Lemma eqb_bool_true: forall a b: bool, Bool.eqb a b = true -> a = b.
  Proof. intros a b H; apply Bool.eqb_prop; exact H. Qed.
  Lemma eqb_bool_false: forall a b: bool, Bool.eqb a b = false -> a <> b.
  Proof. intros a b H E; subst; rewrite Bool.eqb_reflx in H; discriminate. Qed.

  (** Aucun drapeau de tableau de bord levé quand rien n'est en vol. *)
  Lemma sbAt_clear: forall (sb: fullType type sbK) d2ef (d2e: fullType type (SyntaxKind d2eEltK)) e2wf
                           (e2w: fullType type (SyntaxKind e2wEltK)) stall (stalled: fullType type (SyntaxKind d2eEltK)),
      (forall i, sb i = true -> InFlight i d2ef d2e \/ InFlight i e2wf (evalExpr (e2wDecInst e2w)) \/ InFlight i stall stalled) ->
      d2ef = false -> e2wf = false -> stall = false -> forall x, sbAt sb x = false.
  Proof.
    intros sb d2ef d2e e2wf e2w stall stalled H Hd He Hs x. subst. unfold sbAt. simpl.
    destruct (sb x) eqn:E; [|reflexivity].
    exfalso. specialize (H _ E). unfold InFlight in H. destruct H as [[H _] | [[H _] | [H _]]]; discriminate.
  Qed.

  (** ** Le pas de la stratégie : retirer, ou avancer en faisant décroître la mesure *)
  Ltac kind_of HK nm v H :=
    destruct (HK nm _ ltac:(simpl; repeat (first [left; reflexivity | right]))) as [v H].

  Ltac post_dest HP :=
    unfold KamiPipeStep.Post in HP;
    destruct HP as (P1 & [inq [P2 P2l]] & [outq [P3 P3l]] & P4 & P5 & [e2w [P6 P6e]] & P7 & [d2e [P8 P8e]] & P9 & P10
                    & [rv [P11 P11s]] & P12).

  Lemma some_existT_inj: forall (K: FullKind) (a b: fullType type K),
      Some (existT (fullType type) K a) = Some (existT (fullType type) K b) -> a = b.
  Proof. intros K a b H. apply Eqdep.EqdepTheory.inj_pair2. injection H. auto. Qed.

  (** [unify1 H1 H2 b] : deux lectures du même registre, [b] (lecture [H2]) remplacé par la valeur de [H1]. *)
  Ltac unify1 H1 H2 b :=
    let E := fresh "E" in pose proof (some_existT_inj _ _ _ (eq_trans (eq_sym H1) H2)) as E; subst b.

  (** Le pas suivant construit par un lemme étendu, et la décroissance de la mesure. *)
  Ltac advance HF :=
    destruct HF as (u & l & Hs & Ha & HPo); right; exists u, l; do 12 eexists; split; [exact Hs | split; [exact HPo |]].
  Ltac retire HF nm :=
    destruct HF as (u & l & Hs & Ha); left; exists u, l, nm; split; [exact Hs | split; [exact Ha | reflexivity]].

  Lemma progress_step:
    forall o pinit inqN outqN w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu,
      reachable o p4mm ->
      KamiPipeStep.Post o pinit inqN outqN w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu ->
      (exists u l r, Step p4mm o u l /\ annot l = Some (Some r) /\ retiring r = true) \/
      (exists u l pinit' inqN' outqN' w2df' e2wf' e2wEp' d2ef' d2eEp' f2df' eev' rvS' pcu',
          Step p4mm o u l /\
          KamiPipeStep.Post (M.union u o) pinit' inqN' outqN' w2df' e2wf' e2wEp' d2ef' d2eEp' f2df' eev' rvS' pcu' /\
          Phi pinit' inqN' outqN' w2df' e2wf' e2wEp' d2ef' d2eEp' f2df' eev' rvS' pcu'
          < Phi pinit inqN outqN w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu).
  Proof.
    intros o pinit inqN outqN w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu Hre HP.
    pose proof (p4mm_kinv Hiaddr memInit rv32MMIO _ Hre) as HK.
    pose proof (reachable_kinds Hiaddr memInit rv32MMIO _ Hre) as HKinds.
    destruct HK as [kpinit Hkpinit kpinitRq HkpinitRq kstall Hkstall kinq Hkinq koutq Hkoutq kw2df Hkw2df kd2ef Hkd2ef
                    kd2e Hkd2e ke2wf Hke2wf ke2w Hke2w kstalled Hkstalled ksb Hksb kfEpoch HkfEpoch keEpoch HkeEpoch
                    kf2df Hkf2df kf2d Hkf2d Hinit_stall Hinit_cnt Hrun Hstall_w2d Hw2d_ep1 Hw2d_ep2 Hw2d_d2e Hw2d_e2w
                    Hf2d_ep He2w_op Hsb Hstalled_op].
    post_dest HP. subst inqN outqN e2wEp d2eEp rvS.
    unify1 P1 Hkpinit kpinit. unify1 P2 Hkinq kinq. unify1 P3 Hkoutq koutq. unify1 P4 Hkw2df kw2df.
    unify1 P5 Hke2wf ke2wf. unify1 P6 Hke2w ke2w. unify1 P7 Hkd2ef kd2ef. unify1 P8 Hkd2e kd2e.
    unify1 P9 Hkf2df kf2df. unify1 P10 HkeEpoch keEpoch.
    kind_of HKinds "rf"%string rfv Hrf. kind_of HKinds "priv"%string privv Hpriv. kind_of HKinds "mtip"%string mtipv Hmtip.
    kind_of HKinds "pc"%string pcv Hpc. kind_of HKinds "bram.pgm"%string pgmv Hpgm. kind_of HKinds "mem"%string memv Hmem.
    kind_of HKinds "btbTargets"%string tgv Htg. kind_of HKinds "btbValid"%string vlv Hvl. kind_of HKinds "btbTags"%string tgsv Htgs.
    kind_of HKinds "elt.w2d"%string w2dv Hw2d. kind_of HKinds "pinitRqOfs"%string rqOfs HrqOfs. kind_of HKinds "pinitRsOfs"%string rsOfs HrsOfs.
    assert (HV: KamiPipeStep.View o pinit inq outq w2df e2wf e2w d2ef d2e f2df eev rv pcu)
      by (unfold KamiPipeStep.View; tauto).
    (* la mémoire sert toute requête en file, quelle que soit la phase *)
    destruct inq as [|rq rqs].
    2: { destruct (evalExpr (#rq!RqS@."op")%kami_expr) eqn:Eop.
         - eassert (HF: FR o "processSt").
           { eapply processSt_fires with (mmioRep:= evalConstT (getDefaultConst _)); [exact P2 | exact P3 | exact Hmem | exact Eop | apply evalNeg_false; exact Eop | reflexivity]. }
           retire HF "processSt"%string.
         - eassert (HF: FR o "processLd").
           { eapply processLd_fires with (mmioRep:= evalConstT (getDefaultConst _)); [exact P2 | exact P3 | exact Hmem | apply evalNeg_true; exact Eop | reflexivity]. }
           retire HF "processLd"%string. }
    destruct pinit.
    { (* ---- phase d'exécution ---- *)
      specialize (Hrun eq_refl).
      destruct outq as [|rs rss].
      2: { (* une réponse en attente : [rep*] *)
           destruct Hrun as [[_ [_ Ho]] | [[_ [_ Ho]] | [Hst [_ Hlen]]]]; try discriminate.
           simpl in Hlen. destruct rss; [|discriminate]. subst kstall.
           specialize (Hstall_w2d eq_refl). subst w2df.
           destruct (Hstalled_op eq_refl) as [HopLd | HopSt].
           - destruct (weq (evalExpr (d2eDst kstalled)) (evalExpr ($0)%kami_expr)) as [Hz | Hnz].
             + eassert (HF: FE o "repLdZ" _).
               { eapply repLdZ_firesE; [exact HV | exact Hkstall | exact Hrf | exact Hkstalled | exact P10 | exact Hksb | exact P3 | exact P4
                                       | apply evalEq_true; exact HopLd | apply evalEq_true; exact Hz | reflexivity]. }
               advance HF. phi_lt.
             + eassert (HF: FE o "repLd" _).
               { eapply repLd_firesE; [exact HV | exact Hkstall | exact Hrf | exact Hkstalled | exact P10 | exact Hksb | exact P3 | exact P4
                                      | apply evalEq_true; exact HopLd | apply evalNegEq_true; exact Hnz | reflexivity]. }
               advance HF. phi_lt.
           - eassert (HF: FE o "repSt" _).
             { eapply repSt_firesE; [exact HV | exact Hkstall | exact Hrf | exact Hkstalled | exact P10 | exact P3 | exact P4
                                    | apply evalEq_true; exact HopSt | reflexivity]. }
             advance HF. phi_lt. }
      (* files vides : pas d'attente mémoire *)
      destruct Hrun as [[Hst _] | [[_ [Hlen _]] | [_ [_ Hlen]]]]; try discriminate. subst kstall.
      destruct w2df.
      { (* correction du pc en attente : [modifyPc] *)
        eassert (HF: FE o "modifyPc" _).
        { eapply modifyPc_firesE; [exact HV | exact P1 | exact P4 | exact Hw2d | exact HkfEpoch | exact Htg | exact Hvl | exact Htgs
                                  | reflexivity | reflexivity]. }
        advance HF.
        assert (Hfe: kfEpoch <> eev) by (intro E; specialize (Hw2d_ep2 E); discriminate).
        unfold Phi, phiRun.
        destruct e2wf.
        - rewrite (Hw2d_e2w eq_refl eq_refl). rewrite (proj2 (Bool.eqb_false_iff _ _) Hfe).
          destruct d2ef.
          + rewrite (Hw2d_d2e eq_refl eq_refl). rewrite (proj2 (Bool.eqb_false_iff _ _) Hfe). phi_lt.
          + phi_lt.
        - destruct d2ef.
          + rewrite (Hw2d_d2e eq_refl eq_refl). rewrite (proj2 (Bool.eqb_false_iff _ _) Hfe). phi_lt.
          + phi_lt. }
      destruct e2wf.
      { (* e2w plein : abandon, écriture ou requête *)
        destruct (Bool.eqb (e2wEp e2w) eev) eqn:Hce.
        - (* bonne époque *)
          apply eqb_bool_true in Hce.
          destruct (He2w_op eq_refl) as [HopLd | [HopSt | HopNm]].
          + (* Ld : faute ou requête *)
            destruct (evalExpr (@memFault _ _ _ _ exec type privv (evalExpr (d2eCurPc (evalExpr (e2wDecInst e2w))))
                                          (evalExpr (d2eAddr (evalExpr (e2wDecInst e2w))))
                                          (evalExpr (d2eRawInst (evalExpr (e2wDecInst e2w)))))) eqn:HF.
            * eassert (HF2: FR o "reqLdF").
              { eapply reqLdF_fires; [exact Hkstall | exact Hrf | exact P5 | exact P6 | exact P10 | exact Hksb | exact Hpriv | exact P4
                                     | reflexivity | apply evalEq_true; exact Hce | apply evalEq_true; exact HopLd | exact HF | reflexivity]. }
              retire HF2 "reqLdF"%string.
            * eassert (HF2: FE o "reqLd" _).
              { eapply reqLd_firesE; [exact HV | exact Hkstall | exact P5 | exact P6 | exact P10 | exact Hpriv | exact P2
                                     | reflexivity | apply evalEq_true; exact Hce | apply evalEq_true; exact HopLd | apply evalNeg_true; exact HF]. }
              advance HF2. phi_lt.
          + (* St : faute ou requête *)
            destruct (evalExpr (@memFault _ _ _ _ exec type privv (evalExpr (d2eCurPc (evalExpr (e2wDecInst e2w))))
                                          (evalExpr (d2eAddr (evalExpr (e2wDecInst e2w))))
                                          (evalExpr (d2eRawInst (evalExpr (e2wDecInst e2w)))))) eqn:HF.
            * eassert (HF2: FR o "reqStF").
              { eapply reqStF_fires; [exact Hkstall | exact Hrf | exact P5 | exact P6 | exact P10 | exact Hksb | exact Hpriv | exact P4
                                     | reflexivity | apply evalEq_true; exact Hce | apply evalEq_true; exact HopSt | exact HF | reflexivity]. }
              retire HF2 "reqStF"%string.
            * eassert (HF2: FE o "reqSt" _).
              { eapply reqSt_firesE; [exact HV | exact Hkstall | exact P5 | exact P6 | exact P10 | exact Hpriv | exact P2
                                     | reflexivity | apply evalEq_true; exact Hce | apply evalEq_true; exact HopSt | apply evalNeg_true; exact HF]. }
              advance HF2. phi_lt.
          + (* Nm : écriture *)
            destruct (weq (evalExpr (d2eDst (evalExpr (e2wDecInst e2w)))) (evalExpr ($0)%kami_expr)) as [Hz | Hnz].
            * eassert (HF: FR o "wbNmZ").
              { eapply wbNmZ_fires; [exact Hkstall | exact Hrf | exact P5 | exact P6 | exact P10 | exact Hksb | exact Hpriv | exact Hmtip | exact P4
                                    | reflexivity | apply evalEq_true; exact Hce | apply evalEq_true; exact HopNm | apply evalEq_true; exact Hz | reflexivity]. }
              retire HF "wbNmZ"%string.
            * eassert (HF: FR o "wbNm").
              { eapply wbNm_fires; [exact Hkstall | exact Hrf | exact P5 | exact P6 | exact P10 | exact Hksb | exact Hpriv | exact Hmtip | exact P4
                                   | reflexivity | apply evalEq_true; exact Hce | apply evalEq_true; exact HopNm | apply evalNegEq_true; exact Hnz | reflexivity]. }
              retire HF "wbNm"%string.
        - (* mauvaise époque : abandon *)
          apply eqb_bool_false in Hce.
          eassert (HF: FE o "wrongEpoch" _).
          { eapply wrongEpoch_firesE; [exact HV | exact Hkstall | exact P5 | exact P6 | exact P10 | exact Hksb
                                      | reflexivity | apply evalNegEq_true; exact Hce | reflexivity]. }
          advance HF. unfold Phi, phiRun. rewrite (proj2 (Bool.eqb_false_iff _ _) Hce). phi_lt. }
      destruct d2ef.
      { (* d2e plein : exécution *)
        destruct (weq (evalExpr (d2eOpType d2e)) (evalExpr ($$opNm)%kami_expr)) as [HopNm | Hnot].
        - eassert (HF: FE o "execNm" _).
          { eapply execNm_firesE; [exact HV | exact Hrf | exact P7 | exact P8 | exact P5 | apply evalEq_true; exact HopNm]. }
          advance HF. phi_lt.
        - eassert (HF: FE o "execBypass" _).
          { eapply execBypass_firesE; [exact HV | exact Hrf | exact P7 | exact P8 | exact P5 | apply evalNegEq_true; exact Hnot]. }
          advance HF. phi_lt. }
      destruct f2df.
      { (* f2d plein : décodage ; aucun drapeau levé *)
        assert (Hclear: forall x, sbAt ksb x = false) by (eapply sbAt_clear; [exact Hsb | reflexivity | reflexivity | reflexivity]).
        assert (Hep: Bool.eqb (evalExpr (f2dEpoch kf2d)) eev = true)
          by (apply Bool.eqb_true_iff; rewrite (Hf2d_ep eq_refl); apply Hw2d_ep1; reflexivity).
        destruct (rv32_optype_cases (evalExpr (f2dRawInst kf2d))) as [HopLd | [HopSt | HopNm]].
        - eassert (HF: FE o "decodeLd" _).
          { eapply decodeLd_firesE; [exact HV | exact P4 | exact P9 | exact Hkf2d | exact Hrf | exact Hksb | exact P7 | reflexivity
                                    | apply evalEq_true; exact HopLd | rewrite !Hclear; reflexivity]. }
          advance HF. unfold Phi, phiRun. rewrite Hep. phi_lt.
        - eassert (HF: FE o "decodeSt" _).
          { eapply decodeSt_firesE; [exact HV | exact P4 | exact P9 | exact Hkf2d | exact Hrf | exact Hksb | exact P7 | reflexivity
                                    | apply evalEq_true; exact HopSt | rewrite !Hclear; reflexivity]. }
          advance HF. unfold Phi, phiRun. rewrite Hep. phi_lt.
        - eassert (HF: FE o "decodeNm" _).
          { eapply decodeNm_firesE; [exact HV | exact P4 | exact P9 | exact Hkf2d | exact Hrf | exact Hksb | exact P7 | reflexivity
                                    | apply evalEq_true; exact HopNm | rewrite !Hclear; reflexivity]. }
          advance HF. unfold Phi, phiRun. rewrite Hep. phi_lt. }
      (* tout est vide : fetch *)
      destruct rv as [v|].
      - destruct pcu.
        + eassert (HF: FE o "instFetchRsIgnore" _).
          { eapply instFetchRsIgnore_firesE; [exact HV | exact P1 | exact P12 | exact P11]. }
          advance HF. phi_lt.
        + eassert (HF: FE o "instFetchRs" _).
          { eapply instFetchRs_firesE; [exact HV | exact P1 | exact P12 | exact P11 | exact Hpc | exact Htg | exact Hvl | exact Htgs
                                       | exact HkfEpoch | exact P9 | reflexivity]. }
          advance HF. phi_lt.
      - eassert (HF: FE o "instFetchRq" _).
        { eapply instFetchRq_firesE; [exact HV | exact P1 | exact Hpc | exact HkfEpoch | exact Hpgm | exact P11]. }
        advance HF. phi_lt. }
    { (* ---- phase de chargement ---- *)
      destruct outq as [|rs rss].
      - (* files vides : une requête de plus ; [pinitRq] est faux (sinon tout serait chargé) *)
        destruct kpinitRq; [exfalso; exact (Hinit_cnt eq_refl eq_refl eq_refl eq_refl)|].
        destruct (evalExpr ((UniBit (Inv _) (VO rqOfs)) == $0)%kami_expr) eqn:E.
        + eassert (HF: FE o "pgmInitRqEnd" _).
          { eapply pgmInitRqEnd_firesE; [exact HV | exact P1 | exact HkpinitRq | exact HrqOfs | exact P2 | exact E]. }
          advance HF. phi_lt.
        + eassert (HF: FE o "pgmInitRq" _).
          { eapply pgmInitRq_firesE; [exact HV | exact P1 | exact HkpinitRq | exact HrqOfs | exact P2 | apply evalNeg_true; exact E]. }
          advance HF. phi_lt.
      - (* une réponse en file : [pgmInitRs*] *)
        destruct (evalExpr ((UniBit (Inv _) (VO rsOfs)) == $0)%kami_expr) eqn:E.
        + eassert (HF: FE o "pgmInitRsEnd" _).
          { eapply pgmInitRsEnd_firesE; [exact HV | exact P1 | exact HrsOfs | exact P3 | exact Hpgm | exact E]. }
          advance HF.
          pose proof (phiRun_bound 0 (length rss) w2df e2wf (Bool.eqb (e2wEp e2w) eev) d2ef (Bool.eqb (d2eEp d2e) eev) f2df (isSomeR rv) pcu).
          unfold Phi, phiInit. cbn beta iota delta [Datatypes.length]. lia.
        + eassert (HF: FE o "pgmInitRs" _).
          { eapply pgmInitRs_firesE; [exact HV | exact P1 | exact HrsOfs | exact P3 | exact Hpgm | apply evalNeg_true; exact E]. }
          advance HF. phi_lt. }
  Qed.

  (** ** Le théorème : depuis tout état atteignable, une instruction est retirée en au plus [Phi] pas de service *)
  Lemma progress_k:
    forall k o pinit inqN outqN w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu,
      reachable o p4mm ->
      KamiPipeStep.Post o pinit inqN outqN w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu ->
      Phi pinit inqN outqN w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu <= k ->
      exists n, n <= Phi pinit inqN outqN w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu /\ Retires n o.
  Proof.
    induction k; intros o pinit inqN outqN w2df e2wf e2wEp d2ef d2eEp f2df eev rvS pcu Hre HP Hk.
    - destruct (progress_step _ _ _ _ _ _ _ _ _ _ _ _ _ Hre HP) as [(u & l & r & Hs & Ha & Hr) | (u & l & p' & i' & q' & a' & b' & c' & d' & e' & f' & g' & h' & j' & Hs & HP' & Hlt)].
      + exists 0; split; [lia | eapply RetNow; eassumption].
      + lia.
    - destruct (progress_step _ _ _ _ _ _ _ _ _ _ _ _ _ Hre HP) as [(u & l & r & Hs & Ha & Hr) | (u & l & p' & i' & q' & a' & b' & c' & d' & e' & f' & g' & h' & j' & Hs & HP' & Hlt)].
      + exists 0; split; [lia | eapply RetNow; eassumption].
      + destruct (IHk _ _ _ _ _ _ _ _ _ _ _ _ _ (reachable_step _ _ _ Hre Hs) HP' ltac:(lia)) as [n [Hn HR]].
        exists (S n); split; [lia | eapply RetLater; eassumption].
  Qed.

  Lemma view_of_reachable: forall o, reachable o p4mm ->
      exists pinit inq outq w2df e2wf e2w d2ef d2e f2df eev rv pcu,
        KamiPipeStep.View o pinit inq outq w2df e2wf e2w d2ef d2e f2df eev rv pcu.
  Proof.
    intros o Hre. pose proof (reachable_kinds Hiaddr memInit rv32MMIO _ Hre) as HK.
    kind_of HK "pinit"%string a Ha. kind_of HK "elt.rqFromProc"%string b Hb. kind_of HK "elt.rsToProc"%string c Hc. kind_of HK "full.w2d"%string d Hd.
    kind_of HK "full.e2w"%string e He. kind_of HK "elt.e2w"%string f Hf. kind_of HK "full.d2e"%string g Hg. kind_of HK "elt.d2e"%string h Hh.
    kind_of HK "full.f2d"%string i Hi. kind_of HK "eEpoch"%string j Hj. kind_of HK "readVal.pgm"%string k Hk. kind_of HK "pcUpdated"%string m Hm.
    do 12 eexists. unfold KamiPipeStep.View. repeat split; eassumption.
  Qed.

  Lemma post_of_view: forall o pinit inq outq w2df e2wf e2w d2ef d2e f2df eev rv pcu,
      KamiPipeStep.View o pinit inq outq w2df e2wf e2w d2ef d2e f2df eev rv pcu ->
      KamiPipeStep.Post o pinit (length inq) (length outq) w2df e2wf (e2wEp e2w) d2ef (d2eEp d2e) f2df eev (isSomeR rv) pcu.
  Proof.
    intros. unfold KamiPipeStep.View in H. unfold KamiPipeStep.Post.
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12).
    repeat split; try assumption; eexists; split; [exact H2 | reflexivity | exact H3 | reflexivity | exact H6 | reflexivity
                                                   | exact H8 | reflexivity | exact H11 | reflexivity].
  Qed.

  Theorem p4mm_progress: forall o, reachable o p4mm -> exists n, Retires n o.
  Proof.
    intros o Hre.
    destruct (view_of_reachable _ Hre) as (pinit & inq & outq & w2df & e2wf & e2w & d2ef & d2e & f2df & eev & rv & pcu & HV).
    pose proof (post_of_view _ _ _ _ _ _ _ _ _ _ _ _ _ HV) as HP.
    destruct (progress_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hre HP (le_n _)) as [n [_ HR]]. exists n; exact HR.
  Qed.

  (** En phase d'exécution, au plus onze pas de service. *)
  Theorem p4mm_progress_run: forall o, reachable o p4mm ->
      M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) true) ->
      exists n, n <= 11 /\ Retires n o.
  Proof.
    intros o Hre Hpinit.
    destruct (view_of_reachable _ Hre) as (pinit & inq & outq & w2df & e2wf & e2w & d2ef & d2e & f2df & eev & rv & pcu & HV).
    pose proof (post_of_view _ _ _ _ _ _ _ _ _ _ _ _ _ HV) as HP.
    destruct HV as (H1 & _). pose proof (some_existT_inj _ _ _ (eq_trans (eq_sym Hpinit) H1)) as E. subst pinit.
    destruct (progress_k _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hre HP (le_n _)) as [n [Hn HR]]. exists n; split; [|exact HR].
    pose proof (phiRun_bound (length inq) (length outq) w2df e2wf (Bool.eqb (e2wEp e2w) eev) d2ef (Bool.eqb (d2eEp d2e) eev) f2df (isSomeR rv) pcu).
    unfold Phi in Hn. lia.
  Qed.

  (** ** Lecture dans [proc] : la suite est simulée pas à pas, et le pas retirant est une règle d'exécution *)
  Inductive RetiresRel : nat -> RegsT -> RegsT -> Prop :=
  | RRNow: forall o s u l u' l' r sr,
      Step p4mm o u l -> annot l = Some (Some r) -> retiring r = true ->
      Step proc s u' l' -> annot l' = Some sr -> In sr (specRule r) -> sr <> None ->
      RetiresRel 0 o s
  | RRLater: forall n o s u l u' l',
      Step p4mm o u l -> Step proc s u' l' -> eqvLabel l l' -> RetiresRel n (M.union u o) (M.union u' s) ->
      RetiresRel (S n) o s.

  Lemma retiring_spec: forall r sr, retiring r = true -> In sr (PipeRS Hiaddr r) -> In sr (specRule r) /\ sr <> None.
  Proof.
    intros r sr Hr Hin. unfold retiring in Hr.
    repeat (apply orb_true_iff in Hr; destruct Hr as [Hr | Hr]); apply String.eqb_eq in Hr; subst r;
      vm_compute in Hin; vm_compute; repeat (destruct Hin as [Hin | Hin]; [subst sr; split; [tauto | discriminate]|]); contradiction.
  Qed.

  Lemma retires_rel: forall n o, Retires n o -> forall s, PR o s -> RetiresRel n o s.
  Proof.
    induction 1 as [o u l r Hs Ha Hr | n o u l Hs HR IH]; intros s HPR.
    - destruct (p4mm_step_rel HPR Hs) as (u' & l' & Hs' & _ & _ & Hm). rewrite Ha in Hm.
      destruct Hm as [sr [Ha' Hin]]. destruct (retiring_spec _ _ Hr Hin) as [Hin' Hne].
      eapply RRNow; eassumption.
    - destruct (p4mm_step_rel HPR Hs) as (u' & l' & Hs' & Heqv & HPR' & _).
      eapply RRLater; [exact Hs | exact Hs' | exact Heqv | apply IH; exact HPR'].
  Qed.

  (** Le théorème lu dans [proc] : depuis tout état atteignable [o] et tout état [s] de [proc] relié, une suite de
      pas de [p4mm] simulée pas à pas par [proc] mène à un pas retirant, règle d'exécution de [proc]. *)
  Theorem p4mm_progress_rel: forall o s, reachable o p4mm -> PR o s -> exists n, RetiresRel n o s.
  Proof.
    intros o s Hre HPR. destruct (p4mm_progress _ Hre) as [n HR]. exists n. apply retires_rel; assumption.
  Qed.

  (** Et un tel [s] existe toujours ([KamiPipeRelD.p4mm_reachable_rel]). *)
  Corollary p4mm_progress_proc: forall o, reachable o p4mm -> exists s n, reachable s proc /\ RetiresRel n o s.
  Proof.
    intros o Hre. destruct (p4mm_reachable_rel Hre) as [s [HPR Hrs]].
    destruct (p4mm_progress_rel _ _ Hre HPR) as [n HR]. exists s, n; split; assumption.
  Qed.
End Prog.
