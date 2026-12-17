(** * T14.2 : progrès de la spécification Kami [proc]

    De tout état atteignable de [proc] (le processeur à un étage dont [p4mm] est un raffinement) relié à une machine
    de la plateforme privilégiée, une suite finie de pas de [proc] mène à un état relié à une issue du pas [run1] de la
    spécification : [proc_progress].  Ce fichier construit explicitement les pas ([Step]) de Kami dans un état
    symbolique : [step_of_rule] (un pas d'une seule règle), [exec*_fires] (les sept règles d'exécution, gardes
    comprises, appel mémoire inliné : branche MMIO ou RAM), [pgmInit_fires]/[pgmInitEnd_fires] (le chargement du
    programme), [exec_fires] (programme chargé : une règle d'exécution tire toujours, le type d'opération étant l'un
    des trois), [mtip_reachable] (le registre [mtip] existe, de type [Bool], dans tout état atteignable : prédicat
    syntaxique [MtipSafe] sur les corps de règles), [init_phase] (le chargement termine : mesure [~pinitOfs]),
    [proc_exec_progress] (le pas construit est un pas [run1], par les lemmes de cas de T-priv
    [kamiStep_priv_case_exec*]).  Axiomes : ceux de T-priv ([functional_extensionality_dep], [eq_rect_eq]).
    Limite : c'est la spécification [proc], pas le pipeline [p4mm] (T14.3–T14.4, docs/t14-progres-pipeline.md). *)

Require Import Coq.micromega.Lia.
From Coq Require Import String.
Require Import Coq.ZArith.ZArith.
Require Import coqutil.Z.Lia.
Require Import Coq.Lists.List. Import ListNotations.
Require Import Kami.Lib.Word.
Require Import Kami.Ex.IsaRv32 riscv.Spec.Decode.
Require Import coqutil.Map.Interface.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.MetricPrimitives.
Require Import riscv.Spec.Machine.
Require Import riscv.Platform.Run.
Require Import riscv.Utility.MkMachineWidth.
Require Import riscv.Utility.Monads. Import MonadNotations.
Require Import coqutil.Datatypes.PropSet.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.FE310ExtSpec.

Require Import Kami.Lib.Struct Kami.Lib.FMap.
Require Import Kami.Syntax Kami.Semantics Kami.Tactics Kami.SemFacts.
Require Import Kami.Ex.MemTypes Kami.Ex.SC Kami.Ex.SCMMInl Kami.Ex.SCMMInv.

Require Import processor.KamiProc.
Require Import processor.KamiRiscvStep.
Require Import processor.Consistency.
Require Import processor.KamiRiscv.
Require Import processor.CsrSpec processor.PrivPlatform.
Require Import processor.KamiPrivEnd.

Local Open Scope Z_scope.
Local Notation nwidth := (Z.to_nat width).
#[local] Existing Instance BW.

Section Progress.
  Context {Registers: map.map Z word}
          {mem: map.map word byte}.

  Variable (instrMemSizeLg memSizeLg: Z).
  Hypotheses (Hinstr1: 3 <= instrMemSizeLg)
             (Hinstr2: instrMemSizeLg <= width - 2)
             (Hkmem1: 2 + instrMemSizeLg <= memSizeLg)
             (Hkmem2: memSizeLg <= width)
             (Hkmemdisj: memSizeLg <= 16).
  Local Notation Hinstr := (conj Hinstr1 Hinstr2).

  Variable (memInit: Vec (ConstT (Bit BitsPerByte)) (Z.to_nat memSizeLg)).

  Context (Registers_ok: map.ok Registers)
          (mem_ok: map.ok mem).

  Local Notation kamiProc := (KamiRiscvStep.kamiProc instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).
  Local Notation rv32Fetch := (rv32Fetch nwidth (Z.to_nat instrMemSizeLg) (width_inst_valid Hinstr)).
  Local Notation kinv := (scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch).

  (** L'étiquette d'un pas qui tire la seule règle [r], avec les appels [cs]. *)
  Definition rule_label (r: string) (cs: MethsT) : LabelT :=
    {| annot := Some (Some r); defs := FMap.M.empty _; calls := cs |}.

  Lemma kamiProc_getDefs : getDefs kamiProc = nil.
  Proof. reflexivity. Qed.

  (** Un pas de Kami qui tire une seule règle : il suffit de la sémantique de son corps. *)
  Lemma step_of_rule (r: string) (a: Action Void) (km kupd: RegsT) (cs: MethsT) :
    In {| attrName := r; attrType := a |} (getRules kamiProc) ->
    SemAction km (a type) kupd cs WO ->
    Step kamiProc km kupd (rule_label r cs).
  Proof.
    intros Hin Hsem.
    pose (ss := {| upd := kupd; unitAnnot := Rle (Some r); cms := cs;
                   substep := @SingleRule kamiProc km r a Hin kupd cs Hsem |} :: nil).
    assert (Hu : foldSSUpds ss = kupd) by (cbn; apply FMap.M.union_empty_L).
    assert (Hl : hide (foldSSLabel ss) = rule_label r cs).
    { cbn. unfold hide, rule_label. cbn.
      rewrite FMap.M.union_empty_R, FMap.M.subtractKV_empty_1. reflexivity. }
    rewrite <- Hu, <- Hl. constructor.
    - constructor; [constructor|]. intros s' Hs'. inversion Hs'.
    - rewrite Hl. split.
      + apply FMap.M.KeysDisj_empty.
      + rewrite kamiProc_getDefs. apply FMap.M.KeysDisj_nil.
  Qed.

  (** ** Gardes : évaluation des expressions booléennes des [Assert_] *)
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

  (** ** Les règles d'exécution tirent *)
  Definition exec_rules : list string :=
    ["execLd"; "execLdZ"; "execSt"; "execLdF"; "execStF"; "execNm"; "execNmZ"]%string.

  (** Le mot d'instruction à l'adresse [pcv], tel qu'il apparaît dans les corps de règles. *)
  Local Notation rawInstOf pcv pgmv :=
    (evalExpr (ReadIndex (rv32ToIAddr nwidth (Z.to_nat instrMemSizeLg) (width_inst_valid Hinstr) type pcv)
                         (Var type (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))) pgmv))).

  Ltac in_rules := simpl; repeat (first [left; reflexivity | right]).

  (** [execNm] : instruction sans accès mémoire, destination non nulle. *)
  Lemma execNm_fires (km : RegsT) (pcv : fullType type (SyntaxKind (Pc nwidth)))
    (rfv : fullType type (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx))) (pinitv : bool)
    (pgmv : fullType type (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))))
    (x : fullType type (SyntaxKind rv32PrivK)) (b : bool) :
    (km @["pc"])%fmap = Some (existT _ (SyntaxKind (Pc nwidth)) pcv) ->
    (km @["rf"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)) rfv) ->
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) pinitv) ->
    (km @["pgm"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))) pgmv) ->
    pinitv = true ->
    FMap.M.find "priv"%string km = Some (existT _ (SyntaxKind rv32PrivK) x) ->
    FMap.M.find "mtip"%string km = Some (existT _ (SyntaxKind Bool) b) ->
    evalExpr (rv32GetOptype type (rawInstOf pcv pgmv)) = opNm ->
    evalExpr (rv32GetDst type (rawInstOf pcv pgmv)) <> $0 ->
    exists kupd cs, Step kamiProc km kupd (rule_label "execNm" cs).
  Proof.
    intros Hpc Hrf Hpinit Hpgm Hpt Hpriv Hmtip Hop Hdst.
    eexists _, _. eapply step_of_rule; [in_rules|].
    eapply SemReadReg; [exact Hpc|]. eapply SemReadReg; [exact Hrf|].
    eapply SemReadReg; [exact Hpinit|]. eapply SemReadReg; [exact Hpgm|].
    eapply SemAssertTrue; [exact Hpt|].
    eapply SemLet. eapply SemAssertTrue; [apply evalEq_true; exact Hop|].
    eapply SemLet. eapply SemLet. eapply SemLet. eapply SemLet. eapply SemLet.
    eapply SemAssertTrue; [apply evalNegEq_true; exact Hdst|].
    eapply SemLet. eapply SemReadReg; [exact Hpriv|]. eapply SemReadReg; [exact Hmtip|].
    eapply SemLet. eapply SemLet. eapply SemLet. eapply SemLet.
    eapply SemWriteReg; [shelve | reflexivity |].
    eapply SemWriteReg; [shelve | reflexivity |].
    eapply SemWriteReg; [shelve | reflexivity |].
    eapply SemReturn; reflexivity.
    Unshelve. all: reflexivity.
  Qed.

  (** [execNmZ] : instruction sans accès mémoire, destination [x0]. *)
  Lemma execNmZ_fires (km : RegsT) (pcv : fullType type (SyntaxKind (Pc nwidth)))
    (rfv : fullType type (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx))) (pinitv : bool)
    (pgmv : fullType type (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))))
    (x : fullType type (SyntaxKind rv32PrivK)) (b : bool) :
    (km @["pc"])%fmap = Some (existT _ (SyntaxKind (Pc nwidth)) pcv) ->
    (km @["rf"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)) rfv) ->
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) pinitv) ->
    (km @["pgm"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))) pgmv) ->
    pinitv = true ->
    FMap.M.find "priv"%string km = Some (existT _ (SyntaxKind rv32PrivK) x) ->
    FMap.M.find "mtip"%string km = Some (existT _ (SyntaxKind Bool) b) ->
    evalExpr (rv32GetOptype type (rawInstOf pcv pgmv)) = opNm ->
    evalExpr (rv32GetDst type (rawInstOf pcv pgmv)) = $0 ->
    exists kupd cs, Step kamiProc km kupd (rule_label "execNmZ" cs).
  Proof.
    intros Hpc Hrf Hpinit Hpgm Hpt Hpriv Hmtip Hop Hdst.
    eexists _, _. eapply step_of_rule; [in_rules|].
    eapply SemReadReg; [exact Hpc|]. eapply SemReadReg; [exact Hrf|].
    eapply SemReadReg; [exact Hpinit|]. eapply SemReadReg; [exact Hpgm|].
    eapply SemAssertTrue; [exact Hpt|].
    eapply SemLet. eapply SemAssertTrue; [apply evalEq_true; exact Hop|].
    eapply SemLet. eapply SemAssertTrue; [apply evalEq_true; exact Hdst|].
    eapply SemLet. eapply SemLet. eapply SemLet. eapply SemLet.
    eapply SemReadReg; [exact Hpriv|]. eapply SemReadReg; [exact Hmtip|].
    eapply SemLet. eapply SemLet.
    eapply SemWriteReg; [shelve | reflexivity |].
    eapply SemWriteReg; [shelve | reflexivity |].
    eapply SemReturn; reflexivity.
    Unshelve. all: reflexivity.
  Qed.

  (** ** Déroulement mécanique d'un corps de règle *)
  (* lectures (l'hypothèse [find] du registre est dans le contexte), [Let_], écritures, retour *)
  Ltac kstep :=
    cbv beta;
    lazymatch goal with
    | |- SemAction _ (ReadReg _ _ _) _ _ _ => eapply SemReadReg; [eassumption|]
    | |- SemAction _ (Let_ _ _) _ _ _ => eapply SemLet
    | |- SemAction _ (WriteReg _ _ _) _ _ _ => eapply SemWriteReg; [shelve | reflexivity |]
    | |- SemAction _ (Return _) _ _ _ => eapply SemReturn; reflexivity
    end.
  Ltac ksteps := repeat kstep.
  Ltac kassert tac := cbv beta; eapply SemAssertTrue; [tac|].
  (* l'appel [memOp] inliné : [Hmmio] décide la branche (MMIO : appel externe [mmioExec], réponse quelconque ;
     sinon RAM) ; [ld] dit si l'opération est un chargement ([!op] vaut [true]) ou un rangement *)
  Ltac kmemop Hmmio ld :=
    cbv beta;
    lazymatch goal with
    | |- SemAction _ (IfElse _ _ _ _) _ _ _ =>
      first
        [ eapply SemIfElseTrue;
          [shelve | shelve | exact Hmmio
           | eapply SemMCall with (mret := getDefaultConstNative _); [shelve | reflexivity | ksteps]
           | | reflexivity | reflexivity]
        | eapply SemIfElseFalse;
          [shelve | shelve | exact Hmmio
           | cbv beta;
             lazymatch ld with
             | true => eapply SemIfElseTrue; [shelve | shelve | reflexivity | ksteps | ksteps | reflexivity | reflexivity]
             | false => eapply SemIfElseFalse; [shelve | shelve | reflexivity | ksteps | ksteps | reflexivity | reflexivity]
             end
           | | reflexivity | reflexivity] ]
    end.
  (* buts mis de côté : [find] dans des cartes concrètes, disjonctions de cartes concrètes *)

  Local Notation rfRead rfv idx :=
    (evalExpr (ReadIndex (Var type (SyntaxKind (Bit rv32RfIdx)) idx)
                         (Var type (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)) rfv))).
  Local Notation ldAddrOf pcv pgmv rfv :=
    (evalExpr (rv32CalcLdAddr nwidth type (evalExpr (rv32GetLdAddr nwidth type (rawInstOf pcv pgmv)))
                              (rfRead rfv (evalExpr (rv32GetLdSrc type (rawInstOf pcv pgmv)))))).
  Local Notation stAddrOf pcv pgmv rfv :=
    (evalExpr (rv32CalcStAddr nwidth type (evalExpr (rv32GetStAddr nwidth type (rawInstOf pcv pgmv)))
                              (rfRead rfv (evalExpr (rv32GetStSrc type (rawInstOf pcv pgmv)))))).
  Local Notation memFaultOf x pcv addr pgmv := (evalExpr (rv32MemFault nwidth type x pcv addr (rawInstOf pcv pgmv))).
  (* la condition MMIO de la mémoire [kami_AbsMMIO] : [2 ^ memSizeLg <= addr] *)
  Local Notation isMMIOOf addr :=
    (evalExpr (UniBool NegB (BinBitBool (Lt nwidth) (Var type (SyntaxKind (Bit nwidth)) addr)
                                        (Const type (NToWord nwidth (2 ^ Z.to_N memSizeLg)))))).

  (** [execLd] : chargement, destination non nulle, pas de faute PMP. *)
  Lemma execLd_fires (km : RegsT) (pcv : fullType type (SyntaxKind (Pc nwidth)))
    (rfv : fullType type (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx))) (pinitv : bool)
    (pgmv : fullType type (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))))
    (memv : fullType type (SyntaxKind (Vector (Bit BitsPerByte) (Z.to_nat memSizeLg))))
    (x : fullType type (SyntaxKind rv32PrivK)) :
    (km @["pc"])%fmap = Some (existT _ (SyntaxKind (Pc nwidth)) pcv) ->
    (km @["rf"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)) rfv) ->
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) pinitv) ->
    (km @["pgm"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))) pgmv) ->
    (km @["mem"])%fmap = Some (existT _ (SyntaxKind (Vector (Bit BitsPerByte) (Z.to_nat memSizeLg))) memv) ->
    pinitv = true ->
    FMap.M.find "priv"%string km = Some (existT _ (SyntaxKind rv32PrivK) x) ->
    evalExpr (rv32GetOptype type (rawInstOf pcv pgmv)) = opLd ->
    evalExpr (rv32GetLdDst type (rawInstOf pcv pgmv)) <> $0 ->
    memFaultOf x pcv (ldAddrOf pcv pgmv rfv) pgmv = false ->
    exists kupd cs, Step kamiProc km kupd (rule_label "execLd" cs).
  Proof.
    intros Hpc Hrf Hpinit Hpgm Hmem Hpt Hpriv Hop Hdst Hf.
    destruct (isMMIOOf (ldAddrOf pcv pgmv rfv)) eqn:Hmmio;
      (eexists _, _; eapply step_of_rule; [in_rules|];
       ksteps; kassert ltac:(exact Hpt); ksteps; kassert ltac:(apply evalEq_true; exact Hop);
       ksteps; kassert ltac:(apply evalNegEq_true; exact Hdst); ksteps;
       kmemop Hmmio true; ksteps; kassert ltac:(apply evalNeg_true; exact Hf); ksteps).
    Unshelve. all: first [reflexivity | FMap.mdisj].
  Qed.

  (** [execLdZ] : chargement vers [x0] (l'accès mémoire a lieu, le registre n'est pas écrit). *)
  Lemma execLdZ_fires (km : RegsT) (pcv : fullType type (SyntaxKind (Pc nwidth)))
    (rfv : fullType type (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx))) (pinitv : bool)
    (pgmv : fullType type (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))))
    (memv : fullType type (SyntaxKind (Vector (Bit BitsPerByte) (Z.to_nat memSizeLg))))
    (x : fullType type (SyntaxKind rv32PrivK)) :
    (km @["pc"])%fmap = Some (existT _ (SyntaxKind (Pc nwidth)) pcv) ->
    (km @["rf"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)) rfv) ->
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) pinitv) ->
    (km @["pgm"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))) pgmv) ->
    (km @["mem"])%fmap = Some (existT _ (SyntaxKind (Vector (Bit BitsPerByte) (Z.to_nat memSizeLg))) memv) ->
    pinitv = true ->
    FMap.M.find "priv"%string km = Some (existT _ (SyntaxKind rv32PrivK) x) ->
    evalExpr (rv32GetOptype type (rawInstOf pcv pgmv)) = opLd ->
    evalExpr (rv32GetLdDst type (rawInstOf pcv pgmv)) = $0 ->
    memFaultOf x pcv (ldAddrOf pcv pgmv rfv) pgmv = false ->
    exists kupd cs, Step kamiProc km kupd (rule_label "execLdZ" cs).
  Proof.
    intros Hpc Hrf Hpinit Hpgm Hmem Hpt Hpriv Hop Hdst Hf.
    destruct (isMMIOOf (ldAddrOf pcv pgmv rfv)) eqn:Hmmio;
      (eexists _, _; eapply step_of_rule; [in_rules|];
       ksteps; kassert ltac:(exact Hpt); ksteps; kassert ltac:(apply evalEq_true; exact Hop);
       ksteps; kassert ltac:(apply evalEq_true; exact Hdst); ksteps;
       kmemop Hmmio true; ksteps; kassert ltac:(apply evalNeg_true; exact Hf); ksteps).
    Unshelve. all: first [reflexivity | FMap.mdisj].
  Qed.

  (** [execSt] : rangement sans faute PMP. *)
  Lemma execSt_fires (km : RegsT) (pcv : fullType type (SyntaxKind (Pc nwidth)))
    (rfv : fullType type (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx))) (pinitv : bool)
    (pgmv : fullType type (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))))
    (memv : fullType type (SyntaxKind (Vector (Bit BitsPerByte) (Z.to_nat memSizeLg))))
    (x : fullType type (SyntaxKind rv32PrivK)) :
    (km @["pc"])%fmap = Some (existT _ (SyntaxKind (Pc nwidth)) pcv) ->
    (km @["rf"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)) rfv) ->
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) pinitv) ->
    (km @["pgm"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))) pgmv) ->
    (km @["mem"])%fmap = Some (existT _ (SyntaxKind (Vector (Bit BitsPerByte) (Z.to_nat memSizeLg))) memv) ->
    pinitv = true ->
    FMap.M.find "priv"%string km = Some (existT _ (SyntaxKind rv32PrivK) x) ->
    evalExpr (rv32GetOptype type (rawInstOf pcv pgmv)) = opSt ->
    memFaultOf x pcv (stAddrOf pcv pgmv rfv) pgmv = false ->
    exists kupd cs, Step kamiProc km kupd (rule_label "execSt" cs).
  Proof.
    intros Hpc Hrf Hpinit Hpgm Hmem Hpt Hpriv Hop Hf.
    destruct (isMMIOOf (stAddrOf pcv pgmv rfv)) eqn:Hmmio;
      (eexists _, _; eapply step_of_rule; [in_rules|];
       ksteps; kassert ltac:(exact Hpt); ksteps; kassert ltac:(apply evalEq_true; exact Hop); ksteps;
       kmemop Hmmio false; ksteps; kassert ltac:(apply evalNeg_true; exact Hf); ksteps).
    Unshelve. all: first [reflexivity | FMap.mdisj].
  Qed.

  (** [execLdF] : chargement refusé par la PMP : aucun accès mémoire, trap. *)
  Lemma execLdF_fires (km : RegsT) (pcv : fullType type (SyntaxKind (Pc nwidth)))
    (rfv : fullType type (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx))) (pinitv : bool)
    (pgmv : fullType type (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))))
    (x : fullType type (SyntaxKind rv32PrivK)) :
    (km @["pc"])%fmap = Some (existT _ (SyntaxKind (Pc nwidth)) pcv) ->
    (km @["rf"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)) rfv) ->
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) pinitv) ->
    (km @["pgm"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))) pgmv) ->
    pinitv = true ->
    FMap.M.find "priv"%string km = Some (existT _ (SyntaxKind rv32PrivK) x) ->
    evalExpr (rv32GetOptype type (rawInstOf pcv pgmv)) = opLd ->
    memFaultOf x pcv (ldAddrOf pcv pgmv rfv) pgmv = true ->
    exists kupd cs, Step kamiProc km kupd (rule_label "execLdF" cs).
  Proof.
    intros Hpc Hrf Hpinit Hpgm Hpt Hpriv Hop Hf.
    eexists _, _. eapply step_of_rule; [in_rules|].
    ksteps. kassert ltac:(exact Hpt). ksteps. kassert ltac:(apply evalEq_true; exact Hop). ksteps.
    kassert ltac:(exact Hf). ksteps.
    Unshelve. all: first [reflexivity | FMap.mdisj].
  Qed.

  (** [execStF] : rangement refusé par la PMP. *)
  Lemma execStF_fires (km : RegsT) (pcv : fullType type (SyntaxKind (Pc nwidth)))
    (rfv : fullType type (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx))) (pinitv : bool)
    (pgmv : fullType type (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))))
    (x : fullType type (SyntaxKind rv32PrivK)) :
    (km @["pc"])%fmap = Some (existT _ (SyntaxKind (Pc nwidth)) pcv) ->
    (km @["rf"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx)) rfv) ->
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) pinitv) ->
    (km @["pgm"])%fmap = Some (existT _ (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))) pgmv) ->
    pinitv = true ->
    FMap.M.find "priv"%string km = Some (existT _ (SyntaxKind rv32PrivK) x) ->
    evalExpr (rv32GetOptype type (rawInstOf pcv pgmv)) = opSt ->
    memFaultOf x pcv (stAddrOf pcv pgmv rfv) pgmv = true ->
    exists kupd cs, Step kamiProc km kupd (rule_label "execStF" cs).
  Proof.
    intros Hpc Hrf Hpinit Hpgm Hpt Hpriv Hop Hf.
    eexists _, _. eapply step_of_rule; [in_rules|].
    ksteps. kassert ltac:(exact Hpt). ksteps. kassert ltac:(apply evalEq_true; exact Hop). ksteps.
    kassert ltac:(exact Hf). ksteps.
    Unshelve. all: first [reflexivity | FMap.mdisj].
  Qed.

  (** ** Le type d'opération est l'un des trois *)
  Lemma optype_cases (inst : fullType type (SyntaxKind (Data rv32InstBytes))) :
    evalExpr (rv32GetOptype type inst) = opLd \/ evalExpr (rv32GetOptype type inst) = opSt \/
    evalExpr (rv32GetOptype type inst) = opNm.
  Proof.
    unfold rv32GetOptype. simpl.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; auto.
  Qed.

  (** ** Programme chargé : une règle d'exécution tire *)
  Theorem exec_fires (km : RegsT) :
    kinv km ->
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) true) ->
    (exists x, FMap.M.find "priv"%string km = Some (existT _ (SyntaxKind rv32PrivK) x)) ->
    (exists b, FMap.M.find "mtip"%string km = Some (existT _ (SyntaxKind Bool) b)) ->
    exists r kupd cs, In r exec_rules /\ Step kamiProc km kupd (rule_label r cs).
  Proof.
    intros Hinv Hpt (x & Hpriv) (b & Hmtip).
    destruct Hinv as [pcv Hpc rfv Hrf pinitv Hpinit ofsv Hofs pgmv Hpgm memv Hmem Hz Hpi].
    assert (Hpv : pinitv = true).
    { rewrite Hpt in Hpinit. apply Some_inv in Hpinit. apply Eqdep.EqdepTheory.inj_pair2 in Hpinit. exact (eq_sym Hpinit). }
    destruct (optype_cases (rawInstOf pcv pgmv)) as [HLd | [HSt | HNm]].
    - destruct (memFaultOf x pcv (ldAddrOf pcv pgmv rfv) pgmv) eqn:Hf.
      + destruct (execLdF_fires km pcv rfv pinitv pgmv x Hpc Hrf Hpinit Hpgm Hpv Hpriv HLd Hf) as (kupd & cs & Hs).
        exists "execLdF"%string, kupd, cs. split; [in_rules | exact Hs].
      + destruct (weq (evalExpr (rv32GetLdDst type (rawInstOf pcv pgmv))) $0) as [Hd0 | Hdnz].
        * destruct (execLdZ_fires km pcv rfv pinitv pgmv memv x Hpc Hrf Hpinit Hpgm Hmem Hpv Hpriv HLd Hd0 Hf) as (kupd & cs & Hs).
          exists "execLdZ"%string, kupd, cs. split; [in_rules | exact Hs].
        * destruct (execLd_fires km pcv rfv pinitv pgmv memv x Hpc Hrf Hpinit Hpgm Hmem Hpv Hpriv HLd Hdnz Hf) as (kupd & cs & Hs).
          exists "execLd"%string, kupd, cs. split; [in_rules | exact Hs].
    - destruct (memFaultOf x pcv (stAddrOf pcv pgmv rfv) pgmv) eqn:Hf.
      + destruct (execStF_fires km pcv rfv pinitv pgmv x Hpc Hrf Hpinit Hpgm Hpv Hpriv HSt Hf) as (kupd & cs & Hs).
        exists "execStF"%string, kupd, cs. split; [in_rules | exact Hs].
      + destruct (execSt_fires km pcv rfv pinitv pgmv memv x Hpc Hrf Hpinit Hpgm Hmem Hpv Hpriv HSt Hf) as (kupd & cs & Hs).
        exists "execSt"%string, kupd, cs. split; [in_rules | exact Hs].
    - destruct (weq (evalExpr (rv32GetDst type (rawInstOf pcv pgmv))) $0) as [Hd0 | Hdnz].
      + destruct (execNmZ_fires km pcv rfv pinitv pgmv x b Hpc Hrf Hpinit Hpgm Hpv Hpriv Hmtip HNm Hd0) as (kupd & cs & Hs).
        exists "execNmZ"%string, kupd, cs. split; [in_rules | exact Hs].
      + destruct (execNm_fires km pcv rfv pinitv pgmv x b Hpc Hrf Hpinit Hpgm Hpv Hpriv Hmtip HNm Hdnz) as (kupd & cs & Hs).
        exists "execNm"%string, kupd, cs. split; [in_rules | exact Hs].
  Qed.

  (** ** Le pas construit est un pas [run1] de la plateforme privilégiée *)
  Local Notation prelated := (@KamiPrivEnd.prelated Registers mem instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).
  Local Notation pstep := (@KamiPrivEnd.pstep Registers mem).

  (* [lem] : le lemme de cas de T-priv de la règle tirée ; [Hstep] : le pas construit *)
  Ltac kcase lem Hstep :=
    edestruct lem as (rm2 & h2 & md2 & t & HL & HS & (x' & Hp' & Hr' & Ho') & HP'); try eassumption;
    eexists _, _, (mkMPrivMachine rm2 (of_hw h2) md2);
    split; [exact Hstep | split; [ | exact HP']];
    econstructor;
    [ eapply KamiPrivEnd.reachable_step; eassumption | exact HS | exact Hp' | exact Hr' | exact Ho'
    | eapply KamiRiscv.KamiSeqCons; eassumption ].

  (** Programme chargé : de tout état de [proc] relié à [s], un pas de [proc] mène à un état relié à une issue
      [s'] du pas [run1] de la spécification (pour tout [P] tel que [pstep s P], [P s']). *)
  Theorem proc_exec_progress (km : RegsT) (kt : list LabelT) (s : MPrivMachine) :
    prelated (km, kt) s ->
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) true) ->
    (exists b, FMap.M.find "mtip"%string km = Some (existT _ (SyntaxKind Bool) b)) ->
    forall P, pstep s P ->
    exists kupd klbl s', Step kamiProc km kupd klbl /\ prelated (FMap.M.union kupd km, klbl :: kt) s' /\ P s'.
  Proof.
    intros Hrel Hpt Hmtip P HP.
    inversion Hrel as [km' kt' eventTrace rm h md x Hreach Hsr Hpriv Hhw Hok Hseq]. subst.
    pose proof Hreach as Hkinv.
    apply scmm_inv_ok in Hkinv; [|reflexivity|apply KamiRiscvStep.pgm_init_not_mmio; assumption].
    pose proof (proj2 (HP false)) as HPd.
    destruct (exec_fires km Hkinv Hpt (ex_intro _ x Hpriv) Hmtip) as (r & kupd & cs & Hin & Hstep).
    unfold exec_rules in Hin. simpl in Hin.
    destruct Hin as [E | [E | [E | [E | [E | [E | [E | [ ] ] ] ] ] ] ] ]; subst r.
    - kcase (@KamiRiscvStep.kamiStep_priv_case_execLd_D) Hstep.
    - kcase (@KamiRiscvStep.kamiStep_priv_case_execLdZ_D) Hstep.
    - kcase (@KamiRiscvStep.kamiStep_priv_case_execSt_D) Hstep.
    - kcase (@KamiRiscvStep.kamiStep_priv_case_execLdF_D) Hstep.
    - kcase (@KamiRiscvStep.kamiStep_priv_case_execStF_D) Hstep.
    - kcase (@KamiRiscvStep.kamiStep_priv_case_execNm) Hstep.
    - kcase (@KamiRiscvStep.kamiStep_priv_case_execNmZ) Hstep.
  Qed.

  (** ** Le chargement du programme ([pinit = false]) *)
  Local Notation ofsK := (SyntaxKind (Bit (Z.to_nat instrMemSizeLg))).
  Local Notation pgmK := (SyntaxKind (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))).
  Local Notation memK := (SyntaxKind (Vector (Bit BitsPerByte) (Z.to_nat memSizeLg))).
  Local Notation ofsInc ofsv :=
    (evalExpr (BinBit (Add (Z.to_nat instrMemSizeLg)) (Var type ofsK ofsv) (Const type $1))).

  (** [pgmInit] : un mot de plus ; [pinitOfs] avance de 1, [pinit] n'est pas touché. *)
  Lemma pgmInit_fires (km : RegsT) (pinitv : bool) (ofsv : fullType type ofsK) (pgmv : fullType type pgmK)
    (memv : fullType type memK) :
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) pinitv) ->
    (km @["pinitOfs"])%fmap = Some (existT _ ofsK ofsv) ->
    (km @["pgm"])%fmap = Some (existT _ pgmK pgmv) ->
    (km @["mem"])%fmap = Some (existT _ memK memv) ->
    pinitv = false -> Zmod.not ofsv <> $0 ->
    exists pgm' : fullType type pgmK,
      Step kamiProc km (FMap.M.add "pgm"%string (existT _ pgmK pgm')
                          (FMap.M.add "pinitOfs"%string (existT _ ofsK (ofsInc ofsv)) (FMap.M.empty _)))
           (rule_label "pgmInit" (FMap.M.empty _)).
  Proof.
    intros Hpinit Hofs Hpgm Hmem Hpf Hne.
    pose proof (KamiRiscvStep.pgm_init_not_mmio instrMemSizeLg memSizeLg Hinstr1 Hinstr2 Hkmem1 Hkmemdisj ofsv) as Hmmio.
    eexists. eapply step_of_rule; [in_rules|].
    ksteps. kassert ltac:(apply evalNeg_true; exact Hpf). kassert ltac:(apply evalNegEq_true; exact Hne). ksteps.
    kmemop Hmmio true; ksteps.
    Unshelve. all: first [reflexivity | FMap.mdisj].
  Qed.

  (** [pgmInitEnd] : dernier mot ; [pinit] passe à [true]. *)
  Lemma pgmInitEnd_fires (km : RegsT) (pinitv : bool) (ofsv : fullType type ofsK) (pgmv : fullType type pgmK)
    (memv : fullType type memK) :
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) pinitv) ->
    (km @["pinitOfs"])%fmap = Some (existT _ ofsK ofsv) ->
    (km @["pgm"])%fmap = Some (existT _ pgmK pgmv) ->
    (km @["mem"])%fmap = Some (existT _ memK memv) ->
    pinitv = false -> Zmod.not ofsv = $0 ->
    exists pgm' : fullType type pgmK,
      Step kamiProc km (FMap.M.add "pgm"%string (existT _ pgmK pgm')
                          (FMap.M.add "pinit"%string (existT _ (SyntaxKind Bool) true)
                             (FMap.M.add "pinitOfs"%string (existT _ ofsK (evalExpr (Const type $0))) (FMap.M.empty _))))
           (rule_label "pgmInitEnd" (FMap.M.empty _)).
  Proof.
    intros Hpinit Hofs Hpgm Hmem Hpf Hz.
    pose proof (KamiRiscvStep.pgm_init_not_mmio instrMemSizeLg memSizeLg Hinstr1 Hinstr2 Hkmem1 Hkmemdisj ofsv) as Hmmio.
    subst pinitv.
    eexists. eapply step_of_rule; [in_rules|].
    ksteps. kassert ltac:(reflexivity). kassert ltac:(apply evalEq_true; exact Hz). ksteps.
    kmemop Hmmio true; ksteps.
    Unshelve. all: first [reflexivity | FMap.mdisj].
  Qed.

  (** ** Le registre [mtip] existe, de type [Bool], dans tout état atteignable *)
  (* Toute écriture de "mtip" dans l'action est de type [Bool] (prédicat syntaxique). *)
  Fixpoint MtipSafe {k} (a : ActionT type k) : Prop :=
    match a with
    | @MCall _ _ _ _ _ cont => forall v, MtipSafe (cont v)
    | @Let_ _ _ _ _ cont => forall v, MtipSafe (cont v)
    | @ReadNondet _ _ _ cont => forall v, MtipSafe (cont v)
    | @ReadReg _ _ _ _ cont => forall v, MtipSafe (cont v)
    | @WriteReg _ _ r k' _ cont => (r = "mtip"%string -> k' = SyntaxKind Bool) /\ MtipSafe cont
    | @IfElse _ _ _ _ a1 a2 cont => MtipSafe a1 /\ MtipSafe a2 /\ (forall v, MtipSafe (cont v))
    | @Assert_ _ _ _ cont => MtipSafe cont
    | @Displ _ _ _ cont => MtipSafe cont
    | @Return _ _ _ => True
    end.

  Lemma mtipsafe_sem (o : RegsT) k (a : ActionT type k) (u : UpdatesT) (cs : MethsT) (rv : type k) :
    MtipSafe a -> SemAction o a u cs rv ->
    FMap.M.find "mtip"%string u = None \/ exists b, FMap.M.find "mtip"%string u = Some (existT _ (SyntaxKind Bool) b).
  Proof.
    intros HS HA. induction HA; simpl in HS.
    - exact (IHHA (HS _)).
    - exact (IHHA (HS _)).
    - exact (IHHA (HS _)).
    - exact (IHHA (HS _)).
    - destruct HS as [Hk HS]. subst.
      match goal with |- context [FMap.M.add ?rr _ _] => destruct (string_dec rr "mtip"%string) as [E | Hne] end.
      + subst. specialize (Hk eq_refl). subst. right. eexists. rewrite FMap.M.find_add_1. reflexivity.
      + rewrite FMap.M.find_add_2 by (intro E; apply Hne; exact (eq_sym E)). exact (IHHA HS).
    - destruct HS as (HS1 & HS2 & HS3). subst. rewrite FMap.M.find_union.
      destruct (IHHA1 HS1) as [E1 | (b1 & E1)]; rewrite E1; [exact (IHHA2 (HS3 _)) | right; eexists; reflexivity].
    - destruct HS as (HS1 & HS2 & HS3). subst. rewrite FMap.M.find_union.
      destruct (IHHA1 HS2) as [E1 | (b1 & E1)]; rewrite E1; [exact (IHHA2 (HS3 _)) | right; eexists; reflexivity].
    - exact (IHHA HS).
    - exact (IHHA HS).
    - left. apply FMap.M.find_empty.
  Qed.

  Ltac mtip_safe_body := simpl; repeat first [ progress intros | split | exact I | discriminate | reflexivity ].

  Lemma kamiProc_mtip_safe : forall (r : string) (a : Action Void),
    In {| attrName := r; attrType := a |} (getRules kamiProc) -> MtipSafe (a type).
  Proof.
    intros r a Hin. simpl in Hin.
    repeat (destruct Hin as [Hin | Hin]; [inversion Hin; subst; mtip_safe_body |]); contradiction.
  Qed.

  Lemma kamiProc_getDefsBodies : getDefsBodies kamiProc = nil.
  Proof. reflexivity. Qed.

  (* un pas conserve l'existence (et le type) de [mtip] *)
  Lemma step_mtip_keep (n u : RegsT) (l : LabelT) :
    Step kamiProc n u l ->
    (exists b, FMap.M.find "mtip"%string n = Some (existT _ (SyntaxKind Bool) b)) ->
    exists b, FMap.M.find "mtip"%string (FMap.M.union u n) = Some (existT _ (SyntaxKind Bool) b).
  Proof.
    intros Hstep (b & Hb).
    apply step_zero in Hstep; [|exact kamiProc_getDefsBodies]. destruct Hstep as [_ Hsub].
    rewrite FMap.M.find_union.
    inversion Hsub; subst.
    - exists b. rewrite FMap.M.find_empty. exact Hb.
    - exists b. rewrite FMap.M.find_empty. exact Hb.
    - match goal with
      | H : SemAction _ _ _ _ _, Hin : In _ (getRules _) |- _ =>
        destruct (mtipsafe_sem _ _ _ _ _ _ (kamiProc_mtip_safe _ _ Hin) H) as [E | (b' & E)]
      end; rewrite E; [exists b; exact Hb | exists b'; reflexivity].
    - match goal with H : In _ (getDefsBodies _) |- _ => rewrite kamiProc_getDefsBodies in H; destruct H end.
  Qed.

  Lemma mtip_reachable (km : RegsT) :
    Kami.Semantics.reachable km kamiProc ->
    exists b, FMap.M.find "mtip"%string km = Some (existT _ (SyntaxKind Bool) b).
  Proof.
    intros (sigma & Hb). inversion Hb as [a n Hms]. subst. clear Hb.
    remember (initRegs (getRegInits kamiProc)) as o0 eqn:Ho0.
    induction Hms as [o1 o2 Heq | o a2 n Hms IH u l Hstep].
    - subst o2. rewrite Ho0. eexists. simpl. kregmap_red. reflexivity.
    - exact (step_mtip_keep n u l Hstep (IH Ho0)).
  Qed.

  (** ** Terminaison du chargement : la mesure est le nombre de mots restants, [~pinitOfs] *)
  Definition initLeft (ofsv : fullType type ofsK) : nat := wordToNat (Zmod.not ofsv).

  Lemma wordToNat_zero sz : wordToNat (natToWord sz 0) = 0%nat.
  Proof.
    unfold wordToNat. rewrite unsigned_natToWord. simpl Z.of_nat.
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat sz) ltac:(lia) ltac:(lia)).
    rewrite Z.mod_0_l by lia. reflexivity.
  Qed.

  Lemma initLeft_zero ofsv : initLeft ofsv = 0%nat -> Zmod.not ofsv = $0.
  Proof. intros H. apply wordToNat_inj. rewrite wordToNat_zero. exact H. Qed.

  Lemma initLeft_succ ofsv m : initLeft ofsv = S m -> Zmod.not ofsv <> $0.
  Proof. intros H E. unfold initLeft in H. rewrite E, wordToNat_zero in H. discriminate H. Qed.

  Lemma initLeft_step ofsv m : initLeft ofsv = S m -> initLeft (ofsv + $1)%Zmod = m.
  Proof.
    intros H. pose proof (initLeft_succ ofsv m H) as Hne.
    pose proof (ProcDecInv.wnot_not_zero_wplusone Hne) as Hinc.
    unfold initLeft, wordToNat in *.
    rewrite unsigned_wnot in H |- *.
    pose proof (unsigned_range ofsv) as Ha. pose proof (unsigned_range (ofsv + $1)%Zmod) as Hb.
    assert (Hb1 : Zmod.unsigned (ofsv + $1)%Zmod = Zmod.unsigned ofsv + 1).
    { apply Z2Nat.inj; [lia | lia |]. rewrite Hinc, Z2Nat.inj_add by lia. reflexivity. }
    rewrite Hb1.
    replace (2 ^ Z.of_nat (Z.to_nat instrMemSizeLg) - 1 - (Zmod.unsigned ofsv + 1))
      with (2 ^ Z.of_nat (Z.to_nat instrMemSizeLg) - 1 - Zmod.unsigned ofsv - 1) by lia.
    rewrite Z2Nat.inj_sub by lia. rewrite H. simpl. lia.
  Qed.

  Lemma multistep_comp (o1 o2 o3 : RegsT) (l1 l2 : list LabelT) :
    Multistep kamiProc o1 o2 l1 -> Multistep kamiProc o2 o3 l2 -> Multistep kamiProc o1 o3 (l2 ++ l1).
  Proof.
    intros H1 H2. induction H2 as [a b E | o a n Hms IH u l Hstep].
    - subst. exact H1.
    - change ((l :: a) ++ l1) with (l :: a ++ l1). eapply Multi; [exact (IH H1) | exact Hstep].
  Qed.

  Lemma prelated_reachable (km : RegsT) (kt : list LabelT) (s : MPrivMachine) :
    prelated (km, kt) s -> Kami.Semantics.reachable km kamiProc.
  Proof. intros H. inversion H. assumption. Qed.

  (* le bégaiement : une règle de chargement ne change pas la machine reliée *)
  Ltac kinit_rel Hstep HS Hpr Hhw Hok Hseq L :=
    econstructor;
    [ eapply KamiPrivEnd.reachable_step; [eassumption | exact Hstep] | exact HS | exact Hpr | exact Hhw | exact Hok
    | exact (KamiRiscv.KamiSeqCons _ _ Hseq L nil (KamiRiscvStep.KamiSilent L eq_refl)) ].

  (** Depuis tout état relié où le programme n'est pas chargé, une suite de pas [pgmInit] puis [pgmInitEnd] atteint
      un état relié à la même machine où il l'est. *)
  Lemma init_phase (m : nat) : forall (km : RegsT) (kt : list LabelT) (s : MPrivMachine),
    prelated (km, kt) s ->
    forall (ofsv : fullType type ofsK),
    (km @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) false) ->
    (km @["pinitOfs"])%fmap = Some (existT _ ofsK ofsv) ->
    initLeft ofsv = m ->
    exists km' kt', Multistep kamiProc km km' kt' /\ prelated (km', kt' ++ kt) s /\
      (km' @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) true).
  Proof.
    induction m as [|m IH]; intros km kt s Hrel ofsv Hpinit Hofs Hm;
      inversion Hrel as [km' kt' eventTrace rm h md x Hreach Hsr Hpriv Hhw Hok Hseq]; subst;
      pose proof Hreach as Hkinv;
      (apply scmm_inv_ok in Hkinv; [|reflexivity|apply KamiRiscvStep.pgm_init_not_mmio; assumption]);
      pose proof Hkinv as Hkinv0;
      destruct Hkinv as [pcv Hpc rfv Hrf pinitv Hpinit2 ofsv2 Hofs2 pgmv Hpgm memv Hmem Hz Hpi];
      assert (Hpv : pinitv = false)
        by (rewrite Hpinit in Hpinit2; apply Some_inv in Hpinit2; apply Eqdep.EqdepTheory.inj_pair2 in Hpinit2; exact (eq_sym Hpinit2));
      assert (Hov : ofsv2 = ofsv)
        by (rewrite Hofs in Hofs2; apply Some_inv in Hofs2; apply Eqdep.EqdepTheory.inj_pair2 in Hofs2; exact (eq_sym Hofs2));
      subst ofsv2.
    - (* dernier mot : [pgmInitEnd] *)
      pose proof (initLeft_zero ofsv Hm) as Hz0.
      destruct (pgmInitEnd_fires km pinitv ofsv pgmv memv Hpinit2 Hofs Hpgm Hmem Hpv Hz0) as (pgm2 & Hstep).
      edestruct (@KamiRiscvStep.kamiStep_priv_case_pgmInitEnd) as (HS & Hcs & Hpr); try eassumption.
      eexists _, (_ :: nil). split; [| split].
      + eapply Multi; [apply NilMultistep; reflexivity | exact Hstep].
      + kinit_rel Hstep HS Hpr Hhw Hok Hseq (rule_label "pgmInitEnd" (FMap.M.empty _)).
      + rewrite FMap.M.find_union. rewrite FMap.M.find_add_2 by discriminate. rewrite FMap.M.find_add_1. reflexivity.
    - (* un mot de plus : [pgmInit], puis récurrence *)
      pose proof (initLeft_succ ofsv m Hm) as Hne.
      destruct (pgmInit_fires km pinitv ofsv pgmv memv Hpinit2 Hofs Hpgm Hmem Hpv Hne) as (pgm2 & Hstep).
      edestruct (@KamiRiscvStep.kamiStep_priv_case_pgmInit) as (HS & Hcs & Hpr); try eassumption.
      set (km1 := FMap.M.union (FMap.M.add "pgm"%string (existT _ pgmK pgm2)
                                   (FMap.M.add "pinitOfs"%string (existT _ ofsK (ofsInc ofsv)) (FMap.M.empty _))) km) in *.
      assert (Hrel1 : prelated (km1, rule_label "pgmInit" (FMap.M.empty _) :: kt) (mkMPrivMachine rm (of_hw h) md))
        by (kinit_rel Hstep HS Hpr Hhw Hok Hseq (rule_label "pgmInit" (FMap.M.empty _))).
      assert (Hpinit1 : (km1 @["pinit"])%fmap = Some (existT _ (SyntaxKind Bool) false)).
      { subst km1. rewrite FMap.M.find_union. rewrite FMap.M.find_add_2 by discriminate.
        rewrite FMap.M.find_add_2 by discriminate. rewrite FMap.M.find_empty. exact Hpinit. }
      assert (Hofs1 : (km1 @["pinitOfs"])%fmap = Some (existT _ ofsK (ofsv + $1)%Zmod)).
      { subst km1. rewrite FMap.M.find_union. rewrite FMap.M.find_add_2 by discriminate. rewrite FMap.M.find_add_1. reflexivity. }
      destruct (IH km1 (rule_label "pgmInit" (FMap.M.empty _) :: kt) _ Hrel1 _ Hpinit1 Hofs1 (initLeft_step ofsv m Hm))
        as (km2 & kt2 & Hms & Hrel2 & Hpt2).
      exists km2, (kt2 ++ rule_label "pgmInit" (FMap.M.empty _) :: nil). split; [| split].
      + apply (multistep_comp km km1 km2 _ _); [eapply Multi; [apply NilMultistep; reflexivity | exact Hstep] | exact Hms].
      + rewrite <- app_assoc. exact Hrel2.
      + exact Hpt2.
  Qed.

  (** ** Le théorème T14.2 : la spécification [proc] progresse toujours.
      De tout état de [proc] atteint depuis la mise sous tension et relié à une machine [s] de la plateforme privilégiée,
      pour tout [P] tel que tout pas [run1] depuis [s] mène dans [P] (pour les deux valeurs du fil de timer), il existe
      une suite finie de pas de [proc] menant à un état relié à une issue [s'] de ce pas, avec [P s']. *)
  Theorem proc_progress (km : RegsT) (kt : list LabelT) (s : MPrivMachine) :
    prelated (km, kt) s -> forall P, pstep s P ->
    exists km' kt' s', Multistep kamiProc km km' kt' /\ prelated (km', kt' ++ kt) s' /\ P s'.
  Proof.
    intros Hrel P HP.
    pose proof Hrel as Hrel0. inversion Hrel0 as [km' kt' eventTrace rm h md x Hreach Hsr Hpriv Hhw Hok Hseq]. subst.
    pose proof Hreach as Hkinv.
    apply scmm_inv_ok in Hkinv; [|reflexivity|apply KamiRiscvStep.pgm_init_not_mmio; assumption].
    destruct Hkinv as [pcv Hpc rfv Hrf pinitv Hpinit ofsv Hofs pgmv Hpgm memv Hmem Hz Hpi].
    destruct pinitv.
    - destruct (proc_exec_progress km kt _ Hrel Hpinit (mtip_reachable km Hreach) P HP) as (kupd & klbl & s2 & Hstep & Hrel2 & HP2).
      exists (FMap.M.union kupd km), (klbl :: nil), s2. split; [|split; [exact Hrel2 | exact HP2]].
      eapply Multi; [apply NilMultistep; reflexivity | exact Hstep].
    - destruct (init_phase (initLeft ofsv) km kt _ Hrel ofsv Hpinit Hofs eq_refl) as (km1 & kt1 & Hms & Hrel1 & Hpt1).
      destruct (proc_exec_progress km1 (kt1 ++ kt) _ Hrel1 Hpt1 (mtip_reachable km1 (prelated_reachable _ _ _ Hrel1)) P HP)
        as (kupd & klbl & s2 & Hstep & Hrel2 & HP2).
      exists (FMap.M.union kupd km1), (klbl :: kt1), s2. split; [|split; [exact Hrel2 | exact HP2]].
      eapply Multi; [exact Hms | exact Hstep].
  Qed.

End Progress.
