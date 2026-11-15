(** T6 : la mémoire et les files du matériel, comme modules Kami, raffinent [iom ++ mm].

    Le théorème final porte sur [p4mm = p4st ++ iom ++ mm] (Kami, [Ex/ProcMemCorrect.v]). Seul [p4st] est extrait
    en Verilog ; dans le matériel, [iom ++ mm] est tenu par deux files de deux places ([FIFO2] de bsc, [Top.bsv]) et
    par [system.v]. Ce fichier décrit ce remplaçant en Kami et démontre qu'il raffine [iom ++ mm] :
      - les files de requêtes et de réponses sont bornées ([simpleFifo]) au lieu des listes de [iom] ;
      - la mémoire ne sert que les adresses de la fenêtre RAM ([inRam]) et des registres de périphériques
        ([isDev]) ; toute autre requête reste sans réponse.
    Ce qui reste hors de Rocq : que [system.v] et [FIFO2.v] se comportent comme ce modèle (vérifié par SymbiYosys,
    docs/t6-system-formel.md), la latence d'un cycle de la RAM (le modèle sert une requête en un pas), et les
    périphériques eux-mêmes, qui restent l'appel externe [mmioExec]. *)
From Coq Require Import Bool String List.
Require Import Kami.Lib.CommonTactics Kami.Lib.ilist Kami.Lib.Word Kami.Lib.Struct Kami.Lib.FMap Kami.Lib.Indexer.
Require Import Kami.Syntax Kami.Semantics Kami.SemFacts Kami.RefinementFacts.
Require Import Kami.Wf Kami.Notations Kami.Tactics Kami.Decomposition.
Require Import Kami.Ex.MemTypes Kami.Ex.SC Kami.Ex.Fifo Kami.Ex.NativeFifo Kami.Ex.SimpleFifoCorrect Kami.Ex.MemAsync.

Set Implicit Arguments.

Section SysMem.
  Variables (addrSize maddrSize dataBytes: nat)
            (Hdb: {pdb & dataBytes = S pdb}).
  Variables (memInit: MemInit maddrSize)
            (ammio: AbsMMIO addrSize).

  (** La fenêtre RAM et les registres de périphériques que le système sert. *)
  Variables (inRam isDev: IsMMIOT addrSize).
  Hypothesis Hram: forall a, evalExpr (inRam type a) = true -> evalExpr (isMMIO type a) = false.
  Hypothesis Hdev: forall a, evalExpr (isDev type a) = true -> evalExpr (isMMIO type a) = true.

  Local Notation RqFromProc := (MemTypes.RqFromProc dataBytes (Bit addrSize)).
  Local Notation RsToProc := (MemTypes.RsToProc dataBytes).

  (** La mémoire du système : celle de [SC.mm], qui ne répond que dans la fenêtre RAM et aux périphériques. *)
  Definition mmWin :=
    MODULE {
      Register "mem" : Vector (Bit BitsPerByte) maddrSize <- memInit

      with Method "memOp" (a : Struct RqFromProc): Struct RsToProc :=
        LET addr <- #a!RqFromProc@."addr";

        If (isDev _ addr) then
          Call rs <- (mmioExec addrSize dataBytes)(#a);
          Ret #rs
        else
          Assert (inRam _ addr);
          If !(#a!RqFromProc@."op") then
            Read memv : Vector (Bit BitsPerByte) maddrSize <- "mem";
            LET addr <- #a!RqFromProc@."addr";
            LET ldval <- memLoadBytes dataBytes #addr #memv;
            Ret (STRUCT { "data" ::= #ldval } :: Struct RsToProc)
          else
            Read memv : Vector (Bit BitsPerByte) maddrSize <- "mem";
            LET addr <- #a!RqFromProc@."addr";
            LET val <- #a!RqFromProc@."data";
            LET byteEn <- #a!RqFromProc@."byteEn";
            Write "mem" <- memStoreBytes' dataBytes #addr #val Hdb #byteEn #memv;
            Ret (STRUCT { "data" ::= $$Default } :: Struct RsToProc)
          as na;
          Ret #na
        as na;
        Ret #na
    }.

  Definition mmS := SC.mm Hdb memInit ammio.

  Lemma mmWin_ModEquiv: ModPhoasWf mmWin.
  Proof. kequiv. Qed.

  Definition mm_eta (r: RegsT): option (sigT (fullType type)) := M.find "mem"%string r.
  Definition mm_ruleMap (_: RegsT) (r: string): option string := Some r.

  Lemma mmWin_refines_mm: mmWin <<== mmS.
  Proof.
    apply decompositionOne with (eta:= mm_eta) (ruleMap:= mm_ruleMap) (specRegName:= "mem"%string).
    - kequiv.
    - unfold theta, mm_eta; kdecompose_regmap_init; kinv_finish.
    - auto.
    - auto.
    - intros; inv H0; inv HInRules.
    - intros; inv H0.
      CommonTactics.dest_in; simpl in *; invertActionRep.
      all: rewrite ?liftToMap1_idElementwise_id; unfold mm_eta.
      + (* périphérique : la branche MMIO de [mm] *)
        assert (Hm: evalExpr (isMMIO type (argV Fin.F1)) = true) by (apply Hdev; auto).
        eexists; split.
        * eapply SingleMeth; [left; reflexivity| |reflexivity].
          simpl. eapply SemLet.
          eapply SemIfElseTrue;
            [| |exact Hm
             |eapply SemMCall; [|reflexivity|eapply SemReturn; reflexivity]
             |eapply SemReturn; reflexivity
             |reflexivity|reflexivity].
          all: auto.
        * unfold ConsistentUpdate; repeat split; intros; auto.
      + (* chargement dans la fenêtre RAM : la branche mémoire de [mm] *)
        assert (Hm: evalExpr (isMMIO type (argV Fin.F1)) = false) by (apply Hram; auto).
        match goal with Hf: M.find "mem"%string oImp = Some _ |- _ => rewrite Hf end.
        eexists; split.
        * eapply SingleMeth; [left; reflexivity| |reflexivity].
          simpl. eapply SemLet.
          eapply SemIfElseFalse;
            [| |exact Hm
             |eapply SemIfElseTrue;
                [| |simpl; symmetry; eassumption
                 |eapply SemReadReg;
                    [reflexivity|eapply SemLet; eapply SemLet; eapply SemReturn; reflexivity]
                 |eapply SemReturn; reflexivity
                 |reflexivity|reflexivity]
             |eapply SemReturn; reflexivity
             |reflexivity|reflexivity].
          all: auto.
        * unfold ConsistentUpdate; repeat split; intros; auto.
      + (* rangement dans la fenêtre RAM *)
        assert (Hm: evalExpr (isMMIO type (argV Fin.F1)) = false) by (apply Hram; auto).
        match goal with Hf: M.find "mem"%string oImp = Some _ |- _ => rewrite Hf end.
        eexists; split.
        * eapply SingleMeth; [left; reflexivity| |reflexivity].
          simpl. eapply SemLet.
          eapply SemIfElseFalse;
            [| |exact Hm
             |eapply SemIfElseFalse;
                [| |simpl; symmetry; eassumption
                 |eapply SemReadReg;
                    [reflexivity
                    |eapply SemLet; eapply SemLet; eapply SemLet;
                     eapply SemWriteReg; [|reflexivity|eapply SemReturn; reflexivity]]
                 |eapply SemReturn; reflexivity
                 |reflexivity|reflexivity]
             |eapply SemReturn; reflexivity
             |reflexivity|reflexivity].
          all: auto.
        * unfold ConsistentUpdate; repeat split; intros; auto.
          unfold theta.
          match goal with Hf: M.find "mem"%string oImp = Some _ |- _ => rewrite Hf end.
          meq.
    - intros; subst.
      inv H0; inv H1; inv H3; inv H4.
      all: try (simpl in *; inv H2; inv H1; dest; repeat split; unfold getLabel; simpl; auto; fail).
      (* deux appels de [memOp] dans le même pas : impossible *)
      exfalso; clear HAction HAction0 HAction1 HAction2 Hsig Hsig0 HIn1 HIn2.
      CommonTactics.dest_in; simpl in *.
      inv H2; inv H1; dest; simpl in *; findeq.
  Qed.

  (** Le remplaçant de [iom ++ mm] : deux files bornées de [2 ^ S qsz] places, le relais de [iom], la mémoire
      restreinte. Avec [qsz = 0], ce sont les files de deux places de [Top.bsv]. *)
  Variable qsz: nat.

  Definition rqQ := simpleFifo "rqFromProc" (S qsz) (Struct RqFromProc).
  Definition rsQ := simpleFifo "rsToProc" (S qsz) (Struct RsToProc).
  Definition sysMem := (((rqQ ++ rsQ) ++ midQ addrSize dataBytes) ++ mmWin)%kami.

  Theorem sysMem_refines_memAsync:
    sysMem <<== memAsync Hdb memInit ammio.
  Proof.
    unfold sysMem, memAsync, iom, ioQ.
    kmodular.
    - kmodular.
      + kmodular.
        * apply sfifo_refines_nsfifo.
        * apply sfifo_refines_nsfifo.
      + krefl.
    - apply mmWin_refines_mm.
  Qed.

End SysMem.
