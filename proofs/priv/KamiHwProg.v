(** * T14.5 (partie matérielle) : tout pas de la spécification se réalise par une suite de pas du pipeline [p4mm]

    Depuis un état [o] de [p4mm] atteint depuis la mise sous tension, relié par [KamiPipeRelD.PipeRel] (T14.3) à un
    état [km] de [proc], lui-même relié par [KamiPrivEnd.prelated] (T-priv) à une machine [s] de la plateforme
    privilégiée : pour tout [P] tel que tout pas [run1] depuis [s] mène dans [P] ([pstep s P]), une suite finie de pas
    de [p4mm] mène à un état relié (par les deux relations) à une issue [s'] du pas, avec [P s'] ([spec_step]).

    Méthode.  [KamiPipeProg.p4mm_progress] (T14.4) donne une suite de pas de [p4mm] qui finit par une règle
    retirante ; [KamiPipeRelD.p4mm_step_rel] (T14.3) la lit pas à pas dans [proc] ; chaque pas de [proc] est classé
    ([proc_step_class]) : une règle d'exécution est un pas [run1] (lemmes de cas de T-priv,
    [kamiStep_priv_case_exec*]) ; sinon le pas bégaie ([KamiPrivEnd.pkstep1_sound]) et la mesure du chargement
    ([MuIs] : 0 si le programme est chargé, [1 + #(~pinitOfs)] sinon) ne croît pas, et décroît strictement pour
    [pgmInit]/[pgmInitEnd] — les seules règles non d'exécution que T14.4 peut finir par lire.  [p4mm_ev] itère le long
    d'une exécution de la spécification décrite par [Ev] (« toute exécution finit par atteindre [Q] », pas avec
    interruptions compris) ; [p4mm_spec_progress] part d'une trace quelconque de [p4mm].

    Axiomes : ceux de T-priv, T14.3 et T14.4 ([functional_extensionality_dep], [eq_rect_eq]). *)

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
Require processor.KamiPipeRel processor.KamiPipeRelD processor.KamiPipeProg.

Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Notation nwidth := (Z.to_nat width).
#[local] Existing Instance BW.

(** ** Inversion d'un pas d'une règle donnée (tactiques de [KamiRiscvStep], locales à sa section) *)
Local Ltac subst_after_destr H ::= idtac.

Ltac kinvert_more :=
  kinvert;
  try (repeat
         match goal with
         | [H: Semantics.annot ?klbl = Some _ |- _] => rewrite H in *
         | [H: (_ :: _)%struct = (_ :: _)%struct |- _] =>
           inversion H; subst; clear H
         end; discriminate).

Ltac invertActionRep_nosimpl :=
  repeat
    match goal with
    | H: (_ :: _)%struct = (_ :: _)%struct |- _ => CommonTactics.inv H
    | H: SemAction _ _ _ _ _ |- _ =>
      apply inversionSemAction in H; CommonTactics.dest
    | H: if ?c
         then SemAction _ _ _ _ _ /\ _ /\ _ /\ _
         else SemAction _ _ _ _ _ /\ _ /\ _ /\ _ |- _ =>
      repeat autounfold with MethDefs;
      match goal with
      | H: if ?c
           then SemAction _ _ _ _ _ /\ _ /\ _ /\ _
           else SemAction _ _ _ _ _ /\ _ /\ _ /\ _ |- _ =>
        let ic := fresh "ic" in
        remember c as ic; destruct ic; CommonTactics.dest
      end
    end.

Ltac kinv_action_dest_nosimpl := kinv_red; invertActionRep_nosimpl.

(** Réduction de [M.find k] sur une carte de mises à jour construite ([M.union], [M.add], [M.empty]). *)
Ltac mfind_red :=
  repeat (rewrite ?FMap.M.find_union, ?FMap.M.find_empty;
          repeat (first [rewrite FMap.M.find_add_1 | rewrite FMap.M.find_add_2 by discriminate]);
          cbv iota).

(** ** « Toute exécution de la spécification finit par atteindre [Q] », interruptions comprises *)
Section Ev.
  Context {Registers: map.map Z word} {mem: map.map word byte}.
  Local Notation PM := (@MPrivMachine _ _ mem Registers).

  Inductive Ev (Q: PM -> Prop) : PM -> Prop :=
  | EvDone: forall s, Q s -> Ev Q s
  | EvStep: forall s (P: PM -> Prop), pstep s P -> (forall s', P s' -> Ev Q s') -> Ev Q s.

  Lemma Ev_weaken (Q1 Q2: PM -> Prop) (s: PM) : Ev Q1 s -> (forall u, Q1 u -> Q2 u) -> Ev Q2 s.
  Proof.
    intros H HQ. induction H as [s HQ1 | s P HP Hc IH].
    - apply EvDone. exact (HQ s HQ1).
    - apply (EvStep _ s P HP). intros s' Hs'. exact (IH s' Hs').
  Qed.
End Ev.

Section HwProg.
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

  Local Notation PM := (@MPrivMachine _ _ mem Registers).
  Local Notation kamiProc := (KamiRiscvStep.kamiProc instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).
  Local Notation kmi := (KamiRiscvStep.kamiMemInit memSizeLg memInit).
  Local Notation ammio := (kami_AbsMMIO (Z.to_N memSizeLg)).
  Local Notation p4mmK := (KamiRiscv.p4mm instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).
  Local Notation PR := (KamiPipeRelD.PipeRel Hinstr kmi ammio).
  Local Notation prelated := (@KamiPrivEnd.prelated Registers mem instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).
  Local Notation eqseq := (equivalentLabelSeq (liftToMap1 (idElementwise (A:={x : SignatureT & SignT x})))).
  Local Notation ofsK := (SyntaxKind (Bit (Z.to_nat instrMemSizeLg))).

  (** ** Petits lemmes *)
  Lemma multistep_app (m: Modules) (o1 o2 o3: RegsT) (l1 l2: list LabelT) :
    Multistep m o1 o2 l1 -> Multistep m o2 o3 l2 -> Multistep m o1 o3 (l2 ++ l1).
  Proof.
    intros H1 H2. induction H2 as [a b E | o a n Hms IH u l Hstep].
    - subst. exact H1.
    - change ((l :: a) ++ l1) with (l :: a ++ l1). eapply Multi; [exact (IH H1) | exact Hstep].
  Qed.

  Lemma eqseq_app (a b c d: list LabelT) : eqseq a c -> eqseq b d -> eqseq (a ++ b) (c ++ d).
  Proof. intros H1 H2. induction H1; simpl; [exact H2 | constructor; assumption]. Qed.

  Lemma some_inj (K: FullKind) (a b: fullType type K) :
    Some (existT (fullType type) K a) = Some (existT (fullType type) K b) -> a = b.
  Proof. intros H. apply Eqdep.EqdepTheory.inj_pair2. injection H. auto. Qed.

  Lemma evalNegEq_neq k (e1 e2 : Expr type (SyntaxKind k)) :
    evalExpr (UniBool NegB (Eq e1 e2)) = true -> evalExpr e1 <> evalExpr e2.
  Proof.
    intros H E. simpl in H. rewrite E in H.
    destruct (isEq k (evalExpr e2) (evalExpr e2)); [discriminate H | apply n; reflexivity].
  Qed.

  Lemma prelated_reach (km: RegsT) (kt: list LabelT) (s: PM) :
    prelated (km, kt) s -> Kami.Semantics.reachable km kamiProc.
  Proof. intros H. inversion H. assumption. Qed.

  (** ** Les règles de [proc] *)
  Definition exec_rules : list string :=
    ["execLd"; "execLdZ"; "execSt"; "execLdF"; "execStF"; "execNm"; "execNmZ"]%string.
  Definition proc_rules : list string :=
    List.app ["pgmInit"; "pgmInitEnd"]%string (List.app exec_rules ["irqSample"]%string).
  (** Les règles de [proc] que T14.4 peut lire au pas retirant ([KamiPipeRelD.specRule]). *)
  Definition final_rules : list string := List.app exec_rules ["pgmInit"; "pgmInitEnd"]%string.

  Ltac in_list := simpl; repeat (first [left; reflexivity | right]).

  Lemma kamiProc_getDefsBodies : getDefsBodies kamiProc = nil.
  Proof. reflexivity. Qed.

  Lemma rule_in_names (r: string) (a: Action Void) :
    In {| attrName := r; attrType := a |} (getRules kamiProc) -> In r proc_rules.
  Proof.
    intros Hin. simpl in Hin.
    repeat (destruct Hin as [E | Hin];
            [ apply (f_equal (@attrName _)) in E; simpl in E; subst r; unfold proc_rules, exec_rules; in_list | ]).
    destruct Hin.
  Qed.

  (** Un pas de [proc] : pas vide (aucune mise à jour), ou une seule règle, de nom dans [proc_rules]. *)
  Lemma step_cases (km u: RegsT) (l: LabelT) : Step kamiProc km u l ->
    defs l = FMap.M.empty _ /\
    (((annot l = None \/ annot l = Some None) /\ u = FMap.M.empty _) \/
     (exists r, annot l = Some (Some r) /\ In r proc_rules)).
  Proof.
    intros Hs. destruct (step_zero kamiProc_getDefsBodies Hs) as [Hd Hsub]. split; [exact Hd|].
    revert Hsub. destruct (annot l) as [[r|]|] eqn:Ha; intros Hsub.
    - right. exists r. split; [reflexivity|].
      inversion Hsub; subst. eapply rule_in_names; eassumption.
    - left. split; [right; reflexivity|]. inversion Hsub; subst; reflexivity.
    - left. split; [left; reflexivity|]. inversion Hsub; subst; reflexivity.
  Qed.

  (** ** Effet des règles de chargement et de [irqSample] sur [pinit] et [pinitOfs] *)
  Lemma pgmInit_effect km1 kupd cs :
    Step kamiProc km1 kupd {| annot := Some (Some "pgmInit"%string); defs := FMap.M.empty _; calls := cs |} ->
    exists ofsv : fullType type ofsK,
      FMap.M.find "pinit"%string km1 = Some (existT _ (SyntaxKind Bool) false) /\
      FMap.M.find "pinitOfs"%string km1 = Some (existT _ ofsK ofsv) /\
      Zmod.not ofsv <> $0 /\
      FMap.M.find "pinit"%string (FMap.M.union kupd km1) = Some (existT _ (SyntaxKind Bool) false) /\
      FMap.M.find "pinitOfs"%string (FMap.M.union kupd km1) = Some (existT _ ofsK (ofsv + $1)%Zmod).
  Proof.
    intros Hstep. kinvert_more. kinv_action_dest_nosimpl.
    all: match goal with
         | [Hb: (?k1 @[ "pinit"])%fmap = Some (existT _ _ ?b),
            Ho: (?k2 @[ "pinitOfs"])%fmap = Some (existT _ _ ?o),
            Ha: evalExpr (UniBool NegB (Var type (SyntaxKind Bool) ?b)) = true,
            Hn: evalExpr (UniBool NegB (Eq _ _)) = true |- _] =>
           assert (Hbf: b = false) by (destruct b; [cbn in Ha; discriminate Ha | reflexivity]); subst b;
           exists o; split; [exact Hb|]; split; [exact Ho|]; split; [exact (evalNegEq_neq _ _ _ Hn)|]
         end.
    all: subst; split; mfind_red.
    all: first [assumption | reflexivity].
  Qed.

  Lemma pgmInitEnd_effect km1 kupd cs :
    Step kamiProc km1 kupd {| annot := Some (Some "pgmInitEnd"%string); defs := FMap.M.empty _; calls := cs |} ->
    FMap.M.find "pinit"%string km1 = Some (existT _ (SyntaxKind Bool) false) /\
    FMap.M.find "pinit"%string (FMap.M.union kupd km1) = Some (existT _ (SyntaxKind Bool) true).
  Proof.
    intros Hstep. kinvert_more. kinv_action_dest_nosimpl.
    all: match goal with
         | [Hb: (?k1 @[ "pinit"])%fmap = Some (existT _ _ ?b),
            Ha: evalExpr (UniBool NegB (Var type (SyntaxKind Bool) ?b)) = true |- _] =>
           assert (Hbf: b = false) by (destruct b; [cbn in Ha; discriminate Ha | reflexivity]); subst b;
           split; [exact Hb|]
         end.
    all: subst; mfind_red.
    all: first [assumption | reflexivity].
  Qed.

  Lemma irqSample_effect km1 kupd cs :
    Step kamiProc km1 kupd {| annot := Some (Some "irqSample"%string); defs := FMap.M.empty _; calls := cs |} ->
    FMap.M.find "pinit"%string (FMap.M.union kupd km1) = FMap.M.find "pinit"%string km1 /\
    FMap.M.find "pinitOfs"%string (FMap.M.union kupd km1) = FMap.M.find "pinitOfs"%string km1.
  Proof.
    intros Hstep. kinvert_more. kinv_action_dest_nosimpl.
    all: subst; split; mfind_red.
    all: first [assumption | reflexivity].
  Qed.

  (** ** La mesure du chargement : 0 si le programme est chargé, [1 + #(~pinitOfs)] sinon *)
  Definition initLeft (ofsv : fullType type ofsK) : nat := wordToNat (Zmod.not ofsv).

  Lemma wordToNat_zero sz : wordToNat (natToWord sz 0) = 0%nat.
  Proof.
    unfold wordToNat. rewrite unsigned_natToWord. simpl Z.of_nat.
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat sz) ltac:(lia) ltac:(lia)).
    rewrite Z.mod_0_l by lia. reflexivity.
  Qed.

  Lemma initLeft_zero ofsv : initLeft ofsv = 0%nat -> Zmod.not ofsv = $0.
  Proof. intros H. apply wordToNat_inj. rewrite wordToNat_zero. exact H. Qed.

  Lemma initLeft_step ofsv m : initLeft ofsv = S m -> initLeft (ofsv + $1)%Zmod = m.
  Proof.
    intros H.
    assert (Hne : Zmod.not ofsv <> $0) by (intro E; unfold initLeft in H; rewrite E, wordToNat_zero in H; discriminate H).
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

  Definition MuIs (km: RegsT) (m: nat) : Prop :=
    (FMap.M.find "pinit"%string km = Some (existT _ (SyntaxKind Bool) true) /\ m = 0%nat) \/
    (exists ofsv, FMap.M.find "pinit"%string km = Some (existT _ (SyntaxKind Bool) false) /\
                  FMap.M.find "pinitOfs"%string km = Some (existT _ ofsK ofsv) /\ m = S (initLeft ofsv)).

  Lemma muis_exists (km: RegsT) : Kami.Semantics.reachable km kamiProc -> exists m, MuIs km m.
  Proof.
    intros Hre. apply scmm_inv_ok in Hre; [|reflexivity|apply KamiRiscvStep.pgm_init_not_mmio; assumption].
    destruct Hre as [pcv Hpc rfv Hrf pinitv Hpinit ofsv Hofs pgmv Hpgm memv Hmem Hz Hpi].
    destruct pinitv.
    - exists 0%nat. left. split; [exact Hpinit | reflexivity].
    - exists (S (initLeft ofsv)). right. exists ofsv. split; [exact Hpinit|]. split; [exact Hofs | reflexivity].
  Qed.

  Lemma muis_same (km km': RegsT) (m: nat) : MuIs km m ->
    FMap.M.find "pinit"%string km' = FMap.M.find "pinit"%string km ->
    FMap.M.find "pinitOfs"%string km' = FMap.M.find "pinitOfs"%string km -> MuIs km' m.
  Proof. intros H E1 E2. unfold MuIs in *. rewrite E1, E2. exact H. Qed.

  Lemma muis_pgmInit (km km': RegsT) (m: nat) (ofsv: fullType type ofsK) :
    MuIs km m ->
    FMap.M.find "pinit"%string km = Some (existT _ (SyntaxKind Bool) false) ->
    FMap.M.find "pinitOfs"%string km = Some (existT _ ofsK ofsv) -> Zmod.not ofsv <> $0 ->
    FMap.M.find "pinit"%string km' = Some (existT _ (SyntaxKind Bool) false) ->
    FMap.M.find "pinitOfs"%string km' = Some (existT _ ofsK (ofsv + $1)%Zmod) ->
    exists m', MuIs km' m' /\ (m' < m)%nat.
  Proof.
    intros [[Ht _] | (o & Hf & Ho & Hm)] Hf0 Ho0 Hne Hf1 Ho1.
    - rewrite Ht in Hf0. apply some_inj in Hf0. discriminate Hf0.
    - rewrite Ho in Ho0. apply some_inj in Ho0. subst o m.
      destruct (initLeft ofsv) as [|k] eqn:Hk.
      + exfalso. exact (Hne (initLeft_zero ofsv Hk)).
      + exists (S k). split; [|lia]. right. exists (ofsv + $1)%Zmod.
        split; [exact Hf1|]. split; [exact Ho1|]. rewrite (initLeft_step ofsv k Hk). reflexivity.
  Qed.

  Lemma muis_pgmInitEnd (km km': RegsT) (m: nat) :
    MuIs km m ->
    FMap.M.find "pinit"%string km = Some (existT _ (SyntaxKind Bool) false) ->
    FMap.M.find "pinit"%string km' = Some (existT _ (SyntaxKind Bool) true) ->
    exists m', MuIs km' m' /\ (m' < m)%nat.
  Proof.
    intros [[Ht _] | (o & Hf & Ho & Hm)] Hf0 Hf1.
    - rewrite Ht in Hf0. apply some_inj in Hf0. discriminate Hf0.
    - exists 0%nat. split; [left; split; [exact Hf1 | reflexivity] | lia].
  Qed.

  (** ** Un pas d'une règle d'exécution est un pas [run1] (lemmes de cas de T-priv) *)
  Ltac kcase lem Hstep :=
    edestruct lem as (rm2 & h2 & md2 & tev & HL & HS & (x' & Hp' & Hr' & Ho') & HP'); try eassumption;
    exists (mkMPrivMachine rm2 (of_hw h2) md2); split; [ | exact HP'];
    econstructor;
    [ eapply KamiPrivEnd.reachable_step; eassumption | exact HS | exact Hp' | exact Hr' | exact Ho'
    | eapply KamiRiscv.KamiSeqCons; eassumption ].

  Lemma exec_progress (km: RegsT) (kt: list LabelT) (s: PM) (P: PM -> Prop) (u: RegsT) (lc: MethsT) (r: string) :
    prelated (km, kt) s -> pstep s P ->
    Step kamiProc km u {| annot := Some (Some r); defs := FMap.M.empty _; calls := lc |} ->
    In r exec_rules ->
    exists s', prelated (FMap.M.union u km, {| annot := Some (Some r); defs := FMap.M.empty _; calls := lc |} :: kt) s'
               /\ P s'.
  Proof.
    intros Hrel HP Hstep Hin.
    inversion Hrel as [km' kt' eventTrace rm h md x Hreach Hsr Hpriv Hhw Hok Hseq]. subst.
    pose proof Hreach as Hkinv.
    apply scmm_inv_ok in Hkinv; [|reflexivity|apply KamiRiscvStep.pgm_init_not_mmio; assumption].
    pose proof (proj2 (HP false)) as HPd.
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

  (** ** Classement d'un pas de [proc] : un pas [run1], ou un bégaiement qui ne fait pas croître la mesure et la
      fait décroître pour [pgmInit]/[pgmInitEnd] *)
  Lemma proc_step_class (km: RegsT) (tk: list LabelT) (s: PM) (P: PM -> Prop) (m: nat) (u: RegsT) (l: LabelT) :
    prelated (km, tk) s -> pstep s P -> MuIs km m -> Step kamiProc km u l ->
    (exists s', prelated (FMap.M.union u km, l :: tk) s' /\ P s') \/
    (prelated (FMap.M.union u km, l :: tk) s /\
     exists m', MuIs (FMap.M.union u km) m' /\ (m' <= m)%nat /\
                (forall r, annot l = Some (Some r) -> In r final_rules -> (m' < m)%nat)).
  Proof.
    intros Hrel HP HMu Hs.
    destruct (KamiPrivEnd.pkstep1_sound instrMemSizeLg memSizeLg Hinstr1 Hinstr2 Hkmem1 Hkmem2 Hkmemdisj memInit
                Registers_ok mem_ok (km, tk) (FMap.M.union u km, l :: tk) s P Hrel
                (KamiPrivEnd.PKStep instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit km tk u l Hs) HP)
      as [Hst | Hpr]; [ | left; exact Hpr].
    destruct (step_cases km u l Hs) as [Hd [[Hann Hu] | (r & Hann & Hin)]].
    - right. split; [exact Hst|]. subst u. exists m.
      split; [rewrite ?FMap.M.union_empty_L, ?FMap.M.union_empty_R; exact HMu|]. split; [lia|].
      intros r Hr. destruct Hann as [E | E]; rewrite E in Hr; discriminate Hr.
    - destruct l as [la ld lc]. simpl in Hd, Hann. subst la ld.
      destruct (in_dec string_dec r exec_rules) as [Hex | Hnex].
      + left. exact (exec_progress km tk s P u lc r Hrel HP Hs Hex).
      + right. split; [exact Hst|].
        unfold proc_rules, exec_rules in Hin. simpl in Hin.
        destruct Hin as [E | [E | [E | [E | [E | [E | [E | [E | [E | [E | [ ] ] ] ] ] ] ] ] ] ] ]; subst r;
          try (solve [exfalso; apply Hnex; unfold exec_rules; in_list]).
        * destruct (pgmInit_effect km u lc Hs) as (ofsv & Hf0 & Ho0 & Hne & Hf1 & Ho1).
          destruct (muis_pgmInit km _ m ofsv HMu Hf0 Ho0 Hne Hf1 Ho1) as (m' & HM' & Hlt).
          exists m'. split; [exact HM'|]. split; [lia|]. intros; exact Hlt.
        * destruct (pgmInitEnd_effect km u lc Hs) as (Hf0 & Hf1).
          destruct (muis_pgmInitEnd km _ m HMu Hf0 Hf1) as (m' & HM' & Hlt).
          exists m'. split; [exact HM'|]. split; [lia|]. intros; exact Hlt.
        * destruct (irqSample_effect km u lc Hs) as (E1 & E2).
          exists m. split; [exact (muis_same _ _ _ HMu E1 E2)|]. split; [lia|].
          intros r' Hr Hf. injection Hr as Hr. subst r'. exfalso.
          unfold final_rules, exec_rules in Hf. simpl in Hf.
          repeat (destruct Hf as [Hf | Hf]; [discriminate Hf | ]). exact Hf.
  Qed.

  (** Le pas retirant de T14.4 est lu dans [proc] comme une règle de [final_rules]. *)
  Lemma retiring_final (r r': string) :
    KamiPipeProg.retiring r = true -> In (Some r') (KamiPipeRelD.specRule r) -> In r' final_rules.
  Proof.
    intros Hr Hin. unfold KamiPipeProg.retiring in Hr.
    repeat (apply Bool.orb_true_iff in Hr; destruct Hr as [Hr | Hr]); apply String.eqb_eq in Hr; subst r;
      vm_compute in Hin;
      repeat (destruct Hin as [Hin | Hin]; [injection Hin as Hin; subst r'; unfold final_rules, exec_rules; in_list | ]);
      destruct Hin.
  Qed.

  (** ** Une « ronde » de T14.4 : une suite de pas de [p4mm] jusqu'au pas retirant, lue dans [proc] *)
  Lemma round (n: nat) (o: RegsT) (HR: KamiPipeProg.Retires Hinstr kmi ammio n o) :
    forall km tk s P m, Kami.Semantics.reachable o p4mmK -> PR o km -> prelated (km, tk) s -> pstep s P -> MuIs km m ->
    exists o' tp km' tk', Multistep p4mmK o o' tp /\ PR o' km' /\ eqseq tp tk' /\ Kami.Semantics.reachable o' p4mmK /\
      ((exists s', prelated (km', tk' ++ tk) s' /\ P s') \/
       (prelated (km', tk' ++ tk) s /\ exists m', MuIs km' m' /\ (m' < m)%nat)).
  Proof.
    induction HR as [o u l r Hs Ha Hr | n o u l Hs HR IH]; intros km tk s P m Hre HPR Hrel HP HMu.
    - destruct (KamiPipeRelD.p4mm_step_rel HPR Hs) as (u' & l' & Hs' & Heqv & HPR' & Hm).
      rewrite Ha in Hm. destruct Hm as (sr & Ha' & Hin).
      destruct (KamiPipeProg.retiring_spec Hinstr r sr Hr Hin) as [Hin' Hne].
      assert (Hs2: Step kamiProc km u' l') by exact Hs'.
      exists (FMap.M.union u o), [l], (FMap.M.union u' km), [l'].
      split; [eapply Multi; [apply NilMultistep; reflexivity | exact Hs] |].
      split; [exact HPR'|]. split; [constructor; [exact Heqv | constructor] |].
      split; [exact (KamiPipeProg.reachable_step Hinstr kmi ammio o u l Hre Hs) |].
      destruct (proc_step_class km tk s P m u' l' Hrel HP HMu Hs2) as [Hpr | (Hst & m' & HM' & Hle & Hlt)].
      + left. exact Hpr.
      + right. split; [exact Hst|]. exists m'. split; [exact HM'|].
        destruct sr as [r'|]; [|contradiction].
        exact (Hlt r' Ha' (retiring_final r r' Hr Hin')).
    - destruct (KamiPipeRelD.p4mm_step_rel HPR Hs) as (u' & l' & Hs' & Heqv & HPR' & _).
      assert (Hs2: Step kamiProc km u' l') by exact Hs'.
      pose proof (KamiPipeProg.reachable_step Hinstr kmi ammio o u l Hre Hs) as Hre1.
      destruct (proc_step_class km tk s P m u' l' Hrel HP HMu Hs2) as [Hpr | (Hst & m1 & HM1 & Hle & _)].
      + exists (FMap.M.union u o), [l], (FMap.M.union u' km), [l'].
        split; [eapply Multi; [apply NilMultistep; reflexivity | exact Hs] |].
        split; [exact HPR'|]. split; [constructor; [exact Heqv | constructor] |].
        split; [exact Hre1|]. left. exact Hpr.
      + destruct (IH (FMap.M.union u' km) (l' :: tk) s P m1 Hre1 HPR' Hst HP HM1)
          as (o2 & tp2 & km2 & tk2 & Hms2 & HPR2 & Heq2 & Hre2 & Hres).
        exists o2, (tp2 ++ [l]), km2, (tk2 ++ [l']).
        split; [eapply multistep_app; [eapply Multi; [apply NilMultistep; reflexivity | exact Hs] | exact Hms2] |].
        split; [exact HPR2|]. split; [apply eqseq_app; [exact Heq2 | constructor; [exact Heqv | constructor]] |].
        split; [exact Hre2|].
        rewrite <- app_assoc. simpl.
        destruct Hres as [Hpr | (Hst2 & m2 & HM2 & Hlt2)];
          [left; exact Hpr | right; split; [exact Hst2 | exists m2; split; [exact HM2 | lia]]].
  Qed.

  (** ** Un pas de la spécification se réalise par une suite finie de pas de [p4mm] *)
  Lemma spec_step (k: nat) : forall o km tk s P m, (m <= k)%nat ->
    Kami.Semantics.reachable o p4mmK -> PR o km -> prelated (km, tk) s -> pstep s P -> MuIs km m ->
    exists o' tp km' tk' s', Multistep p4mmK o o' tp /\ PR o' km' /\ eqseq tp tk' /\ Kami.Semantics.reachable o' p4mmK /\
      prelated (km', tk' ++ tk) s' /\ P s'.
  Proof.
    induction k as [|k IH]; intros o km tk s P m Hk Hre HPR Hrel HP HMu;
      destruct (KamiPipeProg.p4mm_progress Hinstr kmi ammio o Hre) as [n HR];
      destruct (round n o HR km tk s P m Hre HPR Hrel HP HMu)
        as (o1 & tp1 & km1 & tk1 & Hms1 & HPR1 & Heq1 & Hre1 & [(s1 & Hrel1 & HP1) | (Hst1 & m1 & HM1 & Hlt1)]).
    - exists o1, tp1, km1, tk1, s1. tauto.
    - lia.
    - exists o1, tp1, km1, tk1, s1. tauto.
    - assert (Hk1: (m1 <= k)%nat) by lia.
      destruct (IH o1 km1 (tk1 ++ tk) s P m1 Hk1 Hre1 HPR1 Hst1 HP HM1)
        as (o2 & tp2 & km2 & tk2 & s2 & Hms2 & HPR2 & Heq2 & Hre2 & Hrel2 & HP2).
      exists o2, (tp2 ++ tp1), km2, (tk2 ++ tk1), s2.
      split; [exact (multistep_app _ _ _ _ _ _ Hms1 Hms2)|]. split; [exact HPR2|].
      split; [exact (eqseq_app _ _ _ _ Heq2 Heq1)|]. split; [exact Hre2|].
      split; [rewrite <- app_assoc; exact Hrel2 | exact HP2].
  Qed.

  (** ** Le long d'une exécution de la spécification qui finit par atteindre [Q] *)
  Lemma p4mm_ev (Q: PM -> Prop) (s: PM) (HE: Ev Q s) : forall o km tk,
    Kami.Semantics.reachable o p4mmK -> PR o km -> prelated (km, tk) s ->
    exists o' tp km' tk' s', Multistep p4mmK o o' tp /\ eqseq tp tk' /\ prelated (km', tk' ++ tk) s' /\ Q s'.
  Proof.
    induction HE as [s HQ | s P HP Hc IH]; intros o km tk Hre HPR Hrel.
    - exists o, nil, km, nil, s. split; [apply NilMultistep; reflexivity|]. split; [constructor|].
      split; [exact Hrel | exact HQ].
    - destruct (muis_exists km (prelated_reach _ _ _ Hrel)) as (m & HMu).
      destruct (spec_step m o km tk s P m (le_n m) Hre HPR Hrel HP HMu)
        as (o1 & tp1 & km1 & tk1 & s1 & Hms1 & HPR1 & Heq1 & Hre1 & Hrel1 & HP1).
      destruct (IH s1 HP1 o1 km1 (tk1 ++ tk) Hre1 HPR1 Hrel1) as (o2 & tp2 & km2 & tk2 & s2 & Hms2 & Heq2 & Hrel2 & HQ2).
      exists o2, (tp2 ++ tp1), km2, (tk2 ++ tk1), s2.
      split; [exact (multistep_app _ _ _ _ _ _ Hms1 Hms2)|]. split; [exact (eqseq_app _ _ _ _ Heq2 Heq1)|].
      split; [rewrite <- app_assoc; exact Hrel2 | exact HQ2].
  Qed.

  (** ** Le théorème : depuis toute trace du pipeline, la suite d'une exécution de la spécification se réalise.
      Si [inv] vaut à la mise sous tension, est conservé par tout pas, et si depuis tout état qui vérifie [inv] toute
      exécution finit par atteindre [Q] ([Ev Q]), alors toute trace [t] de [p4mm] depuis la mise sous tension se
      prolonge en une trace [t' ++ t] qui est, aux étiquettes près, le journal MMIO d'une machine [s'] avec [Q s']. *)
  Theorem p4mm_spec_progress (inv Q: PM -> Prop) :
    inv (KamiPrivEnd.s_reset instrMemSizeLg memSizeLg memInit) ->
    (forall s, inv s -> pstep s inv) ->
    (forall s, inv s -> Ev Q s) ->
    forall (o: RegsT) (t: list LabelT), Behavior p4mmK o t ->
    exists (o': RegsT) (t': list LabelT) (s': PM) te,
      Multistep p4mmK o o' t' /\ KamiLabelSeqR (t' ++ t) te /\
      traces_related te (RiscvMachine.getLog (getMachine (mpbase s'))) /\ Q s'.
  Proof.
    intros H0 Hpres Hev o t Hb.
    assert (Hb': Behavior (KamiPipeRelD.p4mm Hinstr kmi ammio) o t) by exact Hb.
    destruct (KamiPipeRelD.p4mm_behavior_rel Hb') as (km & kt & Hbk & Heq & HPR & _).
    assert (Hms: Multistep kamiProc (initRegs (getRegInits kamiProc)) km kt) by (inversion Hbk; assumption).
    destruct (KamiPrivEnd.proc_priv_sound instrMemSizeLg memSizeLg Hinstr1 Hinstr2 Hkmem1 Hkmem2 Hkmemdisj memInit
                Registers_ok mem_ok inv H0 Hpres kt km Hms) as (s & Hrel & Hinv).
    destruct (p4mm_ev Q s (Hev s Hinv) o km kt (ex_intro _ t Hb) HPR Hrel)
      as (o' & tp & km' & tk' & s' & Hms' & Heq' & Hrel' & HQ).
    destruct (KamiPrivEnd.prelated_trace instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit km' (tk' ++ kt) s' Hrel')
      as (te & Hte & Htr).
    exists o', tp, s', te. split; [exact Hms'|]. split; [|split; [exact Htr | exact HQ]].
    eapply KamiRiscv.equivalentLabelSeq_preserves_KamiLabelSeqR; [| exact Hte].
    apply eqseq_app; assumption.
  Qed.
End HwProg.
