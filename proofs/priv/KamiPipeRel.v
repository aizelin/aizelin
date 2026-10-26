(** * T14.3 : relation d'états explicite entre le processeur pipeliné [p4mm] et la spécification [proc] — machinerie

    [KamiProc.proc_correct : p4mm <<== proc] est une inclusion de traces : elle ne dit rien de l'état du pipeline.
    Les fichiers [KamiPipeRel*.v] exportent, sous forme de lemmes utilisables hors des preuves de Kami, la relation
    d'états qui sous-tend cette preuve : une relation [PipeRel] entre états atteignables de [p4mm] et de [proc]
    (fonctionnelle : l'image est déterminée par les registres de [p4mm]), telle que tout pas ([Step]) de [p4mm] depuis
    un état relié est simulé par un pas de [proc] depuis l'état relié — un pas d'une règle d'exécution quand le
    pipeline retire une instruction, un pas vide (règle [None]) sinon — avec la même étiquette (mêmes appels externes
    [mmioExec]) et une correspondance explicite des noms de règles ([PipeRS], table [specRule]).

    Méthode : la preuve de Kami est une chaîne de raffinements ([fetchICache ⊑ fetcher], [fetchDecode ⊑ fetchNDecode],
    [p3st ⊑ pdec], [pdec ++ iom ⊑ pinst], puis inlining de [scmm]) obtenus chacun par [decompositionZero] (ou
    [decompositionZeroR_NoRuleMap]) avec une fonction d'états publique ([fetchICache_regMap], [fetchDecode_regMap],
    [p3st_pdec_regMap], [pdec_pinst_regRel]) et des invariants publics ([*_inv_ok]) ; seules les simulations règle par
    règle sont enfermées dans les [Qed].  On les rejoue (mêmes scripts) sous la forme d'hypothèses de
    [Decomposition.stepMapZero] (fichiers [KamiPipeRelA.v] à [KamiPipeRelD.v]), puis on compose : une simulation par
    pas ([StepSim]) se transporte par transitivité ([stepSim_trans]), par inlining ([inline_stepSim]) et à travers
    [ConcatMod] ([modular_stepSim], avec [ModularFacts.step_split]/[step_modular] et les lemmes d'étiquettes de
    [RefinementFacts]).  Ce fichier contient cette machinerie générique.

    Aucune preuve de Kami n'est modifiée.  Détail, limites et usage prévu (T14.4) : docs/t14-progres-pipeline.md §7. *)

From Coq Require Import Bool String List.
Require Import Kami.Lib.CommonTactics Kami.Lib.ilist Kami.Lib.Word.
Require Import Kami.Lib.Struct Kami.Lib.FMap Kami.Lib.StringEq Kami.Lib.Indexer.
Require Import Kami.Syntax Kami.Semantics Kami.SemFacts Kami.RefinementFacts Kami.Renaming Kami.Wf.
Require Import Kami.Inline Kami.InlineFacts Kami.Decomposition Kami.ModularFacts Kami.Notations Kami.Tactics.
Require Import Eqdep.

Set Implicit Arguments.

(** ** 1. Simulation par pas *)

Definition eqvLabel := equivalentLabel (liftToMap1 (@idElementwise _)).
Definition AnnotT := option (option string).

(** [StepSim ma mb R rr] : depuis deux états reliés par [R], tout pas de [ma] est simulé par un pas de [mb] avec une
    étiquette équivalente (mêmes méthodes définies et appelées, même présence d'une règle), les annotations (noms de
    règles) étant reliées par [rr], et les états d'arrivée de nouveau reliés par [R]. *)
Definition StepSim (ma mb: Modules) (R: RegsT -> RegsT -> Prop) (rr: AnnotT -> AnnotT -> Prop) :=
  forall o s u l, R o s -> Step ma o u l ->
    exists u' l', Step mb s u' l' /\ eqvLabel l l' /\ rr (annot l) (annot l') /\ R (M.union u o) (M.union u' s).

Lemma eqvLabel_refl: forall l, eqvLabel l l.
Proof.
  unfold eqvLabel, equivalentLabel; intros; rewrite idElementwiseId; unfold id.
  repeat split; destruct (annot l); auto.
Qed.

Lemma eqvLabel_trans: forall l1 l2 l3, eqvLabel l1 l2 -> eqvLabel l2 l3 -> eqvLabel l1 l3.
Proof.
  unfold eqvLabel, equivalentLabel; intros; rewrite idElementwiseId in *; unfold id in *; dest.
  repeat split; try congruence.
  destruct (annot l1), (annot l2), (annot l3); auto.
Qed.

Lemma reachable_step: forall m o u l, reachable o m -> Step m o u l -> reachable (M.union u o) m.
Proof.
  intros m o u l [t Hb] Hs; inv Hb; exists (l :: t); constructor; econstructor; eauto.
Qed.

Lemma reachable_KeysSubset:
  forall m, ValidRegsModules type m ->
            forall s, reachable s m -> M.KeysSubset s (namesOf (getRegInits m)).
Proof.
  intros m Hvr s [t Hb]; inv Hb.
  eapply validRegsModules_multistep_newregs_subset; eauto.
Qed.

Lemma initRegs_KeysSubset: forall m, M.KeysSubset (initRegs (getRegInits m)) (namesOf (getRegInits m)).
Proof.
  intros; unfold initRegs; rewrite rawInitRegs_namesOf; apply makeMap_KeysSubset.
Qed.

Lemma initRegs_concat:
  forall ma mb,
    DisjList (namesOf (getRegInits ma)) (namesOf (getRegInits mb)) ->
    initRegs (getRegInits (ma ++ mb)%kami) =
    M.union (initRegs (getRegInits ma)) (initRegs (getRegInits mb)).
Proof.
  intros; simpl; unfold initRegs.
  rewrite <-makeMap_union.
  - unfold rawInitRegs; rewrite map_app; auto.
  - rewrite <- !rawInitRegs_namesOf; auto.
Qed.

(** Appartenance d'une règle tirée aux règles du module, et test calculable d'appartenance / de disjonction de noms. *)
Lemma step_rule_in:
  forall m o u l r, Step m o u l -> annot l = Some (Some r) -> In r (namesOf (getRules m)).
Proof.
  intros m o u l r Hstep Hann.
  apply step_consistent in Hstep; inv Hstep.
  assert (Hann': annot l0 = Some (Some r)) by (destruct l0; simpl in *; auto).
  pose proof (substepsInd_rule_split HSubSteps Hann') as [ru [rcs [pu [pl [Hsub _]]]]].
  inv Hsub.
  unfold namesOf; apply in_map with (f:= @attrName _) in HInRules; auto.
Qed.

Fixpoint string_in (x: string) (l: list string): bool :=
  match l with
  | nil => false
  | y :: l' => if string_dec x y then true else string_in x l'
  end.

Lemma string_in_true: forall x l, string_in x l = true -> In x l.
Proof.
  induction l; simpl; intros; [discriminate|].
  destruct (string_dec x a); [left; auto|right; auto].
Qed.

Lemma string_in_false: forall x l, string_in x l = false -> ~ In x l.
Proof.
  induction l; simpl; intros; [tauto|].
  destruct (string_dec x a); [discriminate|].
  intros [?|?]; [congruence|eapply IHl; eauto].
Qed.

Lemma string_in_complete: forall x l, In x l -> string_in x l = true.
Proof.
  intros; destruct (string_in x l) eqn:E; [reflexivity|].
  apply string_in_false in E; contradiction.
Qed.

Lemma string_in_nin: forall x l, ~ In x l -> string_in x l = false.
Proof.
  intros; destruct (string_in x l) eqn:E; [|reflexivity].
  apply string_in_true in E; contradiction.
Qed.

Lemma disjList_check:
  forall l1 l2, forallb (fun x => negb (string_in x l2)) l1 = true -> DisjList l1 l2.
Proof.
  intros l1 l2 H e.
  destruct (string_in e l1) eqn:E1.
  - right; apply string_in_true in E1.
    rewrite forallb_forall in H; specialize (H e E1).
    apply negb_true_iff in H; apply string_in_false; auto.
  - left; apply string_in_false; auto.
Qed.

(** Transitivité. *)
Definition Rcomp (R1 R2: RegsT -> RegsT -> Prop) (o t: RegsT) := exists s, R1 o s /\ R2 s t.
Definition rrcomp (rr1 rr2: AnnotT -> AnnotT -> Prop) (a c: AnnotT) := exists b, rr1 a b /\ rr2 b c.

Lemma stepSim_trans:
  forall ma mb mc R1 R2 rr1 rr2,
    StepSim ma mb R1 rr1 -> StepSim mb mc R2 rr2 -> StepSim ma mc (Rcomp R1 R2) (rrcomp rr1 rr2).
Proof.
  unfold StepSim; intros ma mb mc R1 R2 rr1 rr2 H1 H2 o t u l [s [Hr1 Hr2]] Hstep.
  destruct (H1 _ _ _ _ Hr1 Hstep) as [u1 [l1 [Hs1 [He1 [Hrr1 HR1]]]]].
  destruct (H2 _ _ _ _ Hr2 Hs1) as [u2 [l2 [Hs2 [He2 [Hrr2 HR2]]]]].
  exists u2, l2.
  split; [exact Hs2|].
  split; [eapply eqvLabel_trans; eauto|].
  split; [exists (annot l1); auto|].
  exists (M.union u1 s); auto.
Qed.

(** Transport des traces. *)
Lemma stepSim_multistep:
  forall ma mb R rr, StepSim ma mb R rr ->
    forall o o' t, Multistep ma o o' t -> forall s, R o s ->
      exists s' t', Multistep mb s s' t' /\ equivalentLabelSeq (liftToMap1 (@idElementwise _)) t t' /\
                    R o' s' /\ Forall2 rr (map annot t) (map annot t').
Proof.
  intros ma mb R rr Hsim o o' t Hms; induction Hms; intros.
  - subst; exists s, nil.
    split; [constructor; auto|].
    split; [constructor|].
    split; [auto|constructor].
  - destruct (IHHms _ H) as [s' [t' [Hm [He [HR Hrr]]]]].
    destruct (Hsim _ _ _ _ HR HStep) as [u' [l' [Hs [He' [Hrr' HR']]]]].
    exists (M.union u' s'), (l' :: t').
    split; [econstructor; eauto|].
    split; [constructor; auto|].
    split; [auto|simpl; constructor; auto].
Qed.

Lemma stepSim_behavior:
  forall ma mb R rr, StepSim ma mb R rr ->
    R (initRegs (getRegInits ma)) (initRegs (getRegInits mb)) ->
    forall o t, Behavior ma o t ->
      exists s t', Behavior mb s t' /\ equivalentLabelSeq (liftToMap1 (@idElementwise _)) t t' /\
                   R o s /\ Forall2 rr (map annot t) (map annot t').
Proof.
  intros ma mb R rr Hsim Hinit o t Hb; inv Hb.
  destruct (stepSim_multistep Hsim HMultistepBeh _ Hinit) as [s' [t' [? [? [? ?]]]]].
  exists s', t'.
  split; [constructor; auto|].
  split; [auto|].
  split; auto.
Qed.

(** ** 2. Un niveau de décomposition fonctionnelle ([Decomposition.decompositionZero]) vu comme simulation par pas *)

Section LevelFunc.
  Variables (imp spec: Modules) (theta: RegsT -> RegsT) (rm: string -> option string).
  Hypotheses (HdefsImp: getDefsBodies imp = nil) (HdefsSpec: getDefsBodies spec = nil).
  Hypothesis (HsubstepRuleMap:
                forall oImp uImp rule csImp,
                  reachable oImp imp ->
                  Substep imp oImp uImp (Rle (Some rule)) csImp ->
                  exists uSpec,
                    Substep spec (theta oImp) uSpec (Rle (rm rule)) (liftToMap1 (@idElementwise _) csImp) /\
                    M.union uSpec (theta oImp) = theta (M.union uImp oImp)).

  Definition Rlev (o s: RegsT) := reachable o imp /\ reachable s spec /\ s = theta o.
  Definition rrFunc (a a': AnnotT) := a' = match a with Some (Some r) => Some (rm r) | x => x end.

  Lemma level_stepSim: StepSim imp spec Rlev rrFunc.
  Proof.
    unfold StepSim, Rlev; intros o s u l [Hro [Hrs ?]] Hstep; subst.
    pose proof (stepMapZero (@idElementwise _) theta (fun _ => rm) HdefsImp HdefsSpec HsubstepRuleMap Hro Hstep)
      as [uSpec [HstepS Hu]].
    exists uSpec, (xformLabelZero (@idElementwise _) (fun _ => rm) o l).
    split; [exact HstepS|].
    split.
    { unfold eqvLabel, equivalentLabel, xformLabelZero; destruct l as [a d c]; simpl.
      repeat split; destruct a as [[r|]|]; auto. }
    split.
    { destruct l as [a d c]; unfold rrFunc; simpl; destruct a as [[r|]|]; auto. }
    split; [eapply reachable_step; eauto|].
    split; [eapply reachable_step; eauto|].
    exact Hu.
  Qed.

  Lemma level_init:
    theta (initRegs (getRegInits imp)) = initRegs (getRegInits spec) ->
    Rlev (initRegs (getRegInits imp)) (initRegs (getRegInits spec)).
  Proof. unfold Rlev; intros; split; [apply reachable_init|split; [apply reachable_init|auto]]. Qed.
End LevelFunc.

(** ** 2 bis. Un niveau de décomposition relationnelle ([decompositionZeroR_NoRuleMap]) : la règle de la spécification
    est choisie par la preuve ; on l'encadre par un test booléen [srb rule srule]. *)

Section LevelRel.
  Variables (imp spec: Modules) (thetaR: RegsT -> RegsT -> Prop) (srb: string -> option string -> bool).
  Hypotheses (HdefsImp: getDefsBodies imp = nil) (HdefsSpec: getDefsBodies spec = nil).
  Hypothesis (HsubstepRuleMap:
                forall oImp uImp rule csImp,
                  reachable oImp imp ->
                  Substep imp oImp uImp (Rle (Some rule)) csImp ->
                  forall oSpec, thetaR oImp oSpec ->
                    exists srule uSpec,
                      Substep spec oSpec uSpec (Rle srule) (liftToMap1 (@idElementwise _) csImp) /\
                      thetaR (M.union uImp oImp) (M.union uSpec oSpec) /\
                      srb rule srule = true).

  Definition Rrel (o s: RegsT) := reachable o imp /\ reachable s spec /\ thetaR o s.
  Definition rrRel (a a': AnnotT) :=
    match a, a' with
    | Some (Some r), Some sr => srb r sr = true
    | Some None, Some None => True
    | None, None => True
    | _, _ => False
    end.

  Lemma levelR_stepSim: StepSim imp spec Rrel rrRel.
  Proof.
    unfold StepSim, Rrel; intros o s u l [Hro [Hrs Hth]] Hstep.
    pose proof Hstep as Hstep0.
    apply step_zero in Hstep0; [|exact HdefsImp].
    destruct Hstep0 as [Hdefs Hsub].
    destruct l as [ann ds cs]; simpl in *; subst ds.
    destruct ann as [[r|]|]; simpl in Hsub.
    - generalize HsubstepRuleMap; intro HSR.
      destruct (HSR _ _ _ _ Hro Hsub _ Hth) as [srule [uSpec [HsubS [HthS Hsrb]]]].
      assert (HstepS: Step spec s uSpec (getLabel (Rle srule) (liftToMap1 (@idElementwise _) cs)))
        by (apply substepZero_imp_step in HsubS; auto).
      exists uSpec, (getLabel (Rle srule) (liftToMap1 (@idElementwise _) cs)).
      split; [exact HstepS|].
      split.
      { unfold eqvLabel, equivalentLabel, getLabel; simpl; rewrite idElementwiseId; unfold id.
        repeat split; auto. }
      split; [simpl; exact Hsrb|].
      split; [eapply reachable_step; eauto|].
      split; [eapply reachable_step; eauto|].
      exact HthS.
    - inv Hsub.
      assert (HS: Substep spec s (M.empty _) (Rle None) (M.empty _)) by constructor.
      apply substepZero_imp_step in HS; auto.
      exists (M.empty _), (getLabel (Rle None) (M.empty _)).
      split; [exact HS|].
      split; [apply eqvLabel_refl|].
      split; [simpl; exact I|].
      rewrite !M.union_empty_L.
      split; [exact Hro|]; split; [exact Hrs|exact Hth].
    - inv Hsub.
      assert (HS: Substep spec s (M.empty _) (Meth None) (M.empty _)) by constructor.
      apply substepZero_imp_step in HS; auto.
      exists (M.empty _), (getLabel (Meth None) (M.empty _)).
      split; [exact HS|].
      split; [apply eqvLabel_refl|].
      split; [simpl; exact I|].
      rewrite !M.union_empty_L.
      split; [exact Hro|]; split; [exact Hrs|exact Hth].
  Qed.

  Lemma levelR_init:
    thetaR (initRegs (getRegInits imp)) (initRegs (getRegInits spec)) ->
    Rrel (initRegs (getRegInits imp)) (initRegs (getRegInits spec)).
  Proof. unfold Rrel; intros; split; [apply reachable_init|split; [apply reachable_init|auto]]. Qed.
End LevelRel.

(** ** 3. L'inlining ([InlineFacts.inlineF_correct_Step]) : même état, même étiquette *)

Section LevelInline.
  Variables (m mInl: Modules).
  Hypotheses (Hequiv: ModEquiv type typeUT m)
             (Hdms: NoDup (namesOf (getDefsBodies m)))
             (Hin: snd (inlineF m) = true)
             (HInl: mInl = fst (inlineF m)).

  Definition Rinl (o s: RegsT) := s = o /\ reachable o m /\ reachable s mInl.
  Definition rrEq (a a': AnnotT) := a' = a.

  Lemma inline_step: forall o u l, Step m o u l -> Step mInl o u l.
  Proof. intros; rewrite HInl; apply inlineF_correct_Step; auto. Qed.

  Lemma inline_stepSim: StepSim m mInl Rinl rrEq.
  Proof.
    unfold StepSim, Rinl, rrEq; intros o s u l [Hso [Hro Hrs]] Hstep; subst s.
    exists u, l.
    split; [apply inline_step; auto|].
    split; [apply eqvLabel_refl|].
    split; [reflexivity|].
    split; [reflexivity|].
    split; [eapply reachable_step; eauto|].
    eapply reachable_step; [exact Hrs|apply inline_step; exact Hstep].
  Qed.

  Lemma inline_init: Rinl (initRegs (getRegInits m)) (initRegs (getRegInits mInl)).
  Proof.
    unfold Rinl; split; [|split; apply reachable_init].
    rewrite HInl, <-(inlineF_preserves_regInits m); reflexivity.
  Qed.
End LevelInline.

(** ** 4. Levée d'une simulation à travers [ConcatMod] : si [ma] simule vers [mb], alors [ma ++ mc] vers [mb ++ mc]
    (mêmes hypothèses que [RefinementFacts.traceRefines_modular_interacting], plus la disjonction des noms de règles,
    toutes déchargées par les tactiques de Kami ou par calcul) *)

Section LevelModular.
  Variables (ma mb mc: Modules).
  Hypotheses (HmaEquiv: ModEquiv type typeUT ma)
             (HmbEquiv: ModEquiv type typeUT mb)
             (HmcEquiv: ModEquiv type typeUT mc).
  Hypotheses (Hacregs: DisjList (namesOf (getRegInits ma)) (namesOf (getRegInits mc)))
             (Hbcregs: DisjList (namesOf (getRegInits mb)) (namesOf (getRegInits mc)))
             (Hacval: ValidRegsModules type (ConcatMod ma mc))
             (Hbcval: ValidRegsModules type (ConcatMod mb mc)).
  Hypotheses (Hacdefs: DisjList (getDefs ma) (getDefs mc))
             (Haccalls1: DisjList (getCalls ma) (getIntCalls mc))
             (Haccalls2: DisjList (getIntCalls ma) (getCalls mc))
             (Hbcdefs: DisjList (getDefs mb) (getDefs mc))
             (Hbccalls1: DisjList (getCalls mb) (getIntCalls mc))
             (Hbccalls2: DisjList (getIntCalls mb) (getCalls mc)).
  Hypotheses (Hdisj1: DisjList (getExtDefs (ma ++ mc)%kami) (getCalls (mb ++ mc)%kami))
             (Hdisj2: DisjList (getExtCalls (ma ++ mc)%kami) (getDefs (mb ++ mc)%kami)).
  Hypothesis (Hrules: DisjList (namesOf (getRules ma)) (namesOf (getRules mc))).

  Variables (R: RegsT -> RegsT -> Prop) (rr: AnnotT -> AnnotT -> Prop).
  Hypothesis (HRregs: forall o s, R o s -> M.KeysSubset s (namesOf (getRegInits mb))).
  Hypothesis (Hsim: StepSim ma mb R rr).

  (** L'état de [mb ++ mc] relié à [o] : l'image par [R] de la partie [ma] de [o], et la partie [mc] de [o] inchangée. *)
  Definition Rmod (o t: RegsT) :=
    exists s, R (regsA ma o) s /\ t = M.union s (regsB mc o) /\
              reachable o (ma ++ mc)%kami /\ reachable t (mb ++ mc)%kami.

  (** Une règle de [ma] est reliée par [rr] ; une règle de [mc] (ou l'absence de règle) est inchangée. *)
  Definition rrMod (a a': AnnotT) :=
    match a with
    | Some (Some r) => if string_in r (namesOf (getRules ma)) then rr a a' else a' = a
    | _ => rr a a' \/ a' = a
    end.

  Lemma interacting_id: Interacting ma mc (@idElementwise _).
  Proof. repeat split; intros; reflexivity. Qed.

  Lemma validLabel_step: forall m (Hequiv: ModEquiv type typeUT m) o u l, Step m o u l -> ValidLabel m l.
  Proof.
    unfold ValidLabel; intros; split; [eapply step_defs_in|eapply step_calls_in]; eauto.
  Qed.

  Lemma modular_stepSim: StepSim (ma ++ mc)%kami (mb ++ mc)%kami Rmod rrMod.
  Proof.
    unfold StepSim, Rmod; intros o t u l [s [HR [? [Hro Hrt]]]] Hstep; subst.
    pose proof (step_split HmaEquiv HmcEquiv Hacdefs Haccalls1 Haccalls2 Hacval Hstep)
      as [ua [uc [la [lc [Hsa [Hsc [Hdu [? [Hcc [Hwh [Hwhc ?]]]]]]]]]]]; subst.
    assert (Hsim': StepSim ma mb R rr) by exact Hsim; unfold StepSim in Hsim'.
    destruct (Hsim' _ _ _ _ HR Hsa) as [ub [lb [Hsb [Heq [Hrr HR']]]]].
    assert (Hua: M.KeysSubset ua (namesOf (getRegInits ma)))
      by (eapply validRegsModules_step_newregs_subset; [apply (proj1 Hacval)|eauto]).
    assert (Huc: M.KeysSubset uc (namesOf (getRegInits mc)))
      by (eapply validRegsModules_step_newregs_subset; [apply (proj2 Hacval)|eauto]).
    assert (Hub: M.KeysSubset ub (namesOf (getRegInits mb)))
      by (eapply validRegsModules_step_newregs_subset; [apply (proj1 Hbcval)|eauto]).
    pose proof (HRregs (o:=regsA ma o) (s:=s) HR) as Hs.
    pose proof (@M.KeysSubset_restrict _ o (namesOf (getRegInits mc))) as HrB.
    assert (Hvla: ValidLabel ma la) by (eapply validLabel_step; eauto).
    assert (Hvlc: ValidLabel mc lc) by (eapply validLabel_step; eauto).
    assert (Heq': equivalentLabel (liftToMap1 (@idElementwise _)) la lb) by exact Heq.
    assert (Heqc: equivalentLabel (liftToMap1 (@idElementwise _)) lc lc) by apply eqvLabel_refl.
    assert (Hdsb: M.Disj s (regsB mc o))
      by (eapply M.DisjList_KeysSubset_Disj; [exact Hbcregs|exact Hs|exact HrB]).
    assert (Hcul: CanCombineUL ub uc lb lc).
    { split; [eapply M.DisjList_KeysSubset_Disj; [exact Hbcregs|exact Hub|exact Huc]|].
      eapply vp_equivalentLabel_CanCombineLabel_proper; [exact Heq'|exact Heqc|exact Hcc]. }
    assert (Hwhm: WellHiddenModular mb mc lb lc).
    { apply wellHidden_concat_modular.
      eapply interacting_implies_wellHiddenModular;
        [exact Hdisj1|exact Hdisj2|exact Hvla|exact Hvlc|exact Hcc|exact Hwhc|exact Heq'|exact Heqc]. }
    pose proof (step_modular HmbEquiv HmcEquiv Hbcdefs Hbccalls1 Hbccalls2 Hbcval Hsb Hdsb Hcul Hwhm Hsc) as Hstep'.
    exists (M.union ub uc), (hide (mergeLabel lb lc)).
    split; [exact Hstep'|].
    split.
    { unfold eqvLabel; eapply interacting_implies_id;
        [exact interacting_id|exact Hvla|exact Hvlc|exact Hcc|exact Heq'|exact Heqc|exact Hwhc]. }
    split.
    { assert (Hra: forall r, annot la = Some (Some r) -> In r (namesOf (getRules ma)))
        by (intros; eapply step_rule_in; eauto).
      assert (Hrc: forall r, annot lc = Some (Some r) -> In r (namesOf (getRules mc)))
        by (intros; eapply step_rule_in; eauto).
      unfold rrMod.
      destruct la as [aa da ca], lb as [ab db cb], lc as [ac dc cc'].
      unfold eqvLabel, equivalentLabel in Heq; unfold CanCombineLabel in Hcc; simpl in Heq, Hcc; simpl; dest.
      destruct aa as [[ra|]|], ab as [[rb|]|]; try contradiction;
        destruct ac as [[rc|]|]; try contradiction; simpl.
      - rewrite (@string_in_complete _ _ (Hra ra eq_refl)); exact Hrr.
      - rewrite (@string_in_complete _ _ (Hra ra eq_refl)); exact Hrr.
      - left; exact Hrr.
      - left; exact Hrr.
      - assert (Hn: ~ In rc (namesOf (getRules ma)))
          by (destruct (Hrules rc) as [Hn|Hn]; [exact Hn|elim Hn; apply Hrc; reflexivity]).
        rewrite (@string_in_nin _ _ Hn); reflexivity.
      - right; reflexivity.
      - right; reflexivity. }
    exists (M.union ub s).
    assert (HrA: regsA ma (M.union (M.union ua uc) o) = M.union ua (regsA ma o)).
    { unfold regsA; rewrite !M.restrict_union, (M.restrict_KeysSubset Hua).
      rewrite (M.restrict_DisjList Huc (DisjList_comm Hacregs)), M.union_empty_R; reflexivity. }
    assert (HrB': regsB mc (M.union (M.union ua uc) o) = M.union uc (regsB mc o)).
    { unfold regsB; rewrite !M.restrict_union, (M.restrict_KeysSubset Huc).
      rewrite (M.restrict_DisjList Hua Hacregs), M.union_empty_L; reflexivity. }
    rewrite HrA, HrB'.
    split; [exact HR'|].
    split.
    { assert (M.Disj uc s) by (eapply M.DisjList_KeysSubset_Disj; [exact (DisjList_comm Hbcregs)|exact Huc|exact Hs]).
      rewrite <-M.union_assoc, (M.union_assoc uc s), (M.union_comm H), <-(M.union_assoc s), M.union_assoc.
      reflexivity. }
    split; eapply reachable_step; eauto.
  Qed.

  Lemma modular_init:
    R (initRegs (getRegInits ma)) (initRegs (getRegInits mb)) ->
    Rmod (initRegs (getRegInits (ma ++ mc)%kami)) (initRegs (getRegInits (mb ++ mc)%kami)).
  Proof.
    unfold Rmod; intros.
    rewrite (initRegs_concat ma mc Hacregs), (initRegs_concat mb mc Hbcregs).
    exists (initRegs (getRegInits mb)).
    assert (HA: regsA ma (M.union (initRegs (getRegInits ma)) (initRegs (getRegInits mc))) = initRegs (getRegInits ma)).
    { unfold regsA; rewrite M.restrict_union, (M.restrict_KeysSubset (initRegs_KeysSubset ma)).
      rewrite (M.restrict_DisjList (initRegs_KeysSubset mc) (DisjList_comm Hacregs)), M.union_empty_R; reflexivity. }
    assert (HB: regsB mc (M.union (initRegs (getRegInits ma)) (initRegs (getRegInits mc))) = initRegs (getRegInits mc)).
    { unfold regsB; rewrite M.restrict_union, (M.restrict_KeysSubset (initRegs_KeysSubset mc)).
      rewrite (M.restrict_DisjList (initRegs_KeysSubset ma) Hacregs), M.union_empty_L; reflexivity. }
    rewrite HA, HB.
    split; [exact H|].
    split; [reflexivity|].
    split.
    - rewrite <-(initRegs_concat ma mc Hacregs); apply reachable_init.
    - rewrite <-(initRegs_concat mb mc Hbcregs); apply reachable_init.
  Qed.
End LevelModular.

(** Relations dont le côté droit est atteignable : ses registres sont ceux du module (pour [modular_stepSim]). *)
Lemma Rlev_regs:
  forall imp spec theta, ValidRegsModules type spec ->
    forall o s, Rlev imp spec theta o s -> M.KeysSubset s (namesOf (getRegInits spec)).
Proof. intros imp spec theta Hvr o s [_ [Hr _]]; eapply reachable_KeysSubset; eauto. Qed.

Lemma Rrel_regs:
  forall imp spec thetaR, ValidRegsModules type spec ->
    forall o s, Rrel imp spec thetaR o s -> M.KeysSubset s (namesOf (getRegInits spec)).
Proof. intros imp spec thetaR Hvr o s [_ [Hr _]]; eapply reachable_KeysSubset; eauto. Qed.

Lemma Rinl_regs:
  forall m mInl, ValidRegsModules type mInl ->
    forall o s, Rinl m mInl o s -> M.KeysSubset s (namesOf (getRegInits mInl)).
Proof. intros m mInl Hvr o s [_ [_ Hr]]; eapply reachable_KeysSubset; eauto. Qed.

Lemma Rmod_regs:
  forall ma mb mc R, ValidRegsModules type (mb ++ mc)%kami ->
    forall o t, Rmod ma mb mc R o t -> M.KeysSubset t (namesOf (getRegInits (mb ++ mc)%kami)).
Proof. intros ma mb mc R Hvr o t [s [_ [_ [_ Hr]]]]; eapply reachable_KeysSubset; eauto. Qed.

Lemma Rcomp_regs:
  forall R1 R2 (d: list string),
    (forall s t, R2 s t -> M.KeysSubset t d) ->
    forall o t, Rcomp R1 R2 o t -> M.KeysSubset t d.
Proof. intros R1 R2 d H o t [s [_ Hr]]; eauto. Qed.

(** ** 5. Correspondance des règles sous forme calculable : [RRSound rr RS] — la relation [rr] envoie une règle [r] de
    l'implémentation sur une annotation [Some sr] avec [sr] dans la liste [RS r], et conserve « règle vide » et
    « pas de règle ».  Chaque combinateur a son ensemble de règles. *)

Definition RuleSet := string -> list (option string).

Definition RRSound (rr: AnnotT -> AnnotT -> Prop) (RS: RuleSet) :=
  (forall r a', rr (Some (Some r)) a' -> exists sr, a' = Some sr /\ In sr (RS r)) /\
  (forall a', rr (Some None) a' -> a' = Some None) /\
  (forall a', rr None a' -> a' = None).

Lemma rrFunc_sound: forall rm, RRSound (rrFunc rm) (fun r => rm r :: nil).
Proof.
  unfold RRSound, rrFunc; intros rm; repeat split; intros; subst; auto.
  eexists; split; [reflexivity|left; reflexivity].
Qed.

Lemma rrEq_sound: RRSound rrEq (fun r => Some r :: nil).
Proof.
  unfold RRSound, rrEq; repeat split; intros; subst; auto.
  eexists; split; [reflexivity|left; reflexivity].
Qed.

Definition optstr_eqb (a b: option string): bool :=
  match a, b with
  | Some x, Some y => String.eqb x y
  | None, None => true
  | _, _ => false
  end.

Lemma optstr_eqb_eq: forall a b, optstr_eqb a b = true -> a = b.
Proof.
  intros [x|] [y|]; simpl; intros; try discriminate; auto.
  apply String.eqb_eq in H; subst; reflexivity.
Qed.

Lemma optstr_eqb_refl: forall a, optstr_eqb a a = true.
Proof. intros [x|]; simpl; auto; apply String.eqb_refl. Qed.

(** Le test booléen associé à un ensemble de règles. *)
Definition inRS (RS: RuleSet) (r: string) (sr: option string): bool := existsb (optstr_eqb sr) (RS r).

Lemma rrRel_sound: forall RS, RRSound (rrRel (inRS RS)) RS.
Proof.
  unfold RRSound, rrRel, inRS; intros RS; repeat split; intros.
  - destruct a' as [sr|]; [|contradiction].
    exists sr; split; [reflexivity|].
    apply existsb_exists in H; destruct H as [x [Hin Heq]].
    apply optstr_eqb_eq in Heq; subst; auto.
  - destruct a' as [[?|]|]; try contradiction; reflexivity.
  - destruct a' as [[?|]|]; try contradiction; reflexivity.
Qed.

Definition RScomp (RS1 RS2: RuleSet): RuleSet :=
  fun r => flat_map (fun sr1 => match sr1 with Some r1 => RS2 r1 | None => None :: nil end) (RS1 r).

Lemma rrcomp_sound:
  forall rr1 rr2 RS1 RS2, RRSound rr1 RS1 -> RRSound rr2 RS2 -> RRSound (rrcomp rr1 rr2) (RScomp RS1 RS2).
Proof.
  unfold RRSound, rrcomp, RScomp; intros rr1 rr2 RS1 RS2 [H1 [H1n H1z]] [H2 [H2n H2z]]; repeat split; intros.
  - destruct H as [b [Hb Hc]].
    destruct (H1 _ _ Hb) as [sr1 [? Hin1]]; subst b.
    destruct sr1 as [r1|].
    + destruct (H2 _ _ Hc) as [sr [? Hin2]]; subst.
      exists sr; split; [reflexivity|].
      apply in_flat_map; exists (Some r1); split; auto.
    + specialize (H2n _ Hc); subst.
      exists None; split; [reflexivity|].
      apply in_flat_map; exists None; split; [auto|left; reflexivity].
  - destruct H as [b [Hb Hc]]; specialize (H1n _ Hb); subst; auto.
  - destruct H as [b [Hb Hc]]; specialize (H1z _ Hb); subst; auto.
Qed.

Definition RSmod (ma: Modules) (RS: RuleSet): RuleSet :=
  fun r => if string_in r (namesOf (getRules ma)) then RS r else Some r :: nil.

Lemma rrMod_sound:
  forall ma rr RS, RRSound rr RS -> RRSound (rrMod ma rr) (RSmod ma RS).
Proof.
  unfold RRSound, rrMod, RSmod; intros ma rr RS [H1 [H1n H1z]]; repeat split; intros.
  - destruct (string_in r (namesOf (getRules ma))).
    + apply H1; auto.
    + subst; exists (Some r); split; [reflexivity|left; reflexivity].
  - destruct H as [H|H]; [apply H1n; auto|auto].
  - destruct H as [H|H]; [apply H1z; auto|auto].
Qed.

(** Une simulation par pas dont la correspondance des règles est [RRSound] : forme directement utilisable. *)
Lemma stepSim_rules:
  forall ma mb R rr RS, StepSim ma mb R rr -> RRSound rr RS ->
    forall o s u l, R o s -> Step ma o u l ->
      exists u' l', Step mb s u' l' /\ eqvLabel l l' /\ R (M.union u o) (M.union u' s) /\
                    match annot l with
                    | Some (Some r) => exists sr, annot l' = Some sr /\ In sr (RS r)
                    | Some None => annot l' = Some None
                    | None => annot l' = None
                    end.
Proof.
  intros ma mb R rr RS Hsim [HS1 [HS2 HS3]] o s u l HR Hstep.
  destruct (Hsim _ _ _ _ HR Hstep) as [u' [l' [Hs [He [Hrr HR']]]]].
  exists u', l'.
  split; [exact Hs|]; split; [exact He|]; split; [exact HR'|].
  destruct (annot l) as [[r|]|]; auto.
Qed.
