(** T3, étape 3 : sens réciproque de [ar_exists] (tout [SemAction] d'une action reliée par [AR] donne les effets
    activés), pour les actions sans lecture non déterministe. *)

From Coq Require Import String List ZArith Arith.
Require Import Kami.Lib.Word Kami.Lib.FMap Kami.Syntax Kami.Semantics Kami.Lib.Struct Kami.Lib.ilist Kami.Lib.VectorFacts.
Require Import fid.FidSym fid.FidSound.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Fixpoint NoND {l} (a: ActionT SE l) : Prop :=
  match a with
  | @MCall _ _ _ _ _ c => forall v, NoND (c v)
  | @Let_ _ _ _ _ c => forall v, NoND (c v)
  | @ReadNondet _ _ _ _ => False
  | @ReadReg _ _ _ _ c => forall v, NoND (c v)
  | @WriteReg _ _ _ _ _ c => NoND c
  | @IfElse _ _ _ _ ta fa c => NoND ta /\ NoND fa /\ forall v, NoND (c v)
  | @Assert_ _ _ _ c => NoND c
  | @Displ _ _ _ c => NoND c
  | Return _ => True
  end.

Section Conv.
  Variable rho : forall k, string -> type k.
  Variable oldRegs : RegsT.
  Variable decl : list (string * Kind).
  Hypothesis Hold : forall r k, In (r, k) decl ->
    M.find r oldRegs = Some (existT _ (SyntaxKind k) (rho k ("r_" ++ r))).

  (** [rho] s'accorde avec les valeurs de retour des appels de la trace. *)
  Definition Hc (calls: MethsT) : Prop :=
    forall cnt meth s a v, M.find meth calls = Some (existT _ s (a, v)) ->
      rho (ret s) ("c" ++ nstr cnt ++ "_" ++ meth) = v.

  Definition ConclC {l} (a1: ActionT SE l) (a2: ActionT type l) (pc: BExp) (cnt: nat) : Prop :=
    NoND a1 -> forall upd calls rv, SemAction oldRegs a2 upd calls rv -> Hc calls -> den rho pc = true ->
      den rho (e_guard (runE a1 pc cnt)) = true /\
      NoDup (map fst (enW rho (e_writes (runE a1 pc cnt)))) /\
      NoDup (map fst (enC rho (e_calls (runE a1 pc cnt)))) /\
      rv = den rho (runV a1 pc cnt) /\
      (forall r, M.find r upd = lkW r (enW rho (e_writes (runE a1 pc cnt)))) /\
      (forall m, M.find m calls = None <-> ~ In m (map fst (enC rho (e_calls (runE a1 pc cnt))))).

  Lemma lkW_some r (l: list (string * { k : FullKind & fullType type k })) : In r (map fst l) -> lkW r l <> None.
  Proof.
    induction l as [|[r' v'] t IH]; cbn.
    - intro H. destruct H.
    - destruct (String.eqb r r') eqn:E.
      + intros _. discriminate.
      + intros [H|H]; [subst; rewrite String.eqb_refl in E; discriminate|exact (IH H)].
  Qed.

  Lemma Hc_union c1 c2 : M.Disj c1 c2 -> Hc (M.union c1 c2) -> Hc c1 /\ Hc c2.
  Proof.
    intros HD H. split.
    - intros cnt meth s a v Hf. apply (H cnt meth s a v). rewrite M.find_union, Hf. reflexivity.
    - intros cnt meth s a v Hf. apply (H cnt meth s a v). rewrite M.find_union.
      destruct (M.find meth c1) eqn:E1.
      + exfalso. destruct (HD meth) as [Hn|Hn]; apply Hn; apply M.F.P.F.in_find_iff; [rewrite E1|rewrite Hf]; discriminate.
      + exact Hf.
  Qed.

  Lemma nodup_app_intro {A} (l1 l2: list A) : NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> NoDup (l1 ++ l2).
  Proof.
    induction l1 as [|a l1 IH]; cbn; intros N1 N2 D; [exact N2|].
    inversion N1 as [|? ? Hn N1']; subst. constructor.
    - intro Hi. apply in_app_or in Hi as [Hi|Hi]; [exact (Hn Hi)|exact (D a (or_introl eq_refl) Hi)].
    - apply IH; [exact N1'|exact N2|intros x Hx; apply D; right; exact Hx].
  Qed.

  Lemma combine_conv lw1 lw2 (lc1 lc2: list (string * nat)) (upd1 upd2: UpdatesT) (calls1 calls2: MethsT) :
    (forall r, M.find r upd1 = lkW r lw1) -> (forall r, M.find r upd2 = lkW r lw2) ->
    (forall m, M.find m calls1 = None <-> ~ In m (map fst lc1)) ->
    (forall m, M.find m calls2 = None <-> ~ In m (map fst lc2)) ->
    NoDup (map fst lw1) -> NoDup (map fst lw2) -> NoDup (map fst lc1) -> NoDup (map fst lc2) ->
    M.Disj upd1 upd2 -> M.Disj calls1 calls2 ->
    NoDup (map fst (lw1 ++ lw2)) /\ NoDup (map fst (lc1 ++ lc2)).
  Proof.
    intros W1 W2 C1 C2 N1 N2 N3 N4 D1 D2. rewrite !map_app. split.
    - apply nodup_app_intro; [exact N1|exact N2|]. intros x Hx Hy. destruct (D1 x) as [Hn|Hn]; apply Hn; apply M.F.P.F.in_find_iff.
      + rewrite W1. exact (lkW_some _ _ Hx).
      + rewrite W2. exact (lkW_some _ _ Hy).
    - apply nodup_app_intro; [exact N3|exact N4|]. intros x Hx Hy. destruct (D2 x) as [Hn|Hn]; apply Hn; apply M.F.P.F.in_find_iff.
      + destruct (M.find x calls1) eqn:E; [discriminate|]. exfalso. exact (proj1 (C1 x) E Hx).
      + destruct (M.find x calls2) eqn:E; [discriminate|]. exfalso. exact (proj1 (C2 x) E Hy).
  Qed.

  Theorem ar_conv lret a1 a2 (H: AR rho decl lret a1 a2) : forall pc cnt, ConclC a1 a2 pc cnt.
  Proof.
    induction H as [lret meth s m1 m2 c1 c2 E A IH | lret k e1 e2 c1 c2 E A IH | lret k c1 c2 A IH | lret r k c1 c2 Hin A IH
                   | lret r k e1 e2 a1 a2 E A IH | lret p1 p2 k ta1 ta2 fa1 fa2 c1 c2 E Ata IHta Afa IHfa Ac IHc
                   | lret p1 p2 a1 a2 E A IH | lret l1 l2 a1 a2 A IH | lret e1 e2 E];
      intros pc cnt; unfold ConclC, runE, runV; intros Hnd0 upd calls rv Sm Hcc Hpc.
    - (* MCall *)
      cbn [symA].
      destruct (symA_shift _ (c1 (SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string)) pc (S cnt)
                  (mkEff (e_guard eff0) (e_writes eff0) (e_calls eff0 ++ [(pc, meth, s, cnt, existT _ (Syntax.arg s) (joinE m1))]) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      apply (Shift_en rho) in Sh. destruct Sh as (Wsh & Csh & Gsh).
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (mret & pcalls & Hnone & S0 & Hcl).
      assert (Hrho: rho (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string = mret).
      { apply (Hcc cnt meth s (evalExpr m2) mret). rewrite Hcl. apply M.find_add_1. }
      assert (Hcc': Hc pcalls).
      { intros cnt' meth' s' a' v' Hf. apply (Hcc cnt' meth' s' a' v'). rewrite Hcl.
        destruct (String.eqb meth' meth) eqn:Em.
        - apply String.eqb_eq in Em. subst. rewrite Hf in Hnone. discriminate.
        - assert (Hn: meth' <> meth) by (intro; subst; rewrite String.eqb_refl in Em; discriminate).
          rewrite M.find_add_2 by exact Hn. exact Hf. }
      destruct (IH (SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string) mret Hrho pc (S cnt) (Hnd0 _) upd pcalls rv S0 Hcc' Hpc)
        as (G & N1 & N2 & Hrv & W & C).
      rewrite Rv, Gsh, Wsh, Csh. cbn [e_writes e_calls e_guard eff0 enW enC app]. rewrite Hpc.
      cbn [den eTrue evalConstT]. cbn [andb].
      refine (conj G (conj _ (conj _ (conj Hrv (conj _ _))))).
      + exact N1.
      + cbn [map fst]. constructor; [exact ((proj1 (C meth)) Hnone)|exact N2].
      + intro r'. rewrite W. reflexivity.
      + intro m. rewrite Hcl. cbn [map fst In].
        destruct (String.eqb m meth) eqn:Em.
        * apply String.eqb_eq in Em. subst. rewrite M.find_add_1. split; [discriminate|]. intro H0. exfalso. apply H0. left. reflexivity.
        * assert (Hn: m <> meth) by (intro; subst; rewrite String.eqb_refl in Em; discriminate).
          rewrite M.find_add_2 by exact Hn. rewrite C. split; intros H0 H1; apply H0; [destruct H1 as [H1|H1]; [exfalso; apply Hn; symmetry; exact H1|exact H1]|right; exact H1].
    - (* Let *)
      cbn [symA].
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      exact (IH (joinE e1) (evalExpr e2) Hj pc cnt (Hnd0 _) upd calls rv Inv Hcc Hpc).
    - exfalso. exact Hnd0.
    - (* ReadReg *)
      cbn [symA].
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (v & Hf & S0).
      pose proof (Hold r k Hin) as Hf0. rewrite Hf in Hf0. pose proof (f_equal (fun o : option { fk : FullKind & fullType type fk } => match o with Some x => x | None => existT _ (SyntaxKind k) v end) Hf0) as Hv.
      cbn in Hv. apply Eqdep.EqdepTheory.inj_pair2 in Hv. subst v.
      exact (IH (SVar k ("r_" ++ r)) (rho k ("r_" ++ r)) eq_refl pc cnt (Hnd0 _) upd calls rv S0 Hcc Hpc).
    - (* WriteReg *)
      cbn [symA].
      destruct (symA_shift _ a1 pc cnt (mkEff (e_guard eff0) (e_writes eff0 ++ [(pc, r, existT _ k (joinE e1))]) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      apply (Shift_en rho) in Sh. destruct Sh as (Wsh & Csh & Gsh).
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (pnews & Hnone & S0 & Hnews).
      destruct (IH pc cnt Hnd0 pnews calls rv S0 Hcc Hpc) as (G & N1 & N2 & Hrv & W & C).
      rewrite Rv, Gsh, Wsh, Csh. cbn [e_writes e_calls e_guard eff0 enW enC app]. rewrite Hpc.
      cbn [den eTrue evalConstT]. cbn [andb]. cbn [app].
      refine (conj G (conj _ (conj N2 (conj Hrv (conj _ C))))).
      + cbn [map fst]. constructor; [|exact N1]. intro Hi.
        apply (lkW_some _ _ Hi). rewrite <- W. exact Hnone.
      + intro r'. rewrite Hnews. cbn [lkW].
        destruct (String.eqb r' r) eqn:Er.
        * apply String.eqb_eq in Er. subst. rewrite M.find_add_1. rewrite Hj. reflexivity.
        * assert (Hn: r' <> r) by (intro; subst; rewrite String.eqb_refl in Er; discriminate).
          rewrite M.find_add_2 by exact Hn. rewrite W. reflexivity.
    - (* IfElse *)
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      cbn in Hnd0. destruct Hnd0 as (Nta & Nfa & Nc).
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (news1 & calls1 & news2 & calls2 & r1 & HDu & HDc & Hrest).
      cbn [symA].
      destruct (symA ta1 (eAnd pc (joinE p1)) cnt eff0) as [[rt cnt1] d1] eqn:Eta.
      destruct (symA fa1 (eAnd pc (eNot (joinE p1))) cnt1 d1) as [[rf cnt2] e2] eqn:Efa.
      cbn [fst snd].
      destruct (symA_shift _ (c1 (SITE (joinE p1) rt rf)) pc cnt2 e2) as (Rv & Rc & Sh).
      apply (Shift_en rho) in Sh. destruct Sh as (Wsh & Csh & Gsh).
      rewrite Rv, Gsh, Wsh, Csh.
      destruct (den rho (joinE p1)) eqn:Hc.
      + (* branche then *)
        assert (Ep: evalExpr p2 = true) by (symmetry; exact Hj). rewrite Ep in Hrest.
        destruct Hrest as (S1 & S2 & Hu & Hcl). subst upd calls.
        destruct (Hc_union _ _ HDc Hcc) as (Hcc1 & Hcc2).
        assert (Hpc1: den rho (eAnd pc (joinE p1)) = true) by (cbn [den eAnd evalBinBool]; rewrite Hpc, Hc; reflexivity).
        assert (Hoff: den rho (eAnd pc (eNot (joinE p1))) = false) by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hc; reflexivity).
        pose proof (symA_off rho _ fa1 _ cnt1 Hoff d1) as Hse. rewrite Efa in Hse. cbn [snd] in Hse.
        destruct Hse as (SE1 & SE2 & SE3 & SE4).
        pose proof (IHta (eAnd pc (joinE p1)) cnt) as IT. unfold ConclC, runE, runV in IT. rewrite Eta in IT. cbn [fst snd] in IT.
        destruct (IT Nta _ _ _ S1 Hcc1 Hpc1) as (G1 & Nw1 & Nc1 & Hrv1 & W1 & C1).
        assert (Hsite: den rho (SITE (joinE p1) rt rf) = r1) by (cbn [den]; rewrite Hc; symmetry; exact Hrv1).
        pose proof (IHc (SITE (joinE p1) rt rf) r1 Hsite pc cnt2) as IC. unfold ConclC, runE, runV in IC.
        destruct (IC (Nc _) _ _ _ S2 Hcc2 Hpc) as (G2 & Nw2 & Nc2 & Hrv2 & W2 & C2).
        destruct (combine_conv _ _ _ _ _ _ _ _ W1 W2 C1 C2 Nw1 Nw2 Nc1 Nc2 HDu HDc) as (NW & NC).
        destruct (combine _ _ _ _ _ _ _ _ W1 W2 C1 C2 NW NC) as (_ & _ & W3 & C3).
        rewrite SE1, SE2, SE4.
        refine (conj _ (conj _ (conj _ (conj Hrv2 (conj _ _))))).
        * rewrite G1, G2. reflexivity.
        * exact NW.
        * exact NC.
        * exact W3.
        * exact C3.
      + (* branche else *)
        assert (Ep: evalExpr p2 = false) by (symmetry; exact Hj). rewrite Ep in Hrest.
        destruct Hrest as (S1 & S2 & Hu & Hcl). subst upd calls.
        destruct (Hc_union _ _ HDc Hcc) as (Hcc1 & Hcc2).
        assert (Hoff: den rho (eAnd pc (joinE p1)) = false) by (cbn [den eAnd evalBinBool]; rewrite Hc; apply Bool.andb_false_r).
        assert (Hpc2: den rho (eAnd pc (eNot (joinE p1))) = true) by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hc; reflexivity).
        pose proof (symA_off rho _ ta1 _ cnt Hoff eff0) as Hse. rewrite Eta in Hse. cbn [snd] in Hse.
        destruct Hse as (O1 & O2 & O3 & O4).
        cbn [e_writes e_calls e_guard eff0 enW enC] in O1, O2, O4.
        destruct (symA_shift _ fa1 (eAnd pc (eNot (joinE p1))) cnt1 d1) as (Rv2 & Rc2 & Sh2).
        rewrite Efa in Rv2, Sh2. cbn [snd fst] in Rv2, Sh2.
        apply (Shift_en rho) in Sh2. destruct Sh2 as (Wsh2 & Csh2 & Gsh2).
        pose proof (IHfa (eAnd pc (eNot (joinE p1))) cnt1) as IF. unfold ConclC, runE, runV in IF.
        destruct (IF Nfa _ _ _ S1 Hcc1 Hpc2) as (G1 & Nw1 & Nc1 & Hrv1 & W1 & C1).
        assert (Hsite: den rho (SITE (joinE p1) rt rf) = r1) by (cbn [den]; rewrite Hc; rewrite Rv2; symmetry; exact Hrv1).
        pose proof (IHc (SITE (joinE p1) rt rf) r1 Hsite pc cnt2) as IC. unfold ConclC, runE, runV in IC.
        destruct (IC (Nc _) _ _ _ S2 Hcc2 Hpc) as (G2 & Nw2 & Nc2 & Hrv2 & W2 & C2).
        destruct (combine_conv _ _ _ _ _ _ _ _ W1 W2 C1 C2 Nw1 Nw2 Nc1 Nc2 HDu HDc) as (NW & NC).
        destruct (combine _ _ _ _ _ _ _ _ W1 W2 C1 C2 NW NC) as (_ & _ & W3 & C3).
        rewrite Wsh2, O1, Csh2, O2, Gsh2, O4. cbn [app e_guard eff0 den eTrue evalConstT]. 
        refine (conj _ (conj NW (conj NC (conj Hrv2 (conj W3 C3))))).
        rewrite G1, G2. reflexivity.
    - (* Assert *)
      cbn [symA].
      destruct (symA_shift _ a1 pc cnt (mkEff (eAnd (e_guard eff0) (eOr (eNot pc) (joinE p1))) (e_writes eff0) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      apply (Shift_en rho) in Sh. destruct Sh as (Wsh & Csh & Gsh).
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (S0 & Hp).
      destruct (IH pc cnt Hnd0 upd calls rv S0 Hcc Hpc) as (G & N1 & N2 & Hrv & W & C).
      rewrite Rv, Gsh, Wsh, Csh. cbn [e_writes e_calls e_guard eff0 enW enC app].
      cbn [den eAnd eOr eNot eTrue evalBinBool evalUniBool evalConstT]. rewrite Hpc, Hj, Hp. cbn [andb orb negb].
      exact (conj G (conj N1 (conj N2 (conj Hrv (conj W C))))).
    - (* Displ *)
      cbn [symA].
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      exact (IH pc cnt Hnd0 upd calls rv Inv Hcc Hpc).
    - (* Return *)
      cbn [symA].
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (Hr & Hu & Hcl). subst upd calls.
      cbn [e_guard e_writes e_calls eff0 enW enC map snd fst]. cbn [den eTrue evalConstT].
      refine (conj eq_refl (conj (NoDup_nil _) (conj (NoDup_nil _) (conj _ (conj _ _))))).
      + rewrite Hr. symmetry. exact Hj.
      + intro r. rewrite M.find_empty. reflexivity.
      + intro m. rewrite M.find_empty. cbn. split; [intros _ HI; exact HI|intros _; reflexivity].
  Qed.
End Conv.
