(** T3, étape 3 (§5.9, étape 2) : théorème d'existence pour [ARN] (registres natifs compris), copie d'[ar_exists]
    (FidSound.v) avec les écritures décrites par appartenance ([InAll], FidConvN.v) et l'unicité des clés
    d'écriture sur les deux listes, syntaxique et native. *)

From Coq Require Import String List ZArith Arith Sorting.Permutation.
Require Import Kami.Lib.Word Kami.Lib.FMap Kami.Syntax Kami.Semantics Kami.Lib.Struct Kami.Lib.ilist Kami.Lib.VectorFacts.
Require Import fid.FidSym fid.FidSound fid.FidConv fid.FidARN fid.FidConvN.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition keysAll rho (E: Eff) : list string :=
  map fst (enW rho (e_writes E)) ++ map fst (enNv rho (e_nwrites E)).

Lemma keysAll_shift rho X D e : Shift X D e -> Permutation (keysAll rho e) (keysAll rho X ++ keysAll rho D).
Proof.
  intro Sh. destruct Sh as (W & C & F & N & G). unfold keysAll. rewrite W, N, enW_app, enNv_app, !map_app.
  rewrite <- !app_assoc. apply Permutation_app_head. rewrite !app_assoc.
  rewrite <- (app_assoc (map fst (enW rho (e_writes D))) (map fst (enNv rho (e_nwrites X))) _).
  rewrite <- !app_assoc. apply Permutation_app_swap_app.
Qed.

Lemma InAll_key rho E r e : InAll rho E r e -> In r (keysAll rho E).
Proof.
  intros [H|H]; unfold keysAll; apply in_or_app; [left|right]; apply (in_map fst) in H; exact H.
Qed.

Lemma keysAll_sameEn rho e e' : SameEn rho e e' -> keysAll rho e' = keysAll rho e.
Proof. intros (HW & HC & HN & HG). unfold keysAll, enNv. rewrite HW, HN. reflexivity. Qed.

Lemma keysAll_empty rho E : e_writes E = nil -> e_nwrites E = nil -> keysAll rho E = nil.
Proof. intros H1 H2. unfold keysAll, enNv. rewrite H1, H2. reflexivity. Qed.

Lemma disj_upd rho (u1 u2: UpdatesT) (E1 E2: Eff) :
  (forall r e, M.find r u1 = Some e <-> InAll rho E1 r e) ->
  (forall r e, M.find r u2 = Some e <-> InAll rho E2 r e) ->
  NoDup (keysAll rho E1 ++ keysAll rho E2) -> M.Disj u1 u2.
Proof.
  intros U1 U2 Nd k. destruct (M.find k u1) as [e1|] eqn:E1'.
  - right. intro HI. apply M.F.P.F.in_find_iff in HI. apply HI.
    destruct (M.find k u2) as [e2|] eqn:E2'; [|reflexivity]. exfalso.
    pose proof (InAll_key rho _ k e1 (proj1 (U1 k e1) E1')) as K1.
    pose proof (InAll_key rho _ k e2 (proj1 (U2 k e2) E2')) as K2.
    exact (nodup_app_disj _ _ Nd k K1 K2).
  - left. intro HI. apply M.F.P.F.in_find_iff in HI. apply HI. exact E1'.
Qed.

Lemma disj_calls (l1 l2: list string) (c1 c2: MethsT) :
  (forall m, M.find m c1 = None <-> ~ In m l1) -> (forall m, M.find m c2 = None <-> ~ In m l2) ->
  NoDup (l1 ++ l2) -> M.Disj c1 c2.
Proof.
  intros C1 C2 Nd k. destruct (in_dec String.string_dec k l1) as [Hi|Hn].
  - right. intro HI. apply M.F.P.F.in_find_iff in HI. apply HI. apply C2. exact (nodup_app_disj _ _ Nd k Hi).
  - left. intro HI. apply M.F.P.F.in_find_iff in HI. apply HI. apply C1. exact Hn.
Qed.

Lemma keysAll_nw1 rho (E: Eff) pc r b v : e_writes E = nil -> e_nwrites E = (pc, r, b, v) :: nil -> den rho pc = true ->
  keysAll rho E = r :: nil.
Proof. intros H1 H2 Hp. unfold keysAll, enNv. rewrite H1, H2. cbn [enW enN map app]. rewrite Hp. reflexivity. Qed.

Section ExN.
  Variable rho : forall k, string -> type k.
  Variable oldRegs : RegsT.
  Variable decl : list (string * Kind).
  Variable ndecl : list string.
  Hypothesis Hold : forall r k, In (r, k) decl ->
    M.find r oldRegs = Some (existT _ (SyntaxKind k) (rho k ("r_" ++ r))).
  Hypothesis HoldN : forall r, In r ndecl -> exists x,
    M.find r oldRegs = Some (existT _ (@NativeKind (option (type (Bit 32))) None) x) /\
    den rho (SVar Bool ("rvv_" ++ r)) = (match x with Some _ => true | None => false end) /\
    (forall w, x = Some w -> rho (Bit 32) ("rvd_" ++ r) = w).
  Hypothesis Hn_some : forall e, natSome (option (SExp (Bit 32))) None e = Some e.
  Hypothesis Hn_isT : forall e, natIsSome (option (SExp (Bit 32))) (Some e) = true.
  Hypothesis Hn_isF : natIsSome (option (SExp (Bit 32))) None = false.
  Hypothesis Hn_payS : forall e d, natPayload (option (SExp (Bit 32))) (Some e) d = e.

  Definition ConclEN {l} (a1: ActionT SE l) (a2: ActionT type l) (pc: BExp) (cnt: nat) : Prop :=
    den rho pc = true -> den rho (e_guard (runE a1 pc cnt)) = true ->
    NoDup (keysAll rho (runE a1 pc cnt)) -> NoDup (map fst (enC rho (e_calls (runE a1 pc cnt)))) ->
    exists upd calls, SemAction oldRegs a2 upd calls (den rho (runV a1 pc cnt)) /\
      (forall r e, M.find r upd = Some e <-> InAll rho (runE a1 pc cnt) r e) /\
      (forall m, M.find m calls = None <-> ~ In m (map fst (enC rho (e_calls (runE a1 pc cnt))))).

  Theorem ar_existsN lret a1 a2 (H: ARN rho decl ndecl lret a1 a2) : forall pc cnt, ConclEN a1 a2 pc cnt.
  Proof.
    induction H as [lret meth s m1 m2 c1 c2 E A IH | lret k e1 e2 c1 c2 E A IH | lret k c1 c2 A IH | lret r k c1 c2 Hin A IH
                   | lret r c1 c2 Hnin A IH | lret r k e1 e2 a1 a2 E A IH | lret r a1 a2 A IH | lret r x1 x2 a1 a2 Hx A IH
                   | lret p1 p2 k ta1 ta2 fa1 fa2 c1 c2 E Ata IHta Afa IHfa Ac IHc
                   | lret p1 p2 a1 a2 E A IH | lret l1 l2 a1 a2 A IH | lret e1 e2 E];
      intros pc cnt; unfold ConclEN, runE, runV; intros Hpc Hg Hk Hnc.
    - (* MCall *)
      cbn [symA] in Hg, Hk, Hnc |- *.
      destruct (symA_shift _ (c1 (SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string)) pc (S cnt)
                  (mkEff (e_guard eff0) (e_writes eff0) (e_calls eff0 ++ [(pc, meth, s, cnt, existT _ (Syntax.arg s) (joinE m1))]) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (keysAll_shift rho _ _ _ Sh) as Pk.
      pose proof (Permutation_NoDup Pk Hk) as Hk'.
      match type of Hk' with NoDup (keysAll _ ?X ++ _) => rewrite (keysAll_empty rho X eq_refl eq_refl) in Hk' end. cbn [app] in Hk'.
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      rewrite Gsh in Hg. rewrite Csh in Hnc.
      cbn [e_calls e_guard eff0 enC app] in Hg, Hnc. rewrite Hpc in Hnc.
      cbn [den eTrue evalConstT] in Hg. cbn [andb] in Hg.
      cbn [map fst] in Hnc. inversion Hnc as [|? ? Hni Hnc']; subst.
      destruct (IH (SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string) (rho (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string) eq_refl pc (S cnt) Hpc Hg Hk' Hnc') as (upd & calls & S0 & U & C).
      assert (Hnone: M.find meth calls = None) by (apply C; exact Hni).
      exists upd, (M.add meth (existT _ s (evalExpr m2, rho (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string)) calls). rewrite Rv.
      refine (conj _ (conj _ _)).
      + eapply SemMCall; [exact Hnone|reflexivity|exact S0].
      + intros r e. rewrite Uall. rewrite (U r e). split; [intro H0; right; exact H0|].
        intros [H0|H0]; [exfalso; exact (InAll_empty rho _ r e H0 eq_refl eq_refl)|exact H0].
      + intro m. rewrite Csh. cbn [e_calls eff0 app enC]. rewrite Hpc. cbn [map fst In].
        destruct (String.eqb m meth) eqn:Em.
        * apply String.eqb_eq in Em. subst. rewrite M.find_add_1. split; [discriminate|]. intro H0. exfalso. apply H0. left. reflexivity.
        * assert (Hn: m <> meth) by (intro; subst; rewrite String.eqb_refl in Em; discriminate).
          rewrite M.find_add_2 by exact Hn. rewrite C. split; intros H0 H1; apply H0; [destruct H1 as [H1|H1]; [exfalso; apply Hn; symmetry; exact H1|exact H1]|right; exact H1].
    - (* Let *)
      cbn [symA] in Hg, Hk, Hnc |- *.
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      destruct (IH (joinE e1) (evalExpr e2) Hj pc cnt Hpc Hg Hk Hnc) as (upd & calls & S0 & U & C).
      exists upd, calls. refine (conj _ (conj U C)). apply SemLet. exact S0.
    - (* Nondet *)
      cbn [symA] in Hg, Hk, Hnc |- *.
      destruct (IH (SVar k ("nd" ++ nstr cnt)) (rho k ("nd" ++ nstr cnt)) eq_refl pc (S cnt) Hpc Hg Hk Hnc) as (upd & calls & S0 & U & C).
      exists upd, calls. refine (conj _ (conj U C)). apply (SemReadNondet (SyntaxKind k) (rho k ("nd" ++ nstr cnt))). exact S0.
    - (* ReadReg *)
      cbn [symA] in Hg, Hk, Hnc |- *.
      destruct (IH (SVar k ("r_" ++ r)) (rho k ("r_" ++ r)) eq_refl pc cnt Hpc Hg Hk Hnc) as (upd & calls & S0 & U & C).
      exists upd, calls. refine (conj _ (conj U C)). eapply SemReadReg; [exact (Hold r k Hin)|exact S0].
    - (* ReadRegN *)
      cbn [symA] in Hg, Hk, Hnc |- *. revert Hg Hk Hnc.
      destruct (symA (c1 (natSome (option (SExp (Bit 32))) None (SVar (Bit 32) ("rvd_" ++ r))))
                  (eAnd pc (SVar Bool ("rvv_" ++ r))) cnt eff0) as [[rt cnt1] d1] eqn:Eta.
      destruct (symA (c1 None) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1 d1) as [[rf cnt2] e2] eqn:Efa.
      intros Hg Hk Hnc. cbn [fst snd] in Hg, Hk, Hnc |- *.
      destruct (HoldN r Hnin) as (x & Hf & Hv & Hd).
      destruct x as [w|].
      + (* Some w : branche Some active *)
        assert (Hv': rho Bool ("rvv_" ++ r) = true) by exact Hv.
        assert (Hpc1: den rho (eAnd pc (SVar Bool ("rvv_" ++ r))) = true)
          by (cbn [den eAnd evalBinBool]; rewrite Hpc, Hv'; reflexivity).
        assert (Hoff: den rho (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) = false)
          by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hv'; reflexivity).
        pose proof (symA_off rho _ (c1 None) _ cnt1 Hoff d1) as Hse. rewrite Efa in Hse. cbn [snd] in Hse.
        pose proof (InAll_sameEn rho _ _ Hse) as Hin2. pose proof (keysAll_sameEn rho _ _ Hse) as Hke.
        destruct Hse as (SE1 & SE2 & SE3 & SE4).
        assert (Hrn: RnO rho (Some (SVar (Bit 32) ("rvd_" ++ r))) (Some w)).
        { constructor. exact (Hd w eq_refl). }
        rewrite Hn_some in Eta.
        rewrite Hke in Hk. rewrite SE4 in Hg. rewrite SE2 in Hnc.
        pose proof (IH (Some (SVar (Bit 32) ("rvd_" ++ r))) (Some w) Hrn (eAnd pc (SVar Bool ("rvv_" ++ r))) cnt) as IT.
        unfold ConclEN, runE, runV in IT. rewrite Eta in IT. cbn [fst snd] in IT.
        destruct (IT Hpc1 Hg Hk Hnc) as (upd & calls & S0 & U & C).
        exists upd, calls. refine (conj _ (conj _ _)).
        * eapply SemReadReg; [exact Hf|]. cbn [den]. rewrite Hv'. exact S0.
        * intros r' e. rewrite Hin2. exact (U r' e).
        * rewrite SE2. exact C.
      + (* None : branche None active *)
        assert (Hv': rho Bool ("rvv_" ++ r) = false) by exact Hv.
        assert (Hoff: den rho (eAnd pc (SVar Bool ("rvv_" ++ r))) = false)
          by (cbn [den eAnd evalBinBool]; rewrite Hv'; apply Bool.andb_false_r).
        assert (Hpc2: den rho (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) = true)
          by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hv'; reflexivity).
        pose proof (symA_off rho _ (c1 (natSome (option (SExp (Bit 32))) None (SVar (Bit 32) ("rvd_" ++ r)))) _ cnt Hoff eff0) as Hse.
        rewrite Eta in Hse. cbn [snd] in Hse.
        pose proof (InAll_sameEn rho _ _ Hse) as Hin1. pose proof (keysAll_sameEn rho _ _ Hse) as Hke.
        destruct Hse as (O1 & O2 & O3 & O4).
        cbn [e_writes e_calls e_guard eff0 enW enC] in O1, O2, O4.
        destruct (symA_shift _ (c1 None) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1 d1) as (Rv2 & Rc2 & Sh2).
        rewrite Efa in Rv2, Sh2. cbn [snd fst] in Rv2, Sh2.
        destruct (Shift_all rho _ _ _ Sh2) as (Uall2 & Csh2 & Gsh2).
        pose proof (keysAll_shift rho _ _ _ Sh2) as Pk2.
        pose proof (keysAll_empty rho eff0 eq_refl eq_refl) as Ke0. rewrite Ke0 in Hke.
        rewrite Hke in Pk2. cbn [app] in Pk2.
        pose proof (Permutation_NoDup Pk2 Hk) as Hk3.
        rewrite Csh2, O2 in Hnc. rewrite Gsh2, O4 in Hg. cbn [app e_guard eff0 den eTrue evalConstT andb] in Hg. cbn [app] in Hnc.
        pose proof (IH None None (RnNone rho) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1) as IF.
        unfold ConclEN, runE, runV in IF.
        destruct (IF Hpc2 Hg Hk3 Hnc) as (upd & calls & S0 & U & C).
        exists upd, calls. refine (conj _ (conj _ _)).
        * eapply SemReadReg; [exact Hf|]. cbn [den]. rewrite Hv'. rewrite Rv2. exact S0.
        * intros r' e. rewrite Uall2, Hin1, (U r' e).
          assert (Hne: ~ InAll rho eff0 r' e) by (intro H0; exact (InAll_empty rho _ r' e H0 eq_refl eq_refl)).
          tauto.
        * rewrite Csh2, O2. cbn [app]. exact C.
    - (* WriteReg *)
      cbn [symA] in Hg, Hk, Hnc |- *.
      destruct (symA_shift _ a1 pc cnt (mkEff (e_guard eff0) (e_writes eff0 ++ [(pc, r, existT _ k (joinE e1))]) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (keysAll_shift rho _ _ _ Sh) as Pk.
      pose proof (Permutation_NoDup Pk Hk) as Hk'.
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      rewrite Gsh in Hg. rewrite Csh in Hnc.
      cbn [e_writes e_calls e_guard eff0 enC app] in Hg, Hnc.
      cbn [den eTrue evalConstT] in Hg. cbn [andb] in Hg. cbn [enC app] in Hnc.
      unfold keysAll in Hk'. cbn [e_writes e_nwrites eff0 enW enNv enN app map fst] in Hk'. rewrite Hpc in Hk'. cbn [app map fst] in Hk'.
      inversion Hk' as [|? ? Hni Hk'']; subst.
      destruct (IH pc cnt Hpc Hg Hk'' Hnc) as (upd & calls & S0 & U & C).
      assert (Hnone: M.find r upd = None).
      { destruct (M.find r upd) as [v|] eqn:Ef; [|reflexivity]. exfalso. apply Hni.
        apply (InAll_key rho _ r v). apply (proj1 (U r v)). exact Ef. }
      exists (M.add r (existT _ (SyntaxKind k) (evalExpr e2)) upd), calls. rewrite Rv.
      refine (conj _ (conj _ _)).
      + eapply SemWriteReg; [exact Hnone|reflexivity|exact S0].
      + intros r' e. rewrite find_add_iff, Uall. unfold InAll at 1.
        cbn [e_writes e_nwrites eff0 enW enNv enN app]. rewrite Hpc. cbn [In app]. rewrite Hj.
        split.
        * intros [[H1 H2]|[H1 H2]].
          { subst. left. left. left. reflexivity. }
          { right. apply (U r' e). exact H2. }
        * intros [[[H|H]|H]|H].
          { left. injection H as H1 H2. split; [symmetry; exact H1|symmetry; exact H2]. }
          { destruct H. }
          { destruct H. }
          { right. split; [|exact ((proj2 (U r' e)) H)]. intro Hr. subst r'. rewrite (proj2 (U r e) H) in Hnone. discriminate. }
      + intro m. rewrite Csh. cbn [enC app]. apply C.
    - (* WriteNone *)
      cbn [symA] in Hg, Hk, Hnc |- *.
      match goal with |- context [symA a1 pc cnt ?X] =>
        destruct (symA_shift _ a1 pc cnt X) as (Rv & Rc & Sh) end.
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (keysAll_shift rho _ _ _ Sh) as Pk.
      pose proof (Permutation_NoDup Pk Hk) as Hk'.
      match type of Hk' with NoDup (keysAll _ ?X ++ _) => rewrite (keysAll_nw1 rho X pc _ _ _ eq_refl eq_refl Hpc) in Hk' end.
      rewrite Gsh in Hg. rewrite Csh in Hnc.
      cbn [e_calls e_guard eff0 enC app] in Hg, Hnc. cbn [den eTrue evalConstT andb] in Hg. cbn [app] in Hk'.
      apply NoDup_cons_iff in Hk' as [Hni Hk''].
      destruct (IH pc cnt Hpc Hg Hk'' Hnc) as (upd & calls & S0 & U & C).
      assert (Hnone: M.find r upd = None).
      { destruct (M.find r upd) as [v|] eqn:Ef; [|reflexivity]. exfalso. apply Hni.
        apply (InAll_key rho _ r v). apply (proj1 (U r v)). exact Ef. }
      exists (M.add r (existT _ (@NativeKind (option (type (Bit 32))) None) None) upd), calls. rewrite Rv.
      refine (conj _ (conj _ _)).
      + eapply SemWriteReg; [exact Hnone|reflexivity|exact S0].
      + intros r' e. rewrite find_add_iff, Uall. unfold InAll at 1.
        cbn [e_writes e_nwrites eff0 enW enNv enN app joinE].
        unfold enNv. cbn [enN]. rewrite Hpc. cbn [map]. rewrite Hn_isF. cbn [In].
        split.
        * intros [[H1 H2]|[H1 H2]].
          { subst. left. right. left. reflexivity. }
          { right. exact ((proj1 (U r' e)) H2). }
        * intros [[H|H]|H].
          { destruct H. }
          { destruct H as [H|H]; [|destruct H]. injection H as H1 H2. left. split; [symmetry; exact H1|symmetry; exact H2]. }
          { right. split; [|exact ((proj2 (U r' e)) H)]. intro Hr. subst r'. rewrite (proj2 (U r e) H) in Hnone. discriminate. }
      + intro m. rewrite Csh. cbn [enC app]. apply C.
    - (* WriteSome *)
      cbn [symA] in Hg, Hk, Hnc |- *.
      match goal with |- context [symA a1 pc cnt ?X] =>
        destruct (symA_shift _ a1 pc cnt X) as (Rv & Rc & Sh) end.
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (keysAll_shift rho _ _ _ Sh) as Pk.
      pose proof (Permutation_NoDup Pk Hk) as Hk'.
      match type of Hk' with NoDup (keysAll _ ?X ++ _) => rewrite (keysAll_nw1 rho X pc _ _ _ eq_refl eq_refl Hpc) in Hk' end.
      rewrite Gsh in Hg. rewrite Csh in Hnc.
      cbn [e_calls e_guard eff0 enC app] in Hg, Hnc. cbn [den eTrue evalConstT andb] in Hg. cbn [app] in Hk'.
      apply NoDup_cons_iff in Hk' as [Hni Hk''].
      destruct (IH pc cnt Hpc Hg Hk'' Hnc) as (upd & calls & S0 & U & C).
      assert (Hnone: M.find r upd = None).
      { destruct (M.find r upd) as [v|] eqn:Ef; [|reflexivity]. exfalso. apply Hni.
        apply (InAll_key rho _ r v). apply (proj1 (U r v)). exact Ef. }
      exists (M.add r (existT _ (@NativeKind (option (type (Bit 32))) None) (Some x2)) upd), calls. rewrite Rv.
      refine (conj _ (conj _ _)).
      + eapply SemWriteReg; [exact Hnone|reflexivity|exact S0].
      + intros r' e. rewrite find_add_iff, Uall. unfold InAll at 1.
        cbn [e_writes e_nwrites eff0 enW enNv enN app joinE].
        unfold enNv. cbn [enN]. rewrite Hpc. cbn [map]. rewrite Hn_isT, Hn_payS, Hx. cbn [In].
        split.
        * intros [[H1 H2]|[H1 H2]].
          { subst. left. right. left. reflexivity. }
          { right. exact ((proj1 (U r' e)) H2). }
        * intros [[H|H]|H].
          { destruct H. }
          { destruct H as [H|H]; [|destruct H]. injection H as H1 H2. left. split; [symmetry; exact H1|symmetry; exact H2]. }
          { right. split; [|exact ((proj2 (U r' e)) H)]. intro Hr. subst r'. rewrite (proj2 (U r e) H) in Hnone. discriminate. }
      + intro m. rewrite Csh. cbn [enC app]. apply C.
    - (* IfElse *)
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      cbn [symA] in Hg, Hk, Hnc |- *. revert Hg Hk Hnc.
      destruct (symA ta1 (eAnd pc (joinE p1)) cnt eff0) as [[rt cnt1] d1] eqn:Eta.
      destruct (symA fa1 (eAnd pc (eNot (joinE p1))) cnt1 d1) as [[rf cnt2] e2] eqn:Efa.
      intros Hg Hk Hnc. cbn [fst snd] in Hg, Hk, Hnc |- *.
      destruct (symA_shift _ (c1 (SITE (joinE p1) rt rf)) pc cnt2 e2) as (Rv & Rc & Sh).
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (keysAll_shift rho _ _ _ Sh) as Pk.
      pose proof (Permutation_NoDup Pk Hk) as Hk'.
      rewrite Gsh in Hg. rewrite Csh in Hnc. rewrite Rv.
      destruct (den rho (joinE p1)) eqn:Hc.
      + (* branche then *)
        assert (Hpc1: den rho (eAnd pc (joinE p1)) = true) by (cbn [den eAnd evalBinBool]; rewrite Hpc, Hc; reflexivity).
        assert (Hoff: den rho (eAnd pc (eNot (joinE p1))) = false) by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hc; reflexivity).
        pose proof (symA_off rho _ fa1 _ cnt1 Hoff d1) as Hse. rewrite Efa in Hse. cbn [snd] in Hse.
        pose proof (InAll_sameEn rho _ _ Hse) as Hin2. pose proof (keysAll_sameEn rho _ _ Hse) as Hke.
        destruct Hse as (SE1 & SE2 & SE3 & SE4).
        rewrite Hke in Hk'. rewrite SE4 in Hg. apply Bool.andb_true_iff in Hg as [Hgd Hgc].
        rewrite SE2, map_app in Hnc.
        destruct (nodup_split _ _ Hk') as [Nk1 Nk2]. destruct (nodup_split _ _ Hnc) as [Nc1 Nc2].
        pose proof (IHta (eAnd pc (joinE p1)) cnt) as IT. unfold ConclEN, runE, runV in IT. rewrite Eta in IT. cbn [fst snd] in IT.
        destruct (IT Hpc1 Hgd Nk1 Nc1) as (u1 & cs1 & S1 & U1 & C1).
        assert (Hsite: den rho (SITE (joinE p1) rt rf) = den rho rt) by (cbn [den]; rewrite Hc; reflexivity).
        pose proof (IHc (SITE (joinE p1) rt rf) (den rho rt) Hsite pc cnt2) as IC. unfold ConclEN, runE, runV in IC.
        destruct (IC Hpc Hgc Nk2 Nc2) as (u2 & cs2 & S2 & U2 & C2).
        pose proof (disj_upd rho u1 u2 _ _ U1 U2 Hk') as HDu.
        pose proof (disj_calls _ _ _ _ C1 C2 Hnc) as HDc.
        destruct (calls_union _ _ _ _ C1 C2 Nc1 Nc2 HDc) as (_ & C3).
        exists (M.union u1 u2), (M.union cs1 cs2). refine (conj _ (conj _ _)).
        * eapply SemIfElseTrue; [exact HDu|exact HDc|symmetry; exact Hj|exact S1|exact S2|reflexivity|reflexivity].
        * intros r e. rewrite find_union_iff by exact HDu. rewrite Uall, (U1 r e), (U2 r e), Hin2. tauto.
        * intro m. rewrite Csh, SE2, map_app. exact (C3 m).
      + (* branche else *)
        assert (Hoff: den rho (eAnd pc (joinE p1)) = false) by (cbn [den eAnd evalBinBool]; rewrite Hc; apply Bool.andb_false_r).
        assert (Hpc2: den rho (eAnd pc (eNot (joinE p1))) = true) by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hc; reflexivity).
        pose proof (symA_off rho _ ta1 _ cnt Hoff eff0) as Hse. rewrite Eta in Hse. cbn [snd] in Hse.
        pose proof (InAll_sameEn rho _ _ Hse) as Hin1. pose proof (keysAll_sameEn rho _ _ Hse) as Hke.
        destruct Hse as (O1 & O2 & O3 & O4).
        cbn [e_writes e_calls e_guard eff0 enW enC] in O1, O2, O4.
        destruct (symA_shift _ fa1 (eAnd pc (eNot (joinE p1))) cnt1 d1) as (Rv2 & Rc2 & Sh2).
        rewrite Efa in Rv2, Sh2. cbn [snd fst] in Rv2, Sh2.
        destruct (Shift_all rho _ _ _ Sh2) as (Uall2 & Csh2 & Gsh2).
        pose proof (keysAll_shift rho _ _ _ Sh2) as Pk2.
        pose proof (keysAll_empty rho eff0 eq_refl eq_refl) as Ke0. rewrite Ke0 in Hke.
        rewrite Csh2, O2 in Hnc. rewrite Gsh2, O4 in Hg. cbn [app e_guard eff0 den eTrue evalConstT andb] in Hg. cbn [app] in Hnc.
        apply Bool.andb_true_iff in Hg as [Hgf Hgc].
        rewrite Hke in Pk2. cbn [app] in Pk2.
        pose proof (Permutation_NoDup (Permutation_app_tail (keysAll rho (snd (symA (c1 (SITE (joinE p1) rt rf)) pc cnt2 eff0))) Pk2) Hk') as Hk3.
        destruct (nodup_split _ _ Hk3) as [Nk1 Nk2].
        rewrite map_app in Hnc. destruct (nodup_split _ _ Hnc) as [Nc1 Nc2].
        pose proof (IHfa (eAnd pc (eNot (joinE p1))) cnt1) as IF. unfold ConclEN, runE, runV in IF.
        destruct (IF Hpc2 Hgf Nk1 Nc1) as (u1 & cs1 & S1 & U1 & C1).
        assert (Hsite: den rho (SITE (joinE p1) rt rf) = den rho (fst (fst (symA fa1 (eAnd pc (eNot (joinE p1))) cnt1 eff0))))
          by (cbn [den]; rewrite Hc; rewrite Rv2; reflexivity).
        pose proof (IHc (SITE (joinE p1) rt rf) _ Hsite pc cnt2) as IC. unfold ConclEN, runE, runV in IC.
        destruct (IC Hpc Hgc Nk2 Nc2) as (u2 & cs2 & S2 & U2 & C2).
        pose proof (disj_upd rho u1 u2 _ _ U1 U2 Hk3) as HDu.
        pose proof (disj_calls _ _ _ _ C1 C2 Hnc) as HDc.
        destruct (calls_union _ _ _ _ C1 C2 Nc1 Nc2 HDc) as (_ & C3).
        exists (M.union u1 u2), (M.union cs1 cs2). refine (conj _ (conj _ _)).
        * eapply SemIfElseFalse; [exact HDu|exact HDc|symmetry; exact Hj|exact S1|exact S2|reflexivity|reflexivity].
        * intros r e. rewrite find_union_iff by exact HDu. rewrite Uall, Uall2, (U1 r e), (U2 r e), Hin1.
          assert (Hne: ~ InAll rho eff0 r e) by (intro H0; exact (InAll_empty rho _ r e H0 eq_refl eq_refl)).
          tauto.
        * intro m. rewrite Csh, Csh2, O2. cbn [app]. rewrite map_app. exact (C3 m).
    - (* Assert *)
      cbn [symA] in Hg, Hk, Hnc |- *.
      destruct (symA_shift _ a1 pc cnt (mkEff (eAnd (e_guard eff0) (eOr (eNot pc) (joinE p1))) (e_writes eff0) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (keysAll_shift rho _ _ _ Sh) as Pk.
      pose proof (Permutation_NoDup Pk Hk) as Hk'.
      match type of Hk' with NoDup (keysAll _ ?X ++ _) => rewrite (keysAll_empty rho X eq_refl eq_refl) in Hk' end. cbn [app] in Hk'.
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      rewrite Gsh in Hg. rewrite Csh in Hnc.
      cbn [e_calls e_guard eff0 enC app] in Hg, Hnc.
      cbn [den eAnd eOr eNot eTrue evalBinBool evalUniBool evalConstT] in Hg. rewrite Hpc, Hj in Hg. cbn [andb orb negb] in Hg.
      apply Bool.andb_true_iff in Hg as [Hp Hg].
      destruct (IH pc cnt Hpc Hg Hk' Hnc) as (upd & calls & S0 & U & C).
      exists upd, calls. rewrite Rv. refine (conj _ (conj _ _)).
      + apply SemAssertTrue; [exact Hp|exact S0].
      + intros r e. rewrite Uall, (U r e). split; [intro H0; right; exact H0|].
        intros [H0|H0]; [exfalso; exact (InAll_empty rho _ r e H0 eq_refl eq_refl)|exact H0].
      + intro m. rewrite Csh. cbn [enC app]. apply C.
    - (* Displ *)
      cbn [symA] in Hg, Hk, Hnc |- *.
      destruct (IH pc cnt Hpc Hg Hk Hnc) as (upd & calls & S0 & U & C).
      exists upd, calls. refine (conj _ (conj U C)). apply SemDispl. exact S0.
    - (* Return *)
      cbn [symA] in Hg, Hk, Hnc |- *.
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      exists (M.empty _), (M.empty _). refine (conj _ (conj _ _)).
      + apply SemReturn. exact Hj.
      + intros r e. rewrite M.find_empty. split; [discriminate|].
        intro H0. exfalso. exact (InAll_empty rho _ r e H0 eq_refl eq_refl).
      + intro m. rewrite M.find_empty. cbn. split; [intros _ HI; exact HI|intros _; reflexivity].
  Qed.
End ExN.
