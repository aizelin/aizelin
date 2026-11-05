(** T3, étape 3 (docs/t3-fidelite-cadrage.md §5.9, étape 2) : sens réciproque pour [ARN] (registres natifs), sans
    [ReadNondet].  Les écritures activées, syntaxiques ou natives, sont décrites par l'appartenance : la trace
    contient exactement les entrées [(r, e)] des écritures activées. *)

From Coq Require Import String List ZArith Arith.
Require Import Kami.Lib.Word Kami.Lib.FMap Kami.Syntax Kami.Semantics Kami.Lib.Struct Kami.Lib.ilist Kami.Lib.VectorFacts.
Require Import fid.FidSym fid.FidSound fid.FidConv fid.FidARN.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition enNv rho (ns: list (BExp * string * bool * SExp (Bit 32))) :
  list (string * { k : FullKind & fullType type k }) :=
  map (fun x : string * bool * word 32 =>
         let '(r, b, w) := x in
         (r, existT (fun k : FullKind => fullType type k) (@NativeKind (option (type (Bit 32))) None)
                    (if b then Some w else None))) (enN rho ns).

Lemma enNv_app rho l1 l2 : enNv rho (l1 ++ l2) = enNv rho l1 ++ enNv rho l2.
Proof. unfold enNv. rewrite enN_app, map_app. reflexivity. Qed.

Lemma find_add_iff {A} (m: M.t A) r r' (v e: A) :
  M.find r' (M.add r v m) = Some e <-> (r' = r /\ e = v) \/ (r' <> r /\ M.find r' m = Some e).
Proof.
  destruct (String.eqb r' r) eqn:E.
  - apply String.eqb_eq in E. subst. rewrite M.find_add_1. split.
    + intro H. left. split; [reflexivity|]. inversion H. reflexivity.
    + intros [[_ H]|[H _]]; [subst; reflexivity|exfalso; apply H; reflexivity].
  - assert (Hn: r' <> r) by (intro; subst; rewrite String.eqb_refl in E; discriminate).
    rewrite M.find_add_2 by exact Hn. split.
    + intro H. right. split; assumption.
    + intros [[H _]|[_ H]]; [exfalso; apply Hn; exact H|exact H].
Qed.

Lemma find_union_iff {A} (m1 m2: M.t A) r e : M.Disj m1 m2 ->
  M.find r (M.union m1 m2) = Some e <-> M.find r m1 = Some e \/ M.find r m2 = Some e.
Proof.
  intro HD. rewrite M.find_union. destruct (M.find r m1) eqn:E1.
  - split.
    + intro H. left. exact H.
    + intros [H|H]; [exact H|exfalso]. destruct (HD r) as [Hn|Hn]; apply Hn; apply M.F.P.F.in_find_iff; [rewrite E1|rewrite H]; discriminate.
  - split; [intro H; right; exact H|]. intros [H|H]; [discriminate H|exact H].
Qed.

Definition InAll rho (E: Eff) (r: string) (e: { k : FullKind & fullType type k }) : Prop :=
  In (r, e) (enW rho (e_writes E)) \/ In (r, e) (enNv rho (e_nwrites E)).

Lemma Shift_all rho X D e : Shift X D e ->
  (forall r e0, InAll rho e r e0 <-> InAll rho X r e0 \/ InAll rho D r e0) /\
  enC rho (e_calls e) = enC rho (e_calls X) ++ enC rho (e_calls D) /\
  den rho (e_guard e) = (den rho (e_guard X) && den rho (e_guard D))%bool.
Proof.
  intro Sh. destruct (Shift_en rho _ _ _ Sh) as (Wsh & Csh & Gsh). destruct Sh as (W & C & F & N & G).
  refine (conj _ (conj Csh Gsh)). intros r e0. unfold InAll. rewrite Wsh, N, enNv_app, !in_app_iff. tauto.
Qed.

Lemma InAll_empty rho (E: Eff) r e : InAll rho E r e -> e_writes E = nil -> e_nwrites E = nil -> False.
Proof. intros [H|H] H1 H2; rewrite ?H1, ?H2 in H; cbn in H; exact H. Qed.

Lemma InAll_sameEn rho e e' : SameEn rho e e' -> forall r x, InAll rho e' r x <-> InAll rho e r x.
Proof.
  intros (HW & HC & HN & HG) r x. unfold InAll, enNv. rewrite HW, HN. tauto.
Qed.

Lemma calls_union (l1 l2: list string) (c1 c2: MethsT) :
  (forall m, M.find m c1 = None <-> ~ In m l1) -> (forall m, M.find m c2 = None <-> ~ In m l2) ->
  NoDup l1 -> NoDup l2 -> M.Disj c1 c2 ->
  NoDup (l1 ++ l2) /\ (forall m, M.find m (M.union c1 c2) = None <-> ~ In m (l1 ++ l2)).
Proof.
  intros C1 C2 N1 N2 HD. split.
  - apply nodup_app_intro; [exact N1|exact N2|]. intros x Hx Hy. destruct (HD x) as [Hn|Hn]; apply Hn; apply M.F.P.F.in_find_iff.
    + destruct (M.find x c1) eqn:E; [discriminate|]. exfalso. exact (proj1 (C1 x) E Hx).
    + destruct (M.find x c2) eqn:E; [discriminate|]. exfalso. exact (proj1 (C2 x) E Hy).
  - intro m. rewrite M.find_union, in_app_iff.
    destruct (M.find m c1) as [u|] eqn:E1.
    + split; [discriminate|]. intro H. exfalso. apply H. left.
      destruct (in_dec String.string_dec m l1) as [Hi|Hn]; [exact Hi|].
      pose proof (proj2 (C1 m) Hn) as H0. rewrite E1 in H0. discriminate H0.
    + pose proof (proj1 (C1 m) E1) as Hna. rewrite (C2 m).
      split; intro H; [intros [H1|H2]; [exact (Hna H1)|exact (H H2)]|intro H2; apply H; right; exact H2].
Qed.

Section ConvN.
  Variable rho : forall k, string -> type k.
  Variable oldRegs : RegsT.
  Variable decl : list (string * Kind).
  Variable ndecl : list string.
  Hypothesis Hold : forall r k, In (r, k) decl ->
    M.find r oldRegs = Some (existT _ (SyntaxKind k) (rho k ("r_" ++ r))).
  Hypothesis HoldN : forall r x,
    M.find r oldRegs = Some (existT _ (@NativeKind (option (type (Bit 32))) None) x) ->
    den rho (SVar Bool ("rvv_" ++ r)) = (match x with Some _ => true | None => false end) /\
    (forall w, x = Some w -> rho (Bit 32) ("rvd_" ++ r) = w).
  (** Comportement des paramètres [natSome], [natIsSome], [natPayload] (réalisés à l'extraction OCaml,
      fid_native.ml) sur le seul genre natif [option (SExp (Bit 32))]. *)
  Hypothesis Hn_some : forall e, natSome (option (SExp (Bit 32))) None e = Some e.
  Hypothesis Hn_isT : forall e, natIsSome (option (SExp (Bit 32))) (Some e) = true.
  Hypothesis Hn_isF : natIsSome (option (SExp (Bit 32))) None = false.
  Hypothesis Hn_payS : forall e d, natPayload (option (SExp (Bit 32))) (Some e) d = e.
  Hypothesis Hn_payN : forall d, natPayload (option (SExp (Bit 32))) None d = d.

  Definition ConclN {l} (a1: ActionT SE l) (a2: ActionT type l) (pc: BExp) (cnt: nat) : Prop :=
    NoND a1 -> forall upd calls rv, SemAction oldRegs a2 upd calls rv -> Hc rho calls -> den rho pc = true ->
      den rho (e_guard (runE a1 pc cnt)) = true /\
      NoDup (map fst (enC rho (e_calls (runE a1 pc cnt)))) /\
      rv = den rho (runV a1 pc cnt) /\
      (forall r e, M.find r upd = Some e <-> InAll rho (runE a1 pc cnt) r e) /\
      (forall m, M.find m calls = None <-> ~ In m (map fst (enC rho (e_calls (runE a1 pc cnt))))).

  Theorem ar_convN lret a1 a2 (H: ARN rho decl ndecl lret a1 a2) : forall pc cnt, ConclN a1 a2 pc cnt.
  Proof.
    induction H as [lret meth s m1 m2 c1 c2 E A IH | lret k e1 e2 c1 c2 E A IH | lret k c1 c2 A IH | lret r k c1 c2 Hin A IH
                   | lret r c1 c2 Hnin A IH | lret r k e1 e2 a1 a2 E A IH | lret r a1 a2 A IH | lret r x1 x2 a1 a2 Hx A IH
                   | lret p1 p2 k ta1 ta2 fa1 fa2 c1 c2 E Ata IHta Afa IHfa Ac IHc
                   | lret p1 p2 a1 a2 E A IH | lret l1 l2 a1 a2 A IH | lret e1 e2 E];
      intros pc cnt; unfold ConclN, runE, runV; intros Hnd0 upd calls rv Sm Hcc Hpc.
    - (* MCall *)
      cbn [symA].
      destruct (symA_shift _ (c1 (SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string)) pc (S cnt)
                  (mkEff (e_guard eff0) (e_writes eff0) (e_calls eff0 ++ [(pc, meth, s, cnt, existT _ (Syntax.arg s) (joinE m1))]) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (mret & pcalls & Hnone & S0 & Hcl).
      assert (Hrho: rho (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string = mret).
      { apply (Hcc cnt meth s (evalExpr m2) mret). rewrite Hcl. apply M.find_add_1. }
      assert (Hcc': Hc rho pcalls).
      { intros cnt' meth' s' a' v' Hf. apply (Hcc cnt' meth' s' a' v'). rewrite Hcl.
        destruct (String.eqb meth' meth) eqn:Em.
        - apply String.eqb_eq in Em. subst. rewrite Hf in Hnone. discriminate.
        - assert (Hn: meth' <> meth) by (intro; subst; rewrite String.eqb_refl in Em; discriminate).
          rewrite M.find_add_2 by exact Hn. exact Hf. }
      destruct (IH (SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string) mret Hrho pc (S cnt) (Hnd0 _) upd pcalls rv S0 Hcc' Hpc)
        as (G & N2 & Hrv & U & C).
      rewrite Rv, Gsh, Csh. cbn [e_calls e_guard eff0 enC app]. rewrite Hpc.
      cbn [den eTrue evalConstT]. cbn [andb].
      refine (conj G (conj _ (conj Hrv (conj _ _)))).
      + cbn [map fst]. constructor; [exact ((proj1 (C meth)) Hnone)|exact N2].
      + intros r e. rewrite (U r e), Uall. split; [intro H; right; exact H|].
        intros [H|H]; [exfalso; exact (InAll_empty rho _ r e H eq_refl eq_refl)|exact H].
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
      pose proof (Hold r k Hin) as Hf0. rewrite Hf in Hf0.
      pose proof (f_equal (fun o : option { fk : FullKind & fullType type fk } => match o with Some x => x | None => existT _ (SyntaxKind k) v end) Hf0) as Hv.
      cbn in Hv. apply Eqdep.EqdepTheory.inj_pair2 in Hv. subst v.
      exact (IH (SVar k ("r_" ++ r)) (rho k ("r_" ++ r)) eq_refl pc cnt (Hnd0 _) upd calls rv S0 Hcc Hpc).
    - (* ReadRegN *)
      cbn [symA].
      destruct (symA (c1 (natSome (option (SExp (Bit 32))) None (SVar (Bit 32) ("rvd_" ++ r))))
                  (eAnd pc (SVar Bool ("rvv_" ++ r))) cnt eff0) as [[rt cnt1] d1] eqn:Eta.
      destruct (symA (c1 None) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1 d1) as [[rf cnt2] e2] eqn:Efa.
      cbn [fst snd].
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (x & Hf & S0).
      destruct (HoldN r x Hf) as (Hv & Hd).
      destruct x as [w|].
      + (* Some w : branche Some active *)
        assert (Hv': rho Bool ("rvv_" ++ r) = true) by exact Hv.
        assert (Hpc1: den rho (eAnd pc (SVar Bool ("rvv_" ++ r))) = true)
          by (cbn [den eAnd evalBinBool]; rewrite Hpc, Hv'; reflexivity).
        assert (Hoff: den rho (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) = false)
          by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hv'; reflexivity).
        pose proof (symA_off rho _ (c1 None) _ cnt1 Hoff d1) as Hse. rewrite Efa in Hse. cbn [snd] in Hse.
        pose proof (InAll_sameEn rho _ _ Hse) as Hin2.
        destruct Hse as (SE1 & SE2 & SE3 & SE4).
        assert (Hrn: RnO rho (Some (SVar (Bit 32) ("rvd_" ++ r))) (Some w)).
        { constructor. exact (Hd w eq_refl). }
        rewrite Hn_some in Eta.
        pose proof (IH (Some (SVar (Bit 32) ("rvd_" ++ r))) (Some w) Hrn (eAnd pc (SVar Bool ("rvv_" ++ r))) cnt) as IT.
        unfold ConclN, runE, runV in IT. rewrite Eta in IT. cbn [fst snd] in IT.
        destruct (IT (Hnd0 _) _ _ _ S0 Hcc Hpc1) as (G1 & Nc1 & Hrv1 & U1 & C1).
        rewrite SE2, SE4.
        refine (conj G1 (conj Nc1 (conj _ (conj _ C1)))).
        * cbn [den]. rewrite Hv'. exact Hrv1.
        * intros r' e. rewrite Hin2. exact (U1 r' e).
      + (* None : branche None active *)
        assert (Hv': rho Bool ("rvv_" ++ r) = false) by exact Hv.
        assert (Hoff: den rho (eAnd pc (SVar Bool ("rvv_" ++ r))) = false)
          by (cbn [den eAnd evalBinBool]; rewrite Hv'; apply Bool.andb_false_r).
        assert (Hpc2: den rho (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) = true)
          by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hv'; reflexivity).
        pose proof (symA_off rho _ (c1 (natSome (option (SExp (Bit 32))) None (SVar (Bit 32) ("rvd_" ++ r)))) _ cnt Hoff eff0) as Hse.
        rewrite Eta in Hse. cbn [snd] in Hse.
        pose proof (InAll_sameEn rho _ _ Hse) as Hin1.
        destruct Hse as (O1 & O2 & O3 & O4).
        cbn [e_writes e_calls e_guard eff0 enW enC] in O1, O2, O4.
        destruct (symA_shift _ (c1 None) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1 d1) as (Rv2 & Rc2 & Sh2).
        rewrite Efa in Rv2, Sh2. cbn [snd fst] in Rv2, Sh2.
        destruct (Shift_all rho _ _ _ Sh2) as (Uall2 & Csh2 & Gsh2).
        pose proof (IH None None (RnNone rho) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1) as IF.
        unfold ConclN, runE, runV in IF.
        destruct (IF (Hnd0 _) _ _ _ S0 Hcc Hpc2) as (G2 & Nc2 & Hrv2 & U2 & C2).
        rewrite Csh2, O2, Gsh2, O4. cbn [app e_guard eff0 den eTrue evalConstT]. cbn [andb].
        refine (conj G2 (conj Nc2 (conj _ (conj _ C2)))).
        * cbn [den]. rewrite Hv'. rewrite Rv2. exact Hrv2.
        * intros r' e. rewrite Uall2, Hin1, (U2 r' e).
          assert (Hne: ~ InAll rho eff0 r' e) by (intro H; exact (InAll_empty rho _ r' e H eq_refl eq_refl)).
          tauto.
    - (* WriteReg *)
      cbn [symA].
      destruct (symA_shift _ a1 pc cnt (mkEff (e_guard eff0) (e_writes eff0 ++ [(pc, r, existT _ k (joinE e1))]) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (pnews & Hnone & S0 & Hnews).
      destruct (IH pc cnt Hnd0 pnews calls rv S0 Hcc Hpc) as (G & N2 & Hrv & U & C).
      rewrite Rv, Gsh, Csh. cbn [e_calls e_guard eff0 enC app]. cbn [den eTrue evalConstT]. cbn [andb].
      refine (conj G (conj N2 (conj Hrv (conj _ C)))).
      intros r' e. rewrite Hnews, find_add_iff, Uall. unfold InAll at 1. cbn [e_writes e_nwrites eff0 enW enNv enN app]. rewrite Hpc.
      cbn [In app]. rewrite Hj. 
      split.
      + intros [[H1 H2]|[H1 H2]].
        * subst. left. left. left. reflexivity.
        * right. apply (U r' e). exact H2.
      + intros [[[H|H]|H]|H].
        * left. injection H as H1 H2. split; [symmetry; exact H1|symmetry; exact H2].
        * destruct H.
        * destruct H.
        * right. split; [|exact ((proj2 (U r' e)) H)]. intro Hr. subst. rewrite (proj2 (U r e) H) in Hnone. discriminate.
    - (* WriteNone *)
      cbn [symA].
      match goal with |- context [symA a1 pc cnt ?X] =>
        destruct (symA_shift _ a1 pc cnt X) as (Rv & Rc & Sh) end.
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (pnews & Hnone & S0 & Hnews).
      destruct (IH pc cnt Hnd0 pnews calls rv S0 Hcc Hpc) as (G & N2 & Hrv & U & C).
      rewrite Rv, Gsh, Csh. cbn [e_calls e_guard eff0 enC app]. cbn [den eTrue evalConstT]. cbn [andb].
      refine (conj G (conj N2 (conj Hrv (conj _ C)))).
      intros r' e. rewrite Hnews, find_add_iff, Uall. unfold InAll at 1.
      cbn [e_writes e_nwrites eff0 enW enNv enN app joinE].
      unfold enNv. cbn [enN]. rewrite Hpc. cbn [map]. rewrite Hn_isF. cbn [In].
      split.
      + intros [[H1 H2]|[H1 H2]].
        * subst. left. right. left. reflexivity.
        * right. exact ((proj1 (U r' e)) H2).
      + intros [[H|H]|H].
        * destruct H.
        * destruct H as [H|H]; [|destruct H]. injection H as H1 H2. left. split; [symmetry; exact H1|symmetry; exact H2].
        * right. split; [|exact ((proj2 (U r' e)) H)]. intro Hr. subst r'. rewrite (proj2 (U r e) H) in Hnone. discriminate.
    - (* WriteSome *)
      cbn [symA].
      match goal with |- context [symA a1 pc cnt ?X] =>
        destruct (symA_shift _ a1 pc cnt X) as (Rv & Rc & Sh) end.
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (pnews & Hnone & S0 & Hnews).
      destruct (IH pc cnt Hnd0 pnews calls rv S0 Hcc Hpc) as (G & N2 & Hrv & U & C).
      rewrite Rv, Gsh, Csh. cbn [e_calls e_guard eff0 enC app]. cbn [den eTrue evalConstT]. cbn [andb].
      refine (conj G (conj N2 (conj Hrv (conj _ C)))).
      intros r' e. rewrite Hnews, find_add_iff, Uall. unfold InAll at 1.
      cbn [e_writes e_nwrites eff0 enW enNv enN app joinE].
      unfold enNv. cbn [enN]. rewrite Hpc. cbn [map]. rewrite Hn_isT, Hn_payS, Hx. cbn [In].
      split.
      + intros [[H1 H2]|[H1 H2]].
        * subst. left. right. left. reflexivity.
        * right. exact ((proj1 (U r' e)) H2).
      + intros [[H|H]|H].
        * destruct H.
        * destruct H as [H|H]; [|destruct H]. injection H as H1 H2. left. split; [symmetry; exact H1|symmetry; exact H2].
        * right. split; [|exact ((proj2 (U r' e)) H)]. intro Hr. subst r'. rewrite (proj2 (U r e) H) in Hnone. discriminate.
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
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      rewrite Rv, Gsh, Csh.
      destruct (den rho (joinE p1)) eqn:Hc.
      + (* branche then *)
        assert (Ep: evalExpr p2 = true) by (symmetry; exact Hj). rewrite Ep in Hrest.
        destruct Hrest as (S1 & S2 & Hu & Hcl). subst upd calls.
        destruct (Hc_union rho _ _ HDc Hcc) as (Hcc1 & Hcc2).
        assert (Hpc1: den rho (eAnd pc (joinE p1)) = true) by (cbn [den eAnd evalBinBool]; rewrite Hpc, Hc; reflexivity).
        assert (Hoff: den rho (eAnd pc (eNot (joinE p1))) = false) by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hc; reflexivity).
        pose proof (symA_off rho _ fa1 _ cnt1 Hoff d1) as Hse. rewrite Efa in Hse. cbn [snd] in Hse.
        pose proof (InAll_sameEn rho _ _ Hse) as Hin2.
        destruct Hse as (SE1 & SE2 & SE3 & SE4).
        pose proof (IHta (eAnd pc (joinE p1)) cnt) as IT. unfold ConclN, runE, runV in IT. rewrite Eta in IT. cbn [fst snd] in IT.
        destruct (IT Nta _ _ _ S1 Hcc1 Hpc1) as (G1 & Nc1 & Hrv1 & U1 & C1).
        assert (Hsite: den rho (SITE (joinE p1) rt rf) = r1) by (cbn [den]; rewrite Hc; symmetry; exact Hrv1).
        pose proof (IHc (SITE (joinE p1) rt rf) r1 Hsite pc cnt2) as IC. unfold ConclN, runE, runV in IC.
        destruct (IC (Nc _) _ _ _ S2 Hcc2 Hpc) as (G2 & Nc2 & Hrv2 & U2 & C2).
        destruct (calls_union _ _ _ _ C1 C2 Nc1 Nc2 HDc) as (NC & C3).
        rewrite SE2, map_app, SE4.
        refine (conj _ (conj NC (conj Hrv2 (conj _ C3)))).
        * rewrite G1, G2. reflexivity.
        * intros r e. rewrite find_union_iff by exact HDu. rewrite Uall, (U1 r e), (U2 r e), Hin2. tauto.
      + (* branche else *)
        assert (Ep: evalExpr p2 = false) by (symmetry; exact Hj). rewrite Ep in Hrest.
        destruct Hrest as (S1 & S2 & Hu & Hcl). subst upd calls.
        destruct (Hc_union rho _ _ HDc Hcc) as (Hcc1 & Hcc2).
        assert (Hoff: den rho (eAnd pc (joinE p1)) = false) by (cbn [den eAnd evalBinBool]; rewrite Hc; apply Bool.andb_false_r).
        assert (Hpc2: den rho (eAnd pc (eNot (joinE p1))) = true) by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hc; reflexivity).
        pose proof (symA_off rho _ ta1 _ cnt Hoff eff0) as Hse. rewrite Eta in Hse. cbn [snd] in Hse.
        pose proof (InAll_sameEn rho _ _ Hse) as Hin1.
        destruct Hse as (O1 & O2 & O3 & O4).
        cbn [e_writes e_calls e_guard eff0 enW enC] in O1, O2, O4.
        destruct (symA_shift _ fa1 (eAnd pc (eNot (joinE p1))) cnt1 d1) as (Rv2 & Rc2 & Sh2).
        rewrite Efa in Rv2, Sh2. cbn [snd fst] in Rv2, Sh2.
        destruct (Shift_all rho _ _ _ Sh2) as (Uall2 & Csh2 & Gsh2).
        pose proof (IHfa (eAnd pc (eNot (joinE p1))) cnt1) as IF. unfold ConclN, runE, runV in IF.
        destruct (IF Nfa _ _ _ S1 Hcc1 Hpc2) as (G1 & Nc1 & Hrv1 & U1 & C1).
        assert (Hsite: den rho (SITE (joinE p1) rt rf) = r1) by (cbn [den]; rewrite Hc; rewrite Rv2; symmetry; exact Hrv1).
        pose proof (IHc (SITE (joinE p1) rt rf) r1 Hsite pc cnt2) as IC. unfold ConclN, runE, runV in IC.
        destruct (IC (Nc _) _ _ _ S2 Hcc2 Hpc) as (G2 & Nc2 & Hrv2 & U2 & C2).
        destruct (calls_union _ _ _ _ C1 C2 Nc1 Nc2 HDc) as (NC & C3).
        rewrite Csh2, O2, Gsh2, O4. cbn [app e_guard eff0 den eTrue evalConstT]. rewrite map_app.
        refine (conj _ (conj NC (conj Hrv2 (conj _ C3)))).
        * rewrite G1, G2. reflexivity.
        * intros r e. rewrite find_union_iff by exact HDu. rewrite Uall, Uall2, (U1 r e), (U2 r e), Hin1.
          assert (Hne: ~ InAll rho eff0 r e) by (intro H; exact (InAll_empty rho _ r e H eq_refl eq_refl)).
          tauto.
    - (* Assert *)
      cbn [symA].
      destruct (symA_shift _ a1 pc cnt (mkEff (eAnd (e_guard eff0) (eOr (eNot pc) (joinE p1))) (e_writes eff0) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      destruct (Shift_all rho _ _ _ Sh) as (Uall & Csh & Gsh).
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (S0 & Hp).
      destruct (IH pc cnt Hnd0 upd calls rv S0 Hcc Hpc) as (G & N2 & Hrv & U & C).
      rewrite Rv, Gsh, Csh. cbn [e_calls e_guard eff0 enC app].
      cbn [den eAnd eOr eNot eTrue evalBinBool evalUniBool evalConstT]. rewrite Hpc, Hj, Hp. cbn [andb orb negb].
      refine (conj G (conj N2 (conj Hrv (conj _ C)))).
      intros r e. rewrite (U r e), Uall. split; [intro H; right; exact H|].
      intros [H|H]; [exfalso; exact (InAll_empty rho _ r e H eq_refl eq_refl)|exact H].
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
      refine (conj eq_refl (conj (NoDup_nil _) (conj _ (conj _ _)))).
      + rewrite Hr. symmetry. exact Hj.
      + intros r e. rewrite M.find_empty. split; [discriminate|].
        intro H. exfalso. exact (InAll_empty rho _ r e H eq_refl eq_refl).
      + intro m. rewrite M.find_empty. cbn. split; [intros _ HI; exact HI|intros _; reflexivity].
  Qed.
End ConvN.
