(** T3, palier 16 : les arguments des appels dans le sens réciproque, pour les cinq règles à registre natif
    (d'après [FidConvN.ar_convN], mêmes hypothèses de contrat sur [natSome], [natIsSome], [natPayload]). *)

From Coq Require Import String List.
Require Import Kami.Syntax Kami.Lib.FMap Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidRun fid.FidAR fid.FidConv fid.FidRho fid.FidGlue fid.FidARN fid.FidConvN
  fid.FidGlueN fid.FidArgs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section ArgsN.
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
  Hypothesis Hn_some : forall e, natSome (option (SExp (Bit 32))) None e = Some e.
  Hypothesis Hn_isT : forall e, natIsSome (option (SExp (Bit 32))) (Some e) = true.
  Hypothesis Hn_isF : natIsSome (option (SExp (Bit 32))) None = false.
  Hypothesis Hn_payS : forall e d, natPayload (option (SExp (Bit 32))) (Some e) d = e.

  Definition ArgsCN {l} (a1: ActionT SE l) (a2: ActionT type l) (pc: BExp) (cnt: nat) : Prop :=
    NoND a1 -> forall upd calls rv, SemAction oldRegs a2 upd calls rv -> Hc rho calls -> den rho pc = true ->
      ArgsOK rho calls (e_calls (runE a1 pc cnt)).

  Theorem ar_argsN lret a1 a2 (H: ARN rho decl ndecl lret a1 a2) : forall pc cnt, ArgsCN a1 a2 pc cnt.
  Proof.
    induction H as [lret meth s m1 m2 c1 c2 E A IH | lret k e1 e2 c1 c2 E A IH | lret k c1 c2 A IH | lret r k c1 c2 Hin A IH
                   | lret r c1 c2 Hnin A IH | lret r k e1 e2 a1 a2 E A IH | lret r a1 a2 A IH | lret r x1 x2 a1 a2 Hx A IH
                   | lret p1 p2 k ta1 ta2 fa1 fa2 c1 c2 E Ata IHta Afa IHfa Ac IHc
                   | lret p1 p2 a1 a2 E A IH | lret l1 l2 a1 a2 A IH | lret e1 e2 E];
      intros pc cnt; unfold ArgsCN, runE; intros Hnd0 upd calls rv Sm Hcc Hpc.
    - (* MCall *)
      cbn [symA].
      destruct (symA_shift _ (c1 (SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string)) pc (S cnt)
                  (mkEff (e_guard eff0) (e_writes eff0) (e_calls eff0 ++ [(pc, meth, s, cnt, existT _ (Syntax.arg s) (joinE m1))]) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      destruct Sh as (_ & Cc & _). rewrite Cc. cbn [e_calls eff0 app].
      pose proof (joinE_sound rho (fun T a b => a = b) _ _ _ E) as Hj. cbn in Hj.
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
      pose proof (IH (SVar (ret s) ("c" ++ nstr cnt ++ "_" ++ meth)%string) mret Hrho pc (S cnt) (Hnd0 _) upd pcalls rv S0 Hcc' Hpc)
        as IA.
      intros m' s' a' v' Hf. rewrite Hcl in Hf.
      destruct (String.eqb m' meth) eqn:Em.
      + apply String.eqb_eq in Em. subst m'. rewrite M.find_add_1 in Hf. injection Hf as Es Ha Hv. subst s'.
        apply Eqdep.EqdepTheory.inj_pair2 in Ha. apply Eqdep.EqdepTheory.inj_pair2 in Hv. subst a' v'.
        exists pc, cnt, (joinE m1). split; [left; reflexivity|]. split; [exact Hpc|exact Hj].
      + assert (Hn: m' <> meth) by (intro; subst; rewrite String.eqb_refl in Em; discriminate).
        rewrite M.find_add_2 in Hf by exact Hn.
        destruct (IA m' s' a' v' Hf) as (c & n & e & Hi & Hc1 & He).
        exists c, n, e. split; [right; exact Hi|split; assumption].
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
      destruct (symA_shift _ (c1 None) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1 d1) as (Rv2 & Rc2 & Sh2).
      rewrite Efa in Rv2, Sh2. cbn [snd fst] in Rv2, Sh2.
      destruct Sh2 as (_ & Cc2 & _). rewrite Cc2.
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (x & Hf & S0).
      destruct (HoldN r x Hf) as (Hv & Hd).
      destruct x as [w|].
      + (* Some w : branche Some active *)
        assert (Hv': rho Bool ("rvv_" ++ r) = true) by exact Hv.
        assert (Hpc1: den rho (eAnd pc (SVar Bool ("rvv_" ++ r))) = true)
          by (cbn [den eAnd evalBinBool]; rewrite Hpc, Hv'; reflexivity).
        assert (Hrn: RnO rho (Some (SVar (Bit 32) ("rvd_" ++ r))) (Some w)).
        { constructor. exact (Hd w eq_refl). }
        rewrite Hn_some in Eta.
        pose proof (IH (Some (SVar (Bit 32) ("rvd_" ++ r))) (Some w) Hrn (eAnd pc (SVar Bool ("rvv_" ++ r))) cnt) as IT.
        unfold ArgsCN, runE in IT. rewrite Eta in IT. cbn [snd] in IT.
        apply ArgsOK_app_l. exact (IT (Hnd0 _) _ _ _ S0 Hcc Hpc1).
      + (* None : branche None active *)
        assert (Hv': rho Bool ("rvv_" ++ r) = false) by exact Hv.
        assert (Hpc2: den rho (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) = true)
          by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hv'; reflexivity).
        pose proof (IH None None (RnNone rho) (eAnd pc (eNot (SVar Bool ("rvv_" ++ r)))) cnt1) as IF.
        unfold ArgsCN, runE in IF.
        apply ArgsOK_app_r. exact (IF (Hnd0 _) _ _ _ S0 Hcc Hpc2).
    - (* WriteReg *)
      cbn [symA].
      destruct (symA_shift _ a1 pc cnt (mkEff (e_guard eff0) (e_writes eff0 ++ [(pc, r, existT _ k (joinE e1))]) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      destruct Sh as (_ & Cc & _). rewrite Cc. cbn [e_calls eff0 app].
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (pnews & Hnone & S0 & Hnews).
      exact (IH pc cnt Hnd0 pnews calls rv S0 Hcc Hpc).
    - (* WriteNone *)
      cbn [symA].
      match goal with |- context [symA a1 pc cnt ?X] =>
        destruct (symA_shift _ a1 pc cnt X) as (Rv & Rc & Sh) end.
      destruct Sh as (_ & Cc & _). rewrite Cc. cbn [e_calls eff0 app].
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (pnews & Hnone & S0 & Hnews).
      exact (IH pc cnt Hnd0 pnews calls rv S0 Hcc Hpc).
    - (* WriteSome *)
      cbn [symA].
      match goal with |- context [symA a1 pc cnt ?X] =>
        destruct (symA_shift _ a1 pc cnt X) as (Rv & Rc & Sh) end.
      destruct Sh as (_ & Cc & _). rewrite Cc. cbn [e_calls eff0 app].
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (pnews & Hnone & S0 & Hnews).
      exact (IH pc cnt Hnd0 pnews calls rv S0 Hcc Hpc).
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
      destruct Sh as (_ & Cc & _). rewrite Cc.
      destruct (symA_shift _ fa1 (eAnd pc (eNot (joinE p1))) cnt1 d1) as (Rv2 & Rc2 & Sh2).
      rewrite Efa in Rv2, Sh2. cbn [snd fst] in Rv2, Sh2.
      destruct Sh2 as (_ & Cc2 & _). rewrite Cc2.
      destruct (den rho (joinE p1)) eqn:Hb.
      + (* branche then *)
        assert (Ep: evalExpr p2 = true) by (symmetry; exact Hj). rewrite Ep in Hrest.
        destruct Hrest as (S1 & S2 & Hu & Hcl). subst upd calls.
        destruct (Hc_union rho _ _ HDc Hcc) as (Hcc1 & Hcc2).
        assert (Hpc1: den rho (eAnd pc (joinE p1)) = true) by (cbn [den eAnd evalBinBool]; rewrite Hpc, Hb; reflexivity).
        pose proof (IHta (eAnd pc (joinE p1)) cnt) as IT. unfold ArgsCN, runE in IT. rewrite Eta in IT. cbn [snd] in IT.
        pose proof (IT Nta _ _ _ S1 Hcc1 Hpc1) as A1.
        pose proof (ar_convN rho oldRegs decl ndecl Hold HoldN Hn_some Hn_isT Hn_isF Hn_payS _ _ _ Ata (eAnd pc (joinE p1)) cnt) as CT.
        unfold ConclN, runE, runV in CT. rewrite Eta in CT. cbn [fst snd] in CT.
        destruct (CT Nta _ _ _ S1 Hcc1 Hpc1) as (_ & _ & Hrv1 & _ & _).
        assert (Hsite: den rho (SITE (joinE p1) rt rf) = r1) by (cbn [den]; rewrite Hb; symmetry; exact Hrv1).
        pose proof (IHc (SITE (joinE p1) rt rf) r1 Hsite pc cnt2) as IC. unfold ArgsCN, runE in IC.
        pose proof (IC (Nc _) _ _ _ S2 Hcc2 Hpc) as A2.
        apply ArgsOK_union.
        * apply ArgsOK_app_l. apply ArgsOK_app_l. exact A1.
        * apply ArgsOK_app_r. exact A2.
      + (* branche else *)
        assert (Ep: evalExpr p2 = false) by (symmetry; exact Hj). rewrite Ep in Hrest.
        destruct Hrest as (S1 & S2 & Hu & Hcl). subst upd calls.
        destruct (Hc_union rho _ _ HDc Hcc) as (Hcc1 & Hcc2).
        assert (Hpc2: den rho (eAnd pc (eNot (joinE p1))) = true) by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hb; reflexivity).
        pose proof (IHfa (eAnd pc (eNot (joinE p1))) cnt1) as IF. unfold ArgsCN, runE in IF.
        pose proof (IF Nfa _ _ _ S1 Hcc1 Hpc2) as A1.
        pose proof (ar_convN rho oldRegs decl ndecl Hold HoldN Hn_some Hn_isT Hn_isF Hn_payS _ _ _ Afa (eAnd pc (eNot (joinE p1))) cnt1) as CF.
        unfold ConclN, runE, runV in CF.
        destruct (CF Nfa _ _ _ S1 Hcc1 Hpc2) as (_ & _ & Hrv1 & _ & _).
        assert (Hsite: den rho (SITE (joinE p1) rt rf) = r1) by (cbn [den]; rewrite Hb; rewrite Rv2; symmetry; exact Hrv1).
        pose proof (IHc (SITE (joinE p1) rt rf) r1 Hsite pc cnt2) as IC. unfold ArgsCN, runE in IC.
        pose proof (IC (Nc _) _ _ _ S2 Hcc2 Hpc) as A2.
        apply ArgsOK_union.
        * apply ArgsOK_app_l. apply ArgsOK_app_r. exact A1.
        * apply ArgsOK_app_r. exact A2.
    - (* Assert *)
      cbn [symA].
      destruct (symA_shift _ a1 pc cnt (mkEff (eAnd (e_guard eff0) (eOr (eNot pc) (joinE p1))) (e_writes eff0) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
      destruct Sh as (_ & Cc & _). rewrite Cc. cbn [e_calls eff0 app].
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (S0 & Hp).
      exact (IH pc cnt Hnd0 upd calls rv S0 Hcc Hpc).
    - (* Displ *)
      cbn [symA].
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      exact (IH pc cnt Hnd0 upd calls rv Inv Hcc Hpc).
    - (* Return *)
      cbn [symA].
      pose proof (inversionSemAction Sm) as Inv; cbn in Inv.
      destruct Inv as (Hr & Hu & Hcl). subst upd calls.
      intros m s a v Hf. rewrite M.find_empty in Hf. discriminate.
  Qed.
End ArgsN.

(** Pour une règle à registre natif (comme [FidGlueN.rule_convN]). *)
Theorem rule_argsN nm r (Hr: rule_of nm = Some r) (HAR: ARNrule nm) (HN: NoNDrule nm)
  oldRegs (xs: string -> option (type (Bit 32)))
  (HB: forall r0 k, In (r0, k) decl -> exists v, M.find r0 oldRegs = Some (existT _ (SyntaxKind k) v))
  (WFN: forall r0 x, M.find r0 oldRegs = Some (existT _ (@NativeKind (option (type (Bit 32))) None) x) -> x = xs r0)
  (Hn_some : forall e, natSome (option (SExp (Bit 32))) None e = Some e)
  (Hn_isT : forall e, natIsSome (option (SExp (Bit 32))) (Some e) = true)
  (Hn_isF : natIsSome (option (SExp (Bit 32))) None = false)
  (Hn_payS : forall e d, natPayload (option (SExp (Bit 32))) (Some e) d = e)
  (pc: BExp) (cnt: nat) upd calls rv (Sm: SemAction oldRegs (Kami.Lib.Struct.attrType r type) upd calls rv)
  (Hpc: den (rho_ofN oldRegs calls xs) pc = true) :
  ArgsOK (rho_ofN oldRegs calls xs) calls (e_calls (runE (Kami.Lib.Struct.attrType r SE) pc cnt)).
Proof.
  destruct (rho_existsN oldRegs calls decl xs HB WFN) as (Hold & HoldN & Hcc).
  unfold NoNDrule in HN. rewrite Hr in HN.
  assert (HA: forall rho0, ARN rho0 decl ndecl Void (Kami.Lib.Struct.attrType r SE) (Kami.Lib.Struct.attrType r type)).
  { intro rho0. pose proof (HAR rho0) as H. rewrite Hr in H. exact H. }
  exact (ar_argsN (rho_ofN oldRegs calls xs) oldRegs decl ndecl Hold HoldN Hn_some Hn_isT Hn_isF Hn_payS Void _ _
           (HA (rho_ofN oldRegs calls xs)) pc cnt HN upd calls rv Sm Hcc Hpc).
Qed.

Print Assumptions rule_argsN.
