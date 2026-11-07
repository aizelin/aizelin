(** T3, palier 16 : les arguments des appels dans le sens réciproque.

    [FidConv.ar_conv] dit que les méthodes appelées par une trace [SemAction] sont exactement celles des appels activés
    de l'évaluateur symbolique, mais ne dit rien de leurs arguments. [ar_args] le complète sans toucher à [ar_conv] ni
    aux preuves de [AR] : pour toute méthode appelée par la trace avec l'argument [a], il existe un appel activé de
    l'évaluateur symbolique, à cette méthode et de même signature, dont l'argument symbolique vaut [a]. *)

From Coq Require Import String List.
Require Import Kami.Syntax Kami.Lib.FMap Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidRun fid.FidConv fid.FidRho.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Definition CItem := (BExp * string * SignatureT * nat * { k : Kind & SE k })%type.

Section Args.
  Variable rho : forall k, string -> type k.
  Variable oldRegs : RegsT.
  Variable decl : list (string * Kind).
  Hypothesis Hold : forall r k, In (r, k) decl ->
    M.find r oldRegs = Some (existT _ (SyntaxKind k) (rho k ("r_" ++ r))).

  (** Chaque appel de la trace a un appel activé de même méthode et de même signature, d'argument égal. *)
  Definition ArgsOK (calls: MethsT) (cs: list CItem) : Prop :=
    forall m s a v, M.find m calls = Some (existT SignT s (a, v)) ->
      exists c n e, In (c, m, s, n, existT (fun k => SE k) (arg s) e) cs /\ den rho c = true /\ den rho e = a.

  Lemma ArgsOK_app_l calls l1 l2 : ArgsOK calls l1 -> ArgsOK calls (l1 ++ l2).
  Proof.
    intros H m s a v Hf. destruct (H m s a v Hf) as (c & n & e & Hi & Hc & He).
    exists c, n, e. split; [apply in_or_app; left; exact Hi|split; assumption].
  Qed.

  Lemma ArgsOK_app_r calls l1 l2 : ArgsOK calls l2 -> ArgsOK calls (l1 ++ l2).
  Proof.
    intros H m s a v Hf. destruct (H m s a v Hf) as (c & n & e & Hi & Hc & He).
    exists c, n, e. split; [apply in_or_app; right; exact Hi|split; assumption].
  Qed.

  Lemma ArgsOK_union c1 c2 l : ArgsOK c1 l -> ArgsOK c2 l -> ArgsOK (M.union c1 c2) l.
  Proof.
    intros H1 H2 m s a v Hf. rewrite M.find_union in Hf.
    destruct (M.find m c1) eqn:E1.
    - injection Hf as Hf. subst s0. exact (H1 m s a v E1).
    - exact (H2 m s a v Hf).
  Qed.

  Definition ArgsC {l} (a1: ActionT SE l) (a2: ActionT type l) (pc: BExp) (cnt: nat) : Prop :=
    NoND a1 -> forall upd calls rv, SemAction oldRegs a2 upd calls rv -> Hc rho calls -> den rho pc = true ->
      ArgsOK calls (e_calls (runE a1 pc cnt)).

  Theorem ar_args lret a1 a2 (H: AR rho decl lret a1 a2) : forall pc cnt, ArgsC a1 a2 pc cnt.
  Proof.
    induction H as [lret meth s m1 m2 c1 c2 E A IH | lret k e1 e2 c1 c2 E A IH | lret k c1 c2 A IH | lret r k c1 c2 Hin A IH
                   | lret r k e1 e2 a1 a2 E A IH | lret p1 p2 k ta1 ta2 fa1 fa2 c1 c2 E Ata IHta Afa IHfa Ac IHc
                   | lret p1 p2 a1 a2 E A IH | lret l1 l2 a1 a2 A IH | lret e1 e2 E];
      intros pc cnt; unfold ArgsC, runE; intros Hnd0 upd calls rv Sm Hcc Hpc.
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
      pose proof (Hold r k Hin) as Hf0. rewrite Hf in Hf0. pose proof (f_equal (fun o : option { fk : FullKind & fullType type fk } => match o with Some x => x | None => existT _ (SyntaxKind k) v end) Hf0) as Hv.
      cbn in Hv. apply Eqdep.EqdepTheory.inj_pair2 in Hv. subst v.
      exact (IH (SVar k ("r_" ++ r)) (rho k ("r_" ++ r)) eq_refl pc cnt (Hnd0 _) upd calls rv S0 Hcc Hpc).
    - (* WriteReg *)
      cbn [symA].
      destruct (symA_shift _ a1 pc cnt (mkEff (e_guard eff0) (e_writes eff0 ++ [(pc, r, existT _ k (joinE e1))]) (e_calls eff0) (e_fail eff0) (e_nwrites eff0))) as (Rv & Rc & Sh).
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
        pose proof (IHta (eAnd pc (joinE p1)) cnt) as IT. unfold ArgsC, runE in IT. rewrite Eta in IT. cbn [snd] in IT.
        pose proof (IT Nta _ _ _ S1 Hcc1 Hpc1) as A1.
        pose proof (ar_conv rho oldRegs decl Hold _ _ _ Ata (eAnd pc (joinE p1)) cnt) as CT.
        unfold ConclC, runE, runV in CT. rewrite Eta in CT. cbn [fst snd] in CT.
        destruct (CT Nta _ _ _ S1 Hcc1 Hpc1) as (_ & _ & _ & Hrv1 & _ & _).
        assert (Hsite: den rho (SITE (joinE p1) rt rf) = r1) by (cbn [den]; rewrite Hb; symmetry; exact Hrv1).
        pose proof (IHc (SITE (joinE p1) rt rf) r1 Hsite pc cnt2) as IC. unfold ArgsC, runE in IC.
        pose proof (IC (Nc _) _ _ _ S2 Hcc2 Hpc) as A2.
        apply ArgsOK_union.
        * apply ArgsOK_app_l. apply ArgsOK_app_l. exact A1.
        * apply ArgsOK_app_r. exact A2.
      + (* branche else *)
        assert (Ep: evalExpr p2 = false) by (symmetry; exact Hj). rewrite Ep in Hrest.
        destruct Hrest as (S1 & S2 & Hu & Hcl). subst upd calls.
        destruct (Hc_union rho _ _ HDc Hcc) as (Hcc1 & Hcc2).
        assert (Hpc2: den rho (eAnd pc (eNot (joinE p1))) = true) by (cbn [den eAnd eNot evalBinBool evalUniBool]; rewrite Hpc, Hb; reflexivity).
        pose proof (IHfa (eAnd pc (eNot (joinE p1))) cnt1) as IF. unfold ArgsC, runE in IF.
        pose proof (IF Nfa _ _ _ S1 Hcc1 Hpc2) as A1.
        pose proof (ar_conv rho oldRegs decl Hold _ _ _ Afa (eAnd pc (eNot (joinE p1))) cnt1) as CF.
        unfold ConclC, runE, runV in CF.
        destruct (CF Nfa _ _ _ S1 Hcc1 Hpc2) as (_ & _ & _ & Hrv1 & _ & _).
        assert (Hsite: den rho (SITE (joinE p1) rt rf) = r1) by (cbn [den]; rewrite Hb; rewrite Rv2; symmetry; exact Hrv1).
        pose proof (IHc (SITE (joinE p1) rt rf) r1 Hsite pc cnt2) as IC. unfold ArgsC, runE in IC.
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
End Args.

(** Raccord, comme [FidRho.ar_conv_run] : sous la valuation de la trace. *)
Theorem ar_args_run oldRegs (decl: list (string * Kind)) lret (a1: ActionT SE lret) (a2: ActionT type lret)
  (HB: forall r k, In (r, k) decl -> exists v, M.find r oldRegs = Some (existT _ (SyntaxKind k) v))
  (HAR: forall rho, AR rho decl lret a1 a2) (pc: BExp) (cnt: nat) (Nd: NoND a1)
  upd calls rv (Sm: SemAction oldRegs a2 upd calls rv) (Hpc: den (rho_of oldRegs calls) pc = true) :
  ArgsOK (rho_of oldRegs calls) calls (e_calls (runE a1 pc cnt)).
Proof.
  destruct (rho_exists oldRegs calls decl HB) as (Hold & Hcc).
  exact (ar_args (rho_of oldRegs calls) oldRegs decl Hold lret a1 a2 (HAR (rho_of oldRegs calls)) pc cnt Nd upd calls rv Sm Hcc Hpc).
Qed.

Print Assumptions ar_args_run.
