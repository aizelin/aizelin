  (** * Invariant de T-user sur le registre privilégié (J3b/A3.1, décision D5)

      [priv_quiet] (défini dans KamiCsr.v) : le registre privilégié ne peut déclencher aucune
      interruption.  Tout pas de Kami que la plateforme de base accepte (mot non privilégié, saut
      pris à cible alignée) laisse ce registre inchangé : l'invariant est donc conservé, et
      [kamiStep_sound_q] ajoute cette conclusion à [kamiStep_sound]. *)

  Lemma priv_unch_pgmInit:
    forall km1 kupd cs,
      Step kamiProc km1 kupd
           {| annot := Some (Some "pgmInit"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = FMap.M.find "priv"%string km1.
  Proof.
    intros km1 kupd cs Hstep.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: (subst kupd; kregmap_red; reflexivity).
  Qed.

  Lemma priv_unch_pgmInitEnd:
    forall km1 kupd cs,
      Step kamiProc km1 kupd
           {| annot := Some (Some "pgmInitEnd"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = FMap.M.find "priv"%string km1.
  Proof.
    intros km1 kupd cs Hstep.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: (subst kupd; kregmap_red; reflexivity).
  Qed.

  Lemma priv_unch_execLd:
    forall km1 kupd cs,
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLd"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = FMap.M.find "priv"%string km1.
  Proof.
    intros km1 kupd cs Hstep.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: (subst kupd; kregmap_red; reflexivity).
  Qed.

  Lemma priv_unch_execLdZ:
    forall km1 kupd cs,
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLdZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = FMap.M.find "priv"%string km1.
  Proof.
    intros km1 kupd cs Hstep.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: (subst kupd; kregmap_red; reflexivity).
  Qed.

  Lemma priv_unch_execSt:
    forall km1 kupd cs,
      Step kamiProc km1 kupd
           {| annot := Some (Some "execSt"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = FMap.M.find "priv"%string km1.
  Proof.
    intros km1 kupd cs Hstep.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: (subst kupd; kregmap_red; reflexivity).
  Qed.

  Lemma priv_quiet_of_unch km1 km2 :
    priv_quiet km1 ->
    FMap.M.find "priv"%string km2 = FMap.M.find "priv"%string km1 ->
    priv_quiet km2.
  Proof.
    intros (x & Hf & HI & HP) Hu. exists x. refine (conj _ (conj HI HP)). rewrite Hu; exact Hf.
  Qed.

  (** Un pas de la règle [execNm] accepté par la plateforme de base ne touche pas au registre privilégié. *)
  Lemma user_priv_unch_execNm:
    forall km1 t0 rm1 post kupd cs
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1) (Hq: priv_quiet_w km1),
      states_related (km1, t0) rm1 ->
      mcomp_sat_unit (run1 iset) rm1 post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = FMap.M.find "priv"%string km1.
  Proof.
    intros.
    destruct Hq as (xq & Hprivq & HI & Hoff).
    match goal with
    | [Hs: states_related (km1, t0) rm1 |- _] => pose proof (fetch_ok_of_sr km1 t0 rm1 xq Hs Hoff) as Hfb0
    end.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.

    kinvert_more.
    kinv_action_dest_nosimpl.
    block_subst kupd.
    red_regmap.
    red_trivial_conds.
    cleanup_trivial.
    unblock_subst kupd.

    (** Evaluate (invert) the two fetchers *)
    rt. eval_kami_fetch. rt.
    destruct Memory.load_Z eqn:? in *; Option.inversion_option; subst z.
    rt.
    subst inst'.
    match goal with [Hr: rinst = _ |- _] => rewrite Hr in * end.
    rewrite bits.unsigned_of_Z_small in *; cycle 1.
    { simpl Z.mul.
      clear; match goal with |- context [Zmod.unsigned ?x] => pose proof wordToN_bound x; set x in * end; 
      rewrite <-Z_of_N_wordToN. simpl Nat.mul in *; simpl NatLib.Npow2 in *.
      change nwidth with 32%nat. Lia.lia. }

    (** Symbolic evaluation of Kami decode/execute *)
    kami_cbn_all.

    (* -- pick the subterm for the Kami instruction *)
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat
      match goal with
      | [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H
      end.
    clearbody kinst.
    match goal with
    | [Hp: pc_related kpc rpc |- _] =>
        pose proof (fb_pc_conv _ _ _ Hp Hfb0) as Hfb;
        rewrite ?(ev_privIsF_ok _ _ _ _ _ _ Hfb) in *
    end.
    rewrite ?(ev_privIsI_F _ _ _ _ _ _ (HI _ ltac:(eassumption))) in *.

    (* J3b/A2.2 : un mot que le matériel juge privilégié, ou un saut/branche pris à cible désalignée
     * (il lève une exception), ne passe pas la plateforme de base ; sinon [isP] est faux et le
     * matériel retrouve exactement les équations de T-user. *)
    destruct (m_isP (Zmod.unsigned kinst)) eqn:Hpriv.
    { exfalso.
      match goal with
      | [Hs: mcomp_sat _ _ _ |- _] => exact (base_tail_priv_false kinst _ _ Hpriv Hs)
      end. }
    match goal with
    | [H: context [evalExpr (rv32PrivIsJ nwidth type ?x ?v1 ?v2 ?pc kinst)] |- _] =>
        pose proof (ev_privIsJ x v1 v2 pc kinst) as Hiv; rewrite Hpriv in Hiv; cbn [orb] in Hiv;
        destruct (evalExpr (rv32PrivIsJ nwidth type x v1 v2 pc kinst)) eqn:HPJ;
        [ exfalso;
          match goal with
          | [Hs: mcomp_sat _ _ _, Hrr: regs_related ?krf ?rrf, Hpc: pc_related ?kpc ?rpc,
             Hz: scmm_inv_rf_zero ?krf |- _] =>
              assert (Hv1: krf (evalUniBit (ConstExtract 15 5 12) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 15 20));
              [ rewrite (getReg_krf krf rrf _ Hz Hrr); rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst); reflexivity | ];
              assert (Hv2: krf (evalUniBit (ConstExtract 20 5 7) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 20 25));
              [ rewrite (getReg_krf krf rrf _ Hz Hrr); rewrite (unsigned_split2_split1_as_bitSlice' 20 5 7 kinst); reflexivity | ];
              assert (Hke: pc = rpc) by (red in Hpc; first [congruence | (subst; reflexivity)]);
              pose proof (jmis_eq rrf _ _ pc kinst Hv1 Hv2) as HJe;
              try rewrite HPJ in Hiv; rewrite <- Hiv in HJe; rewrite Hke in HJe;
              refine (base_tail_jmis_false kinst _ _ _ _ Hs); exact (eq_sym HJe)
          end
        | clear Hiv HPJ ]
    end.
    cbv iota in *.
    subst kupd. kregmap_red. reflexivity.
  Qed.

  (** Un pas de la règle [execNmZ] accepté par la plateforme de base ne touche pas au registre privilégié. *)
  Lemma user_priv_unch_execNmZ:
    forall km1 t0 rm1 post kupd cs
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1) (Hq: priv_quiet_w km1),
      states_related (km1, t0) rm1 ->
      mcomp_sat_unit (run1 iset) rm1 post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNmZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = FMap.M.find "priv"%string km1.
  Proof.
    intros.
    destruct Hq as (xq & Hprivq & HI & Hoff).
    match goal with
    | [Hs: states_related (km1, t0) rm1 |- _] => pose proof (fetch_ok_of_sr km1 t0 rm1 xq Hs Hoff) as Hfb0
    end.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.

    kinvert_more.
    kinv_action_dest_nosimpl.
    block_subst kupd.
    red_regmap.
    red_trivial_conds.
    cleanup_trivial.
    unblock_subst kupd.

    (** Evaluate (invert) the two fetchers *)
    rt. eval_kami_fetch. rt.
    destruct Memory.load_Z eqn:? in *; Option.inversion_option; subst z.
    rt.
    subst inst'.
    match goal with [Hr: rinst = _ |- _] => rewrite Hr in * end.
    rewrite bits.unsigned_of_Z_small in *; cycle 1.
    { simpl Z.mul.
      clear; match goal with |- context [Zmod.unsigned ?x] => pose proof wordToN_bound x; set x in * end; 
      rewrite <-Z_of_N_wordToN. simpl Nat.mul in *; simpl NatLib.Npow2 in *.
      change nwidth with 32%nat. Lia.lia. }

    (** Symbolic evaluation of Kami decode/execute *)
    kami_cbn_all.

    (* -- pick the subterm for the Kami instruction *)
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat
      match goal with
      | [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H
      end.
    clearbody kinst.
    match goal with
    | [Hp: pc_related kpc rpc |- _] =>
        pose proof (fb_pc_conv _ _ _ Hp Hfb0) as Hfb;
        rewrite ?(ev_privIsF_ok _ _ _ _ _ _ Hfb) in *
    end.
    rewrite ?(ev_privIsI_F _ _ _ _ _ _ (HI _ ltac:(eassumption))) in *.

    (* J3b/A2.2 : un mot que le matériel juge privilégié, ou un saut/branche pris à cible désalignée
     * (il lève une exception), ne passe pas la plateforme de base ; sinon [isP] est faux et le
     * matériel retrouve exactement les équations de T-user. *)
    destruct (m_isP (Zmod.unsigned kinst)) eqn:Hpriv.
    { exfalso.
      match goal with
      | [Hs: mcomp_sat _ _ _ |- _] => exact (base_tail_priv_false kinst _ _ Hpriv Hs)
      end. }
    match goal with
    | [H: context [evalExpr (rv32PrivIsJ nwidth type ?x ?v1 ?v2 ?pc kinst)] |- _] =>
        pose proof (ev_privIsJ x v1 v2 pc kinst) as Hiv; rewrite Hpriv in Hiv; cbn [orb] in Hiv;
        destruct (evalExpr (rv32PrivIsJ nwidth type x v1 v2 pc kinst)) eqn:HPJ;
        [ exfalso;
          match goal with
          | [Hs: mcomp_sat _ _ _, Hrr: regs_related ?krf ?rrf, Hpc: pc_related ?kpc ?rpc,
             Hz: scmm_inv_rf_zero ?krf |- _] =>
              assert (Hv1: krf (evalUniBit (ConstExtract 15 5 12) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 15 20));
              [ rewrite (getReg_krf krf rrf _ Hz Hrr); rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst); reflexivity | ];
              assert (Hv2: krf (evalUniBit (ConstExtract 20 5 7) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 20 25));
              [ rewrite (getReg_krf krf rrf _ Hz Hrr); rewrite (unsigned_split2_split1_as_bitSlice' 20 5 7 kinst); reflexivity | ];
              assert (Hke: pc = rpc) by (red in Hpc; first [congruence | (subst; reflexivity)]);
              pose proof (jmis_eq rrf _ _ pc kinst Hv1 Hv2) as HJe;
              try rewrite HPJ in Hiv; rewrite <- Hiv in HJe; rewrite Hke in HJe;
              refine (base_tail_jmis_false kinst _ _ _ _ Hs); exact (eq_sym HJe)
          end
        | clear Hiv HPJ ]
    end.
    cbv iota in *.
    subst kupd. kregmap_red. reflexivity.
  Qed.

  Lemma priv_unch_irqSample:
    forall km1 kupd cs,
      Step kamiProc km1 kupd
           {| annot := Some (Some "irqSample"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = FMap.M.find "priv"%string km1.
  Proof.
    intros km1 kupd cs Hstep.
    eapply KamiProc.invert_Kami_irqSample in Hstep; [|reflexivity].
    destruct Hstep as [_ Hk].
    apply Hk. discriminate.
  Qed.

  Lemma priv_quiet_step:
    forall (m1 m2: KamiMachine) (klbl: Kami.Semantics.LabelT)
           (m1': RiscvMachine) (t0: list Event) (post: RiscvMachine -> Prop)
           (Hkreach: Kami.Semantics.reachable m1 kamiProc) (Hq: priv_quiet m1),
      kamiStep m1 m2 klbl ->
      states_related (m1, t0) m1' ->
      mcomp_sat_unit (run1 iset) m1' post ->
      priv_quiet m2.
  Proof.
    intros m1 m2 klbl m1' t0 post Hkreach Hq Hks Hsr Hsat.
    pose proof (priv_quiet_w_of_quiet _ Hq) as Hqw.
    destruct Hks as [kupd [? ?]]; subst.
    assert (PHide (Step kamiProc m1 kupd klbl)) by (constructor; assumption).
    apply scmm_inv_ok in Hkreach; [|reflexivity|apply pgm_init_not_mmio].
    kinvert.

    - FMap.mred; try exact Hq.
    - FMap.mred; try exact Hq.
    - kinvert_pre; eapply priv_quiet_of_unch; [exact Hq | eapply priv_unch_pgmInit; eauto].
    - kinvert_pre; eapply priv_quiet_of_unch; [exact Hq | eapply priv_unch_pgmInitEnd; eauto].
    - kinvert_pre; eapply priv_quiet_of_unch; [exact Hq | eapply priv_unch_execLd; eauto].
    - kinvert_pre; eapply priv_quiet_of_unch; [exact Hq | eapply priv_unch_execLdZ; eauto].
    - kinvert_pre; eapply priv_quiet_of_unch; [exact Hq | eapply priv_unch_execSt; eauto].
    - kinvert_pre; exfalso; eapply kamiStep_no_execLdF; eauto.
    - kinvert_pre; exfalso; eapply kamiStep_no_execStF; eauto.
    - kinvert_pre; eapply priv_quiet_of_unch; [exact Hq | eapply user_priv_unch_execNm; eauto].
    - kinvert_pre; eapply priv_quiet_of_unch; [exact Hq | eapply user_priv_unch_execNmZ; eauto].
    - kinvert_pre; eapply priv_quiet_of_unch; [exact Hq | eapply priv_unch_irqSample; eauto].
  Qed.

  (** [kamiStep_sound] avec l'invariant : c'est ce théorème que [KamiRiscv.v] utilise. *)
  Theorem kamiStep_sound_q:
    forall (m1 m2: KamiMachine) (klbl: Kami.Semantics.LabelT)
           (m1': RiscvMachine) (t0: list Event) (post: RiscvMachine -> Prop)
           (Hkreach: Kami.Semantics.reachable m1 kamiProc) (Hq: priv_quiet m1),
      kamiStep m1 m2 klbl ->
      states_related (m1, t0) m1' ->
      mcomp_sat_unit (run1 iset) m1' post ->
      priv_quiet m2 /\
      ((states_related (m2, t0) m1' /\ klbl.(calls) = FMap.M.empty _) \/
       exists m2' t,
         KamiLabelR klbl t /\ states_related (m2, t ++ t0) m2' /\ post m2').
  Proof.
    intros m1 m2 klbl m1' t0 post Hkreach Hq Hks Hsr Hsat.
    split.
    - exact (priv_quiet_step m1 m2 klbl m1' t0 post Hkreach Hq Hks Hsr Hsat).
    - exact (kamiStep_sound m1 m2 klbl m1' t0 post Hkreach Hq Hks Hsr Hsat).
  Qed.

