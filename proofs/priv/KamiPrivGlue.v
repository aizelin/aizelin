  (** * Recollement T-priv (J3b/A2.1) *)

  (** Comme [kami_cbn_all], sans déplier les fonctions privilégiées (pour garder [ev_privIs] etc. applicables). *)
  Ltac kami_cbn_nopriv :=
    cbn [evalExpr evalUniBool evalBinBool evalBinBit
                  evalConstT getDefaultConst isEq Data BitsPerByte Nat.mul Nat.add Nat.sub
                  AlignInstT DstE DstK DstT ExecT f3Lb f3Lbu f3Lh f3Lhu f3Lw getFunct3E getFunct6E getFunct7E getOffsetIE getOffsetSBE getOffsetSE getOffsetShamtE getHiShamtE getOffsetUE getOffsetUJE getOpcodeE getRdE getRs1E getRs1ValueE getRs2E getRs2ValueE IsMMIOE IsMMIOT LdAddrCalcT LdAddrE LdAddrK LdAddrT LdDstE LdDstK LdDstT LdSrcE LdSrcK LdSrcT LdTypeE LdTypeK LdTypeT LdValCalcT MemInit memInst memOp mm mmioExec nextPc NextPcT OpcodeE OpcodeK OpcodeT opLd opNm opSt OptypeE OptypeK OptypeT Pc pinst procInitDefault procInst RqFromProc RsToProc rv32AlignInst rv32CalcLdAddr rv32CalcStAddr rv32CalcStByteEn rv32DataBytes rv32GetDst rv32GetLdAddr rv32GetLdDst rv32GetLdSrc rv32GetLdType rv32GetOptype rv32GetSrc1 rv32GetSrc2 rv32GetStAddr rv32GetStSrc rv32GetStVSrc rv32InstBytes rv32RfIdx scmm Src1E Src1K Src1T Src2E Src2K Src2T StAddrCalcT StByteEnCalcT StAddrE StAddrK StAddrT StateE StateK StateT StSrcE StSrcK StSrcT StVSrcE StVSrcK StVSrcT] in *.

  Local Notation sPriv rm cs md := (mkMPrivMachine rm cs md).

  Arguments rv32FetchBad : simpl never.

  Lemma AddrAligned_of_mod4 (a: word) : Zmod.unsigned a mod 4 = 0 -> AddrAligned a.
  Proof.
    intros H. cbv [AddrAligned].
    apply wordToN_inj. apply N2Z.inj_iff.
    rewrite unsigned_split1_as_bitSlice.
    match goal with | |- context [@wordToN ?sz _] => change sz with 32%nat end.
    rewrite bitSlice_alt by Lia.lia.
    cbn. rewrite Z.div_1_r. rewrite <- Z_of_N_wordToN in H. exact H.
  Qed.

  Lemma AddrAligned_mod4 (a: word) : AddrAligned a -> Zmod.unsigned a mod 4 = 0.
  Proof.
    intros H. cbv [AddrAligned] in H.
    apply (f_equal (fun w => Z.of_N (wordToN w))) in H. cbv beta in H.
    rewrite unsigned_split1_as_bitSlice in H.
    match type of H with context [@wordToN ?sz _] => change sz with 32%nat in H end.
    rewrite bitSlice_alt in H by Lia.lia. cbn in H. rewrite Z.div_1_r in H.
    rewrite <- Z_of_N_wordToN. exact H.
  Qed.

  (** C4b : la vérification PMP du fetch du matériel ([rv32FetchBad]) est la négation de la garde de la
      spécification ([pmp_fetchR]) ; pour un pc aligné (invariant de [states_related]). *)
  Lemma hw_fetchBad_eq x3 h md (pc: Word.word 32) :
    hw_rel x3 h md -> AddrAligned pc ->
    evalExpr (rv32FetchBad nwidth type x3 pc) = negb (pmp_fetchR (of_hw h) md (Zmod.unsigned pc)).
  Proof.
    intros Hrel Hal. rewrite ev_fetchBad.
    destruct Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    cbv [pmp_fetchR pmp_gate pmp_okR of_hw]. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3].
    rewrite R14, R15, R16, R17, R18, R9.
    destruct (hf9 x3).
    - reflexivity.
    - rewrite (pmp_ok_machine _ _ _ _ _ Instr (Zmod.unsigned pc) 4); [reflexivity | | | ].
      + apply (bits.unsigned_range pc). Lia.lia.
      + right. right. reflexivity.
      + exact (AddrAligned_mod4 pc Hal).
  Qed.

  Lemma hw_fetchBad_false x3 h md (pc: Word.word 32) :
    hw_rel x3 h md -> AddrAligned pc -> pmp_fetchR (of_hw h) md (Zmod.unsigned pc) = true ->
    evalExpr (rv32FetchBad nwidth type x3 pc) = false.
  Proof. intros H1 H0 H2. rewrite (hw_fetchBad_eq x3 h md pc H1 H0), H2. reflexivity. Qed.

  Lemma hw_fetchBad_true x3 h md (pc: Word.word 32) :
    hw_rel x3 h md -> AddrAligned pc -> pmp_fetchR (of_hw h) md (Zmod.unsigned pc) = false ->
    evalExpr (rv32FetchBad nwidth type x3 pc) = true.
  Proof. intros H1 H0 H2. rewrite (hw_fetchBad_eq x3 h md pc H1 H0), H2. reflexivity. Qed.

  Lemma states_related_aligned km1 t0 rm1 :
    states_related (km1, t0) rm1 -> AddrAligned rm1.(getMachine).(RiscvMachine.getPc).
  Proof.
    intros H. inversion H; subst.
    match goal with [Hv: pc_related_and_valid _ _ |- _] => exact (proj1 Hv) end.
  Qed.

  (** Le registre [pc] de Kami porte la valeur reliée au pc de la spécification. *)
  Lemma RegsToT_pc km kpc krf pinit im dm :
    RegsToT km = Some (kamiStMk kpc krf pinit im dm) ->
    FMap.M.find "pc"%string km = Some (existT _ (SyntaxKind (Pc nwidth)) kpc).
  Proof.
    unfold RegsToT, KamiProc.pRegsToT. intros H.
    destruct (FMap.M.find "pc"%string km) as [[[k|] v]|] eqn:E1; try discriminate H.
    cbn beta iota in H.
    destruct (decKind k (Pc nwidth)) as [Heq|Hne]; try discriminate H.
    subst k. cbn in H.
    destruct (FMap.M.find "rf"%string km) as [[[k1|] v1]|]; try discriminate H.
    cbn beta iota in H.
    destruct (decKind k1 (Vector (Data rv32DataBytes) rv32RfIdx)) as [Heq1|Hne1]; try discriminate H.
    subst k1. cbn in H.
    destruct (FMap.M.find "pinit"%string km) as [[[k2|] v2]|]; try discriminate H.
    cbn beta iota in H.
    destruct (decKind k2 Bool) as [Heq2|Hne2]; try discriminate H.
    subst k2. cbn in H.
    destruct (FMap.M.find "pgm"%string km) as [[[k3|] v3]|]; try discriminate H.
    cbn beta iota in H.
    destruct (decKind k3 (Vector (Data rv32InstBytes) (Z.to_nat instrMemSizeLg))) as [Heq3|Hne3]; try discriminate H.
    subst k3. cbn in H.
    destruct (FMap.M.find "mem"%string km) as [[[k4|] v4]|]; try discriminate H.
    cbn beta iota in H.
    destruct (decKind k4 (Vector (Bit BitsPerByte) (Z.to_nat memSizeLg))) as [Heq4|Hne4]; try discriminate H.
    subst k4. cbn in H.
    injection H as Hv _ _ _ _. cbn in Hv. rewrite Hv. reflexivity.
  Qed.

  (** Identifie la valeur du registre [pc] lue par la règle (variable de Kami) avec le [kpc] de l'état relié,
      à partir de [Hpc0 : find "pc" km1 = Some kpc] posé avant les réductions de registres. *)
  Ltac pc_ident km1 :=
    try match goal with
    | [Hp0: FMap.M.find "pc"%string km1 = Some (existT _ _ ?kp), H0: FMap.M.find "pc"%string km1 = Some (existT _ _ ?xx) |- _] =>
        tryif constr_eq kp xx then idtac else
          (let Hf1 := fresh "Hf1" in
           pose proof Hp0 as Hf1; rewrite H0 in Hf1; injection Hf1 as Hf1;
           apply Eqdep.EqdepTheory.inj_pair2 in Hf1; subst xx)
    end.

  Lemma fetch_ok_w_of_gate km1 t0 rm1 h md x3 :
    states_related (km1, t0) rm1 -> hw_rel x3 h md ->
    pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
    fetch_ok_w km1 x3.
  Proof.
    intros Hsr Hrel Hfg st Hst.
    inversion Hsr; subst.
    match goal with
    | [Hr: RegsToT km1 = Some (kamiStMk ?kp _ _ _ _), Hpc: pc_related_and_valid ?kp ?rp |- _] =>
        rewrite Hr in Hst; injection Hst as <-;
        destruct Hpc as [Hal Hpc]; red in Hpc; subst kp;
        exact (hw_fetchBad_false x3 h md _ Hrel Hal Hfg)
    end.
  Qed.

  (** Sans faute de fetch, les enveloppes [rv32Priv*F] valent les enveloppes [rv32Priv*I] ; [Hfg] est la
      garde de la spécification sur le pc de l'instruction. *)
  Ltac fb_to_I Hrel Hfg :=
    match goal with
    | [Hpc: pc_related ?kp ?rp, Hr: hw_rel ?xx _ _, Hal: AddrAligned ?rp |- _] =>
        let Hfb := fresh "Hfb" in
        assert (Hfb: evalExpr (rv32FetchBad nwidth type xx kp) = false)
          by (red in Hpc; subst kp; exact (hw_fetchBad_false xx _ _ _ Hr Hal Hfg));
        rewrite ?(ev_privIsF_ok _ _ _ _ _ _ Hfb), ?(ev_privValF_ok _ _ _ _ _ _ _ Hfb),
                ?(ev_privNpcF_ok _ _ _ _ _ _ Hfb), ?(ev_privNextF_ok _ _ _ _ _ _ Hfb) in *
    end.

  Lemma kamiStep_priv_case_execNm_P:
    forall km1 t0 rm1 h md post kupd cs x3 b z
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1) (HI: m_irq x3 b = false),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      FMap.M.find "mtip"%string km1 = Some (existT _ (SyntaxKind Bool) b) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      Memory.load_Z rm1.(getMachine).(RiscvMachine.getMem) rm1.(getMachine).(RiscvMachine.getPc) 4 = Some z ->
      m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = true ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNm"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hp0 Hfg Hrun Hstep.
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
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    change (isXAddr4 rpc riscvXAddrs) in Hxa.
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    fb_to_I Hrel Hfg.
    assert (Hp: m_isP (Zmod.unsigned kinst) = true).
    { rewrite H5 in Hz. injection Hz as <-. rewrite H11, Zmod.of_Z_unsigned in Hp0. exact Hp0. }
    destruct (m_isP_op _ Hp) as (Hn3 & Hn35 & Hn99).
    assert (Hnb: (if weq (evalUniBit (Trunc 7 25) kinst) $Kami.Ex.IsaRv32.opcode_BRANCH then true else false) = false).
    { refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
      replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice (Zmod.unsigned kinst) 0 7)
        by (symmetry; exact (opcode_unsigned kinst)).
      rewrite k_opbr. apply Z.eqb_neq. exact Hn99. }
    rewrite Hnb in H, H14. cbv iota in H, H14.
    (* Aizelin (isa-conf) : MISC-MEM (opcode 15) a x0 pour destination (rv32GetDst) ; execNm, qui exige une
       destination non nulle, l'exclut. *)
    destruct (Z.eq_dec (bitSlice (Zmod.unsigned kinst) 0 7) 15) as [E15 | N15].
    { exfalso.
      match type of H14 with context [if weq (evalUniBit (Trunc 7 25) kinst) ?k then true else false] =>
        assert (Ht: (if weq (evalUniBit (Trunc 7 25) kinst) k then true else false) = true) end.
      { refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
        replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice (Zmod.unsigned kinst) 0 7)
          by (symmetry; exact (opcode_unsigned kinst)).
        rewrite E15. vm_compute. reflexivity. }
      rewrite Ht in H14. cbv iota in H14. vm_compute in H14. discriminate H14. }
    match type of H14 with context [if weq (evalUniBit (Trunc 7 25) kinst) ?k then true else false] =>
        assert (Hn15: (if weq (evalUniBit (Trunc 7 25) kinst) k then true else false) = false) end.
    { refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
        replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice (Zmod.unsigned kinst) 0 7)
          by (symmetry; exact (opcode_unsigned kinst)).
        apply Z.eqb_neq. intro EE. apply N15. rewrite EE. vm_compute. reflexivity. }
    rewrite Hn15 in H, H14. cbv iota in H, H14.
    pose proof (jmis_nonP (krf (evalUniBit (ConstExtract 15 5 12) kinst)) (krf (evalUniBit (ConstExtract 20 5 7) kinst)) kpc kinst Hp) as HJf.
    rewrite (ev_privIsI_F _ _ _ _ _ _ HI), (ev_privValI_F _ _ _ _ _ _ _ HI), (ev_privNpcI_F _ _ _ _ _ _ HI), (ev_privNextI_F _ _ _ _ _ _ HI) in H.
    rewrite ev_privIsJ, Hp, HJf in H. cbv beta iota delta [orb] in H.
    rewrite (ev_privValJ_F x4 _ _ _ kpc kinst HJf), (ev_privNpcJ_F x4 _ _ kpc kinst HJf), (ev_privNextJ_F x4 _ _ kpc kinst HJf) in H.
    cbv iota in H.
    red in H3. subst kpc.
    assert (Hrdk: Z.of_N (wordToN (evalUniBit (ConstExtract 7 5 20) kinst)) = bitSlice (Zmod.unsigned kinst) 7 12)
      by exact (unsigned_split2_split1_as_bitSlice' 7 5 20 kinst).
    assert (Hrdnz: bitSlice (Zmod.unsigned kinst) 7 12 <> 0).
    { intro Hzz.
      assert (Ez: evalUniBit (ConstExtract 7 5 20) kinst = $0).
      { apply Zmod.unsigned_inj. rewrite <- Z_of_N_wordToN, Hrdk, Hzz. vm_compute. reflexivity. }
      rewrite Ez in H14. revert H14.
      match goal with |- context [weq ?a ?b] => destruct (weq a b) as [_ | Ne] end.
      - cbn. intro H14. inversion H14.
      - exfalso. apply Ne. reflexivity. }
    assert (Hrdlt: bitSlice (Zmod.unsigned kinst) 7 12 < 32).
    { pose proof (bitSlice_range_ex (Zmod.unsigned kinst) 7 12 ltac:(split; Lia.lia)) as Hr.
      replace (2 ^ (12 - 7)) with 32 in Hr by reflexivity. Lia.lia. }
    pose proof (bitSlice_range_ex (Zmod.unsigned kinst) 7 12 ltac:(split; Lia.lia)) as Hrdge.
    assert (Hrdw0: evalUniBit (ConstExtract 7 5 20) kinst <> $0).
    { intro E. apply Hrdnz. rewrite <- Hrdk, E. vm_compute. reflexivity. }
    pose proof (priv_shape _ Hp) as Hsh.
    assert (Hshape: match decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst)) with
                    | CSRInstruction _ => True
                    | InvalidInstruction i => 0 <= i < 2 ^ width
                    | IInstruction _ => isjump (decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst))) /\ ~ jump_ok (decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst))) rrf rpc
                    | _ => False end).
    { rewrite H11, Zmod.of_Z_unsigned. change iset with RV32IM.
      destruct Hsh as [[ci E] | E]; rewrite E; [exact I |].
      pose proof (Zmod.unsigned_range kinst) as [R | [R | R]]; [| Lia.lia | Lia.lia].
      change (2 ^ Z.of_nat 32) with 4294967296 in R.
      change (2 ^ width) with 4294967296.
      exact R. }
    match type of Hrun with
    | mcomp_sat_priv _ (mkMPrivMachine (mkMetricRiscvMachine ?m ?mc) _ _) _ _ =>
        destruct (run1_priv (Hw := eq_refl) iset m mc h md rinst _ post Hok Hshape Hfg Hxaddr H5 eq_refl Hrun)
          as (out & le & Hpsem & Hpost)
    end.
    assert (Hk0: krf $0 = $0) by assumption.
    assert (Hv1: krf (evalUniBit (ConstExtract 15 5 12) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 15 20)).
    { rewrite (getReg_krf krf rrf _ Hk0 H7). rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst). reflexivity. }
    match type of H with context [evalExpr (rv32PrivVal nwidth type x4 _ _ ?rdOld0 _ _)] => set (rdOld := rdOld0) in * end.
    assert (Hpsem': psem_ins (decode RV32IM (Zmod.unsigned kinst)) rrf h md rpc = Some out).
    { change iset with RV32IM in Hpsem. rewrite H11, Zmod.of_Z_unsigned in Hpsem. exact Hpsem. }
    pose proof (hw_matches x4 h md _ rpc kinst rdOld rrf out Hrel Hok Hp Hv1 Hpsem') as Hpost'.
    pose proof Hpost' as HPost.
    destruct Hpost' as (Htr & Hregs & Hval & Hnpc & Hnrel & Hnok).
    pose proof (out_aligned _ _ _ _ _ _ Hok Hpsem') as Hal.
    match type of Hpost with
    | post (apply_out _ ?m1 ?mc1) =>
        destruct (apply_out_fields out m1 mc1)
          as (regs' & pc' & npc' & mem' & xa' & log' & trace' & mt' & Eap & Er & Em & Ex & El & Ep & En)
    end.
    rewrite Eap in Hpost.
    refine (ex_intro _ (mkMetricRiscvMachine (RiscvMachine.mkRiscvMachine regs' pc' npc' mem' xa' log' trace') mt') _).
    exists (o_h out), (o_md out), nil.
    refine (conj _ (conj _ (conj _ _))); [ | | | exact Hpost ].
    - eapply KamiSilent; reflexivity.
    - (* états reliés *)
      subst kupd. econstructor.
      + rewrite El. exact H1.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. rewrite Ex. exact H4.
      + rewrite Ep.
        match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [p |] eqn:Enp end.
        * cbv [ok_out] in Hal. rewrite Enp in Hal.
          cbn iota. split.
          -- apply AddrAligned_of_mod4. exact Hal.
          -- red. exact (hw_post_npc_some x4 _ rpc kinst rdOld rrf out _ p HPost Enp).
        * cbn iota.
          rewrite (hw_post_npc_none x4 _ rpc kinst rdOld rrf out _ HPost Enp). exact (pc_related_plus4 rpc rpc (conj H2 eq_refl)).
      + exact En.
      + rewrite Er.
        destruct Hregs as [[Htr1 Hr] | [Hr | [Hz0 Hr0]]].
        * rewrite Hr. intros w Hw. destruct (weq w (evalUniBit (ConstExtract 7 5 20) kinst)) as [E | NE].
          -- subst w. match goal with |- context [if ?c then _ else _] => destruct c as [_ | NE0]; [ | exfalso; apply NE0; reflexivity] end; cbv iota.
             rewrite (Hval Htr1). exact (H7 _ Hrdw0).
          -- match goal with |- context [if ?c then _ else _] => destruct c as [E2 | _]; [exfalso; apply NE; exact E2 | ] end; cbv iota.
             exact (H7 w Hw).
        * rewrite Hr. rewrite setReg_put by (split; Lia.lia).
          refine (regs_related_put Registers_ok _ _ _ _ _ _ H7 Hrdk _). reflexivity.
        * exfalso. exact (Hrdnz Hz0).
      + rewrite Em. exact H9.
    - (* registre privilégié *)
      subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj Hnrel Hnok)).
  Qed.
  Lemma kamiStep_priv_case_execNmZ_P:
    forall km1 t0 rm1 h md post kupd cs x3 b z
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1) (HI: m_irq x3 b = false),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      FMap.M.find "mtip"%string km1 = Some (existT _ (SyntaxKind Bool) b) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      Memory.load_Z rm1.(getMachine).(RiscvMachine.getMem) rm1.(getMachine).(RiscvMachine.getPc) 4 = Some z ->
      m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = true ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNmZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNmZ"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hp0 Hfg Hrun Hstep.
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
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    change (isXAddr4 rpc riscvXAddrs) in Hxa.
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    fb_to_I Hrel Hfg.
    assert (Hp: m_isP (Zmod.unsigned kinst) = true).
    { rewrite H5 in Hz. injection Hz as <-. rewrite H11, Zmod.of_Z_unsigned in Hp0. exact Hp0. }
    destruct (m_isP_op _ Hp) as (Hn3 & Hn35 & Hn99).
    assert (Hnb: (if weq (evalUniBit (Trunc 7 25) kinst) $Kami.Ex.IsaRv32.opcode_BRANCH then true else false) = false).
    { refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
      replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice (Zmod.unsigned kinst) 0 7)
        by (symmetry; exact (opcode_unsigned kinst)).
      rewrite k_opbr. apply Z.eqb_neq. exact Hn99. }
    rewrite Hnb in *. cbv iota in H.
    pose proof (jmis_nonP (krf (evalUniBit (ConstExtract 15 5 12) kinst)) (krf (evalUniBit (ConstExtract 20 5 7) kinst)) kpc kinst Hp) as HJf.
    rewrite (ev_privIsI_F _ _ _ _ _ _ HI), (ev_privNpcI_F _ _ _ _ _ _ HI), (ev_privNextI_F _ _ _ _ _ _ HI) in H.
    rewrite ev_privIsJ, Hp, HJf in H. cbv beta iota delta [orb] in H.
    rewrite (ev_privNpcJ_F x4 _ _ kpc kinst HJf), (ev_privNextJ_F x4 _ _ kpc kinst HJf) in H.
    cbv iota in H.
    red in H3. subst kpc.
    assert (Hrdk: Z.of_N (wordToN (evalUniBit (ConstExtract 7 5 20) kinst)) = bitSlice (Zmod.unsigned kinst) 7 12)
      by exact (unsigned_split2_split1_as_bitSlice' 7 5 20 kinst).
    (* Aizelin (isa-conf) : la destination est nulle quand rd l'est, ou quand l'opcode est MISC-MEM (15, rv32GetDst) ;
       un mot privilégié d'opcode 15 est illégal et prend un trap (m_isP_misc_trap). *)
    assert (Hrd0: bitSlice (Zmod.unsigned kinst) 7 12 = 0 \/ bitSlice (Zmod.unsigned kinst) 0 7 = 15).
    { destruct (Z.eq_dec (bitSlice (Zmod.unsigned kinst) 0 7) 15) as [E15 | N15]; [right; exact E15 | left].
      match type of H14 with context [if weq (evalUniBit (Trunc 7 25) kinst) ?k then true else false] =>
        assert (Hn15: (if weq (evalUniBit (Trunc 7 25) kinst) k then true else false) = false) end.
      { refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
        replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice (Zmod.unsigned kinst) 0 7)
          by (symmetry; exact (opcode_unsigned kinst)).
        apply Z.eqb_neq. intro EE. apply N15. rewrite EE. vm_compute. reflexivity. }
      rewrite Hn15 in H14. cbv iota in H14.
        match goal with
        | [HH: (if weq (evalUniBit (ConstExtract 7 5 20) kinst) $0 then true else false) = true |- _] =>
            pose proof (eq_trans (eq_sym (isEq_Bit_eqb 5 _ _)) HH) as E;
            apply Z.eqb_eq in E;
            rewrite <- Hrdk, Z_of_N_wordToN, E; vm_compute; reflexivity
        end. }
    pose proof (priv_shape _ Hp) as Hsh.
    assert (Hshape: match decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst)) with
                    | CSRInstruction _ => True
                    | InvalidInstruction i => 0 <= i < 2 ^ width
                    | IInstruction _ => isjump (decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst))) /\ ~ jump_ok (decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst))) rrf rpc
                    | _ => False end).
    { rewrite H11, Zmod.of_Z_unsigned. change iset with RV32IM.
      destruct Hsh as [[ci E] | E]; rewrite E; [exact I |].
      pose proof (Zmod.unsigned_range kinst) as [R | [R | R]]; [| Lia.lia | Lia.lia].
      change (2 ^ Z.of_nat 32) with 4294967296 in R.
      change (2 ^ width) with 4294967296.
      exact R. }
    match type of Hrun with
    | mcomp_sat_priv _ (mkMPrivMachine (mkMetricRiscvMachine ?m ?mc) _ _) _ _ =>
        destruct (run1_priv (Hw := eq_refl) iset m mc h md rinst _ post Hok Hshape Hfg Hxaddr H5 eq_refl Hrun)
          as (out & le & Hpsem & Hpost)
    end.
    assert (Hk0: krf $0 = $0) by assumption.
    assert (Hv1: krf (evalUniBit (ConstExtract 15 5 12) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 15 20)).
    { rewrite (getReg_krf krf rrf _ Hk0 H7). rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst). reflexivity. }
    pose (rdOld := krf (evalUniBit (ConstExtract 7 5 20) kinst)).
    assert (Hpsem': psem_ins (decode RV32IM (Zmod.unsigned kinst)) rrf h md rpc = Some out).
    { change iset with RV32IM in Hpsem. rewrite H11, Zmod.of_Z_unsigned in Hpsem. exact Hpsem. }
    pose proof (hw_matches x4 h md _ rpc kinst rdOld rrf out Hrel Hok Hp Hv1 Hpsem') as Hpost'.
    pose proof Hpost' as HPost.
    destruct Hpost' as (Htr & Hregs & Hval & Hnpc & Hnrel & Hnok).
    pose proof (out_aligned _ _ _ _ _ _ Hok Hpsem') as Hal.
    match type of Hpost with
    | post (apply_out _ ?m1 ?mc1) =>
        destruct (apply_out_fields out m1 mc1)
          as (regs' & pc' & npc' & mem' & xa' & log' & trace' & mt' & Eap & Er & Em & Ex & El & Ep & En)
    end.
    rewrite Eap in Hpost.
    refine (ex_intro _ (mkMetricRiscvMachine (RiscvMachine.mkRiscvMachine regs' pc' npc' mem' xa' log' trace') mt') _).
    exists (o_h out), (o_md out), nil.
    refine (conj _ (conj _ (conj _ _))); [ | | | exact Hpost ].
    - eapply KamiSilent; reflexivity.
    - (* états reliés *)
      subst kupd. econstructor.
      + rewrite El. exact H1.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. rewrite Ex. exact H4.
      + rewrite Ep.
        match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [p |] eqn:Enp end.
        * cbv [ok_out] in Hal. rewrite Enp in Hal.
          cbn iota. split.
          -- apply AddrAligned_of_mod4. exact Hal.
          -- red. exact (hw_post_npc_some x4 _ rpc kinst rdOld rrf out _ p HPost Enp).
        * cbn iota.
          rewrite (hw_post_npc_none x4 _ rpc kinst rdOld rrf out _ HPost Enp). exact (pc_related_plus4 rpc rpc (conj H2 eq_refl)).
      + exact En.
      + rewrite Er.
        destruct Hregs as [[Htr1 Hr] | [Hr | [Hz0 Hr0]]].
        * rewrite Hr. exact H7.
        * destruct Hrd0 as [Hrd0 | Hop15].
          -- rewrite Hr, Hrd0, setReg_zero. exact H7.
          -- (* MISC-MEM privilégié : instruction illégale, trap, registres inchangés *)
             assert (Htrt: o_tr out = true) by (rewrite <- Htr; exact (m_isP_misc_trap _ _ Hp Hop15)).
             rewrite (psem_trap_regs _ _ _ _ _ _ Hpsem' Htrt). exact H7.
        * rewrite Hr0. exact H7.
      + rewrite Em. exact H9.
    - (* registre privilégié *)
      subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj Hnrel Hnok)).
  Qed.

  Lemma kamiStep_priv_case_execNm_J:
    forall km1 t0 rm1 h md post kupd cs x3 b z
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1) (HI: m_irq x3 b = false),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      FMap.M.find "mtip"%string km1 = Some (existT _ (SyntaxKind Bool) b) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      Memory.load_Z rm1.(getMachine).(RiscvMachine.getMem) rm1.(getMachine).(RiscvMachine.getPc) 4 = Some z ->
      m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = false ->
      jmisb (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) rm1.(getMachine).(RiscvMachine.getRegs) rm1.(getMachine).(RiscvMachine.getPc) = true ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNm"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hp0 Hj0 Hfg Hrun Hstep.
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
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    change (isXAddr4 rpc riscvXAddrs) in Hxa.
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    fb_to_I Hrel Hfg.
    assert (Hp: m_isP (Zmod.unsigned kinst) = false).
    { rewrite H5 in Hz. injection Hz as <-. rewrite H11, Zmod.of_Z_unsigned in Hp0. exact Hp0. }
    assert (Hj: jmisb (decode RV32IM (Zmod.unsigned kinst)) rrf rpc = true).
    { rewrite H5 in Hz. injection Hz as <-. rewrite H11, Zmod.of_Z_unsigned in Hj0. exact Hj0. }
    assert (Hk0: krf $0 = $0) by assumption.
    assert (Hv1: krf (evalUniBit (ConstExtract 15 5 12) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 15 20)).
    { rewrite (getReg_krf krf rrf _ Hk0 H7). rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst). reflexivity. }
    assert (Hv2: krf (evalUniBit (ConstExtract 20 5 7) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 20 25)).
    { rewrite (getReg_krf krf rrf _ Hk0 H7). rewrite (unsigned_split2_split1_as_bitSlice' 20 5 7 kinst). reflexivity. }
    assert (Nb: (if weq (evalUniBit (Trunc 7 25) kinst) $Kami.Ex.IsaRv32.opcode_BRANCH then true else false) = false).
    { destruct (Z.eq_dec (bitSlice (Zmod.unsigned kinst) 0 7) 99) as [E99 | N99].
      - exfalso.
        assert (Ht: (if weq (evalUniBit (Trunc 7 25) kinst) $Kami.Ex.IsaRv32.opcode_BRANCH then true else false) = true).
        { refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
          replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice (Zmod.unsigned kinst) 0 7)
            by (symmetry; exact (opcode_unsigned kinst)).
          rewrite E99, k_brn. reflexivity. }
        rewrite Ht in H14. cbv iota in H14. vm_compute in H14. discriminate H14.
      - refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
        replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice (Zmod.unsigned kinst) 0 7)
          by (symmetry; exact (opcode_unsigned kinst)).
        rewrite k_brn. apply Z.eqb_neq. exact N99. }
    rewrite Nb in H, H14. cbv iota in H, H14.
    (* Aizelin (isa-conf) : MISC-MEM (opcode 15) a x0 pour destination (rv32GetDst) ; execNm l'exclut. *)
    destruct (Z.eq_dec (bitSlice (Zmod.unsigned kinst) 0 7) 15) as [E15 | N15].
    { exfalso.
      match type of H14 with context [if weq (evalUniBit (Trunc 7 25) kinst) ?k then true else false] =>
        assert (Ht: (if weq (evalUniBit (Trunc 7 25) kinst) k then true else false) = true) end.
      { refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
        replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice (Zmod.unsigned kinst) 0 7)
          by (symmetry; exact (opcode_unsigned kinst)).
        rewrite E15. vm_compute. reflexivity. }
      rewrite Ht in H14. cbv iota in H14. vm_compute in H14. discriminate H14. }
    match type of H14 with context [if weq (evalUniBit (Trunc 7 25) kinst) ?k then true else false] =>
        assert (Hn15: (if weq (evalUniBit (Trunc 7 25) kinst) k then true else false) = false) end.
    { refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
        replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice (Zmod.unsigned kinst) 0 7)
          by (symmetry; exact (opcode_unsigned kinst)).
        apply Z.eqb_neq. intro EE. apply N15. rewrite EE. vm_compute. reflexivity. }
    rewrite Hn15 in H, H14. cbv iota in H, H14.
    red in H3. subst kpc.
    pose proof (jmis_eq rrf _ _ rpc kinst Hv1 Hv2) as HJe.
    rewrite Hj in HJe.
    rewrite (ev_privIsI_F _ _ _ _ _ _ HI), (ev_privValI_F _ _ _ _ _ _ _ HI), (ev_privNpcI_F _ _ _ _ _ _ HI), (ev_privNextI_F _ _ _ _ _ _ HI) in H.
    rewrite ev_privIsJ, Hp, HJe in H. cbv beta iota delta [orb] in H.
    assert (Hrdk: Z.of_N (wordToN (evalUniBit (ConstExtract 7 5 20) kinst)) = bitSlice (Zmod.unsigned kinst) 7 12)
      by exact (unsigned_split2_split1_as_bitSlice' 7 5 20 kinst).
    assert (Hrdnz: bitSlice (Zmod.unsigned kinst) 7 12 <> 0).
    { intro Hzz.
      assert (Ez: evalUniBit (ConstExtract 7 5 20) kinst = $0).
      { apply Zmod.unsigned_inj. rewrite <- Z_of_N_wordToN, Hrdk, Hzz. vm_compute. reflexivity. }
      rewrite Ez in H14. revert H14.
      match goal with |- context [weq ?a ?b] => destruct (weq a b) as [_ | Ne] end.
      - cbn. intro H14. inversion H14.
      - exfalso. apply Ne. reflexivity. }
    assert (Hrdlt: bitSlice (Zmod.unsigned kinst) 7 12 < 32).
    { pose proof (bitSlice_range_ex (Zmod.unsigned kinst) 7 12 ltac:(split; Lia.lia)) as Hr.
      replace (2 ^ (12 - 7)) with 32 in Hr by reflexivity. Lia.lia. }
    pose proof (bitSlice_range_ex (Zmod.unsigned kinst) 7 12 ltac:(split; Lia.lia)) as Hrdge.
    assert (Hrdw0: evalUniBit (ConstExtract 7 5 20) kinst <> $0).
    { intro E. apply Hrdnz. rewrite <- Hrdk, E. vm_compute. reflexivity. }
    assert (Hshape: match decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst)) with
                    | CSRInstruction _ => True
                    | InvalidInstruction i => 0 <= i < 2 ^ width
                    | IInstruction _ => isjump (decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst))) /\ ~ jump_ok (decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst))) rrf rpc
                    | _ => False end).
    { rewrite H11, Zmod.of_Z_unsigned. change iset with RV32IM. exact (hshape_j _ _ _ Hj). }
    match type of Hrun with
    | mcomp_sat_priv _ (mkMPrivMachine (mkMetricRiscvMachine ?m ?mc) _ _) _ _ =>
        destruct (run1_priv (Hw := eq_refl) iset m mc h md rinst _ post Hok Hshape Hfg Hxaddr H5 eq_refl Hrun)
          as (out & le & Hpsem & Hpost)
    end.
    match type of H with context [evalExpr (rv32PrivValJ nwidth type x4 _ _ ?rdOld0 _ _)] => set (rdOld := rdOld0) in * end.
    assert (Hpsem': psem_ins (decode RV32IM (Zmod.unsigned kinst)) rrf h md rpc = Some out).
    { change iset with RV32IM in Hpsem. rewrite H11, Zmod.of_Z_unsigned in Hpsem. exact Hpsem. }
    pose proof (hw_matchesJ x4 h md _ _ rpc kinst rdOld rrf out Hrel Hok ltac:(rewrite Hp, HJe; reflexivity) Hv1 Hv2 Hpsem') as Hpost'.
    destruct Hpost' as (Hregs & Hval & Hnpc & Hnrel & Hnok).
    pose proof (out_aligned _ _ _ _ _ _ Hok Hpsem') as Hal.
    match type of Hpost with
    | post (apply_out _ ?m1 ?mc1) =>
        destruct (apply_out_fields out m1 mc1)
          as (regs' & pc' & npc' & mem' & xa' & log' & trace' & mt' & Eap & Er & Em & Ex & El & Ep & En)
    end.
    rewrite Eap in Hpost.
    refine (ex_intro _ (mkMetricRiscvMachine (RiscvMachine.mkRiscvMachine regs' pc' npc' mem' xa' log' trace') mt') _).
    exists (o_h out), (o_md out), nil.
    refine (conj _ (conj _ (conj _ _))); [ | | | exact Hpost ].
    - eapply KamiSilent; reflexivity.
    - (* états reliés *)
      subst kupd. econstructor.
      + rewrite El. exact H1.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. rewrite Ex. exact H4.
      + rewrite Ep.
        match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [p |] eqn:Enp end.
        * cbv [ok_out] in Hal. rewrite Enp in Hal.
          cbn iota. split.
          -- apply AddrAligned_of_mod4. exact Hal.
          -- red. rewrite Enp in Hnpc. exact Hnpc.
        * cbn iota.
          rewrite Enp in Hnpc. rewrite Hnpc. exact (pc_related_plus4 rpc rpc (conj H2 eq_refl)).
      + exact En.
      + rewrite Er.
        destruct Hregs as [[Htr1 Hr] | [Hr | [Hz0 Hr0]]].
        * rewrite Hr. intros w Hw. destruct (weq w (evalUniBit (ConstExtract 7 5 20) kinst)) as [E | NE].
          -- subst w. match goal with |- context [if ?c then _ else _] => destruct c as [_ | NE0]; [ | exfalso; apply NE0; reflexivity] end; cbv iota.
             rewrite (Hval Htr1). exact (H7 _ Hrdw0).
          -- match goal with |- context [if ?c then _ else _] => destruct c as [E2 | _]; [exfalso; apply NE; exact E2 | ] end; cbv iota.
             exact (H7 w Hw).
        * rewrite Hr. rewrite setReg_put by (split; Lia.lia).
          refine (regs_related_put Registers_ok _ _ _ _ _ _ H7 Hrdk _). reflexivity.
        * exfalso. exact (Hrdnz Hz0).
      + rewrite Em. exact H9.
    - (* registre privilégié *)
      subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj Hnrel Hnok)).
  Qed.
  Lemma kamiStep_priv_case_execNmZ_J:
    forall km1 t0 rm1 h md post kupd cs x3 b z
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1) (HI: m_irq x3 b = false),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      FMap.M.find "mtip"%string km1 = Some (existT _ (SyntaxKind Bool) b) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      Memory.load_Z rm1.(getMachine).(RiscvMachine.getMem) rm1.(getMachine).(RiscvMachine.getPc) 4 = Some z ->
      m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = false ->
      jmisb (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) rm1.(getMachine).(RiscvMachine.getRegs) rm1.(getMachine).(RiscvMachine.getPc) = true ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNmZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNmZ"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hp0 Hj0 Hfg Hrun Hstep.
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
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    change (isXAddr4 rpc riscvXAddrs) in Hxa.
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    fb_to_I Hrel Hfg.
    assert (Hp: m_isP (Zmod.unsigned kinst) = false).
    { rewrite H5 in Hz. injection Hz as <-. rewrite H11, Zmod.of_Z_unsigned in Hp0. exact Hp0. }
    assert (Hj: jmisb (decode RV32IM (Zmod.unsigned kinst)) rrf rpc = true).
    { rewrite H5 in Hz. injection Hz as <-. rewrite H11, Zmod.of_Z_unsigned in Hj0. exact Hj0. }
    assert (Hk0: krf $0 = $0) by assumption.
    assert (Hv1: krf (evalUniBit (ConstExtract 15 5 12) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 15 20)).
    { rewrite (getReg_krf krf rrf _ Hk0 H7). rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst). reflexivity. }
    assert (Hv2: krf (evalUniBit (ConstExtract 20 5 7) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 20 25)).
    { rewrite (getReg_krf krf rrf _ Hk0 H7). rewrite (unsigned_split2_split1_as_bitSlice' 20 5 7 kinst). reflexivity. }
    red in H3. subst kpc.
    pose proof (jmis_eq rrf _ _ rpc kinst Hv1 Hv2) as HJe.
    rewrite Hj in HJe.
    rewrite (ev_privIsI_F _ _ _ _ _ _ HI), (ev_privNpcI_F _ _ _ _ _ _ HI), (ev_privNextI_F _ _ _ _ _ _ HI) in H.
    rewrite ev_privIsJ, Hp, HJe in H. cbv beta iota delta [orb] in H.
    assert (Hrdk: Z.of_N (wordToN (evalUniBit (ConstExtract 7 5 20) kinst)) = bitSlice (Zmod.unsigned kinst) 7 12)
      by exact (unsigned_split2_split1_as_bitSlice' 7 5 20 kinst).
    assert (Hshape: match decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst)) with
                    | CSRInstruction _ => True
                    | InvalidInstruction i => 0 <= i < 2 ^ width
                    | IInstruction _ => isjump (decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst))) /\ ~ jump_ok (decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst))) rrf rpc
                    | _ => False end).
    { rewrite H11, Zmod.of_Z_unsigned. change iset with RV32IM. exact (hshape_j _ _ _ Hj). }
    match type of Hrun with
    | mcomp_sat_priv _ (mkMPrivMachine (mkMetricRiscvMachine ?m ?mc) _ _) _ _ =>
        destruct (run1_priv (Hw := eq_refl) iset m mc h md rinst _ post Hok Hshape Hfg Hxaddr H5 eq_refl Hrun)
          as (out & le & Hpsem & Hpost)
    end.
    pose (rdOld := krf (evalUniBit (ConstExtract 7 5 20) kinst)).
    assert (Hpsem': psem_ins (decode RV32IM (Zmod.unsigned kinst)) rrf h md rpc = Some out).
    { change iset with RV32IM in Hpsem. rewrite H11, Zmod.of_Z_unsigned in Hpsem. exact Hpsem. }
    destruct (psem_jump_regs _ _ _ _ _ _ Hj Hpsem') as (Hor & Hotr).
    pose proof (hw_matchesJ x4 h md _ _ rpc kinst rdOld rrf out Hrel Hok ltac:(rewrite Hp, HJe; reflexivity) Hv1 Hv2 Hpsem') as Hpost'.
    destruct Hpost' as (Hregs & Hval & Hnpc & Hnrel & Hnok).
    pose proof (out_aligned _ _ _ _ _ _ Hok Hpsem') as Hal.
    match type of Hpost with
    | post (apply_out _ ?m1 ?mc1) =>
        destruct (apply_out_fields out m1 mc1)
          as (regs' & pc' & npc' & mem' & xa' & log' & trace' & mt' & Eap & Er & Em & Ex & El & Ep & En)
    end.
    rewrite Eap in Hpost.
    refine (ex_intro _ (mkMetricRiscvMachine (RiscvMachine.mkRiscvMachine regs' pc' npc' mem' xa' log' trace') mt') _).
    exists (o_h out), (o_md out), nil.
    refine (conj _ (conj _ (conj _ _))); [ | | | exact Hpost ].
    - eapply KamiSilent; reflexivity.
    - (* états reliés *)
      subst kupd. econstructor.
      + rewrite El. exact H1.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. rewrite Ex. exact H4.
      + rewrite Ep.
        match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [p |] eqn:Enp end.
        * cbv [ok_out] in Hal. rewrite Enp in Hal.
          cbn iota. split.
          -- apply AddrAligned_of_mod4. exact Hal.
          -- red. rewrite Enp in Hnpc. exact Hnpc.
        * cbn iota.
          rewrite Enp in Hnpc. rewrite Hnpc. exact (pc_related_plus4 rpc rpc (conj H2 eq_refl)).
      + exact En.
      + rewrite Er.
        rewrite Hor. exact H7.
      + rewrite Em. exact H9.
    - (* registre privilégié *)
      subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj Hnrel Hnok)).
  Qed.

  (** Interruption prise au commit d'une instruction « Nm » : le matériel écrit [rdOld] dans [rd] (le
      registre ne change donc pas), saute à la base de [mtvec] et met à jour le registre privilégié
      comme un trap de cause [2^31 + 3] ; c'est [irq_entry] de la spécification. *)
  Lemma kamiStep_priv_case_execNm_I:
    forall km1 t0 rm1 h md post kupd cs x3 b
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      FMap.M.find "mtip"%string km1 = Some (existT _ (SyntaxKind Bool) b) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      m_irq x3 b = true ->
      post (irq_entry (sPriv rm1 (of_hw h) md)) ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNm"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 b Hkinv Hsr Hpriv Hmt Hrel Hok HI Hirq Hfg Hrun Hstep.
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
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    change (isXAddr4 rpc riscvXAddrs) in Hxa.
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    fb_to_I Hrel Hfg.
    red in H3. subst kpc.
    rewrite (ev_privIsI_T _ _ _ _ _ _ HI) in H. cbv iota in H.
    match type of H with context [evalExpr (rv32PrivValI nwidth type x4 _ _ _ ?rdOld0 _ _)] => set (rdOld := rdOld0) in * end.
    rewrite irq_entry_apply in Hirq. cbn [RiscvMachine.getPc RiscvMachine.getRegs] in Hirq.
    match type of H with context [evalExpr (rv32PrivValI nwidth type x4 _ ?v1 ?v2 rdOld _ _)] =>
      pose proof (hw_matchesI x4 _ h md v1 v2 rpc kinst rdOld rrf Hrel Hok HI) as Hpost'
    end.
    destruct Hpost' as (Hregs & Hval & Hnpc & Hnrel & Hnok).
    pose proof (ok_out_irq h md rpc rrf Hok) as Hal.
    match type of Hirq with
    | post (apply_out ?out ?m1 ?mc1) =>
        destruct (apply_out_fields out m1 mc1)
          as (regs' & pc' & npc' & mem' & xa' & log' & trace' & mt' & Eap & Er & Em & Ex & El & Ep & En)
    end.
    rewrite Eap in Hirq.
    refine (ex_intro _ (mkMetricRiscvMachine (RiscvMachine.mkRiscvMachine regs' pc' npc' mem' xa' log' trace') mt') _).
    exists (o_h (irq_out h md rpc rrf)), (o_md (irq_out h md rpc rrf)), nil.
    refine (conj _ (conj _ (conj _ _))); [ | | | exact Hirq ].
    - eapply KamiSilent; reflexivity.
    - (* états reliés *)
      subst kupd. econstructor.
      + rewrite El. exact H1.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. rewrite Ex. exact H4.
      + rewrite Ep.
        match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [p |] eqn:Enp end.
        * cbv [ok_out] in Hal. rewrite Enp in Hal.
          cbn iota. split.
          -- apply AddrAligned_of_mod4. exact Hal.
          -- red. rewrite Enp in Hnpc. exact Hnpc.
        * cbn iota.
          rewrite Enp in Hnpc. rewrite Hnpc. exact (pc_related_plus4 rpc rpc (conj H2 eq_refl)).
      + exact En.
      + rewrite Er. cbv [irq_out trap_out_i o_regs].
        intros w Hw.
        match goal with |- context [if weq w ?d then _ else _] => destruct (weq w d) as [E | NE] end.
        * subst w. cbv iota. rewrite (Hval eq_refl). exact (H7 _ Hw).
        * cbv iota. exact (H7 w Hw).
      + rewrite Em. exact H9.
    - (* registre privilégié *)
      subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj Hnrel Hnok)).
  Qed.

  Lemma kamiStep_priv_case_execNmZ_I:
    forall km1 t0 rm1 h md post kupd cs x3 b
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      FMap.M.find "mtip"%string km1 = Some (existT _ (SyntaxKind Bool) b) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      m_irq x3 b = true ->
      post (irq_entry (sPriv rm1 (of_hw h) md)) ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNmZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNmZ"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 b Hkinv Hsr Hpriv Hmt Hrel Hok HI Hirq Hfg Hrun Hstep.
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
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    change (isXAddr4 rpc riscvXAddrs) in Hxa.
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    fb_to_I Hrel Hfg.
    red in H3. subst kpc.
    rewrite (ev_privIsI_T _ _ _ _ _ _ HI) in H. cbv iota in H.
    pose (rdOld := krf (evalUniBit (ConstExtract 7 5 20) kinst)).
    rewrite irq_entry_apply in Hirq. cbn [RiscvMachine.getPc RiscvMachine.getRegs] in Hirq.
    match type of H with context [evalExpr (rv32PrivNpcI nwidth type x4 _ ?v1 ?v2 _ _)] =>
      pose proof (hw_matchesI x4 _ h md v1 v2 rpc kinst rdOld rrf Hrel Hok HI) as Hpost'
    end.
    destruct Hpost' as (Hregs & Hval & Hnpc & Hnrel & Hnok).
    pose proof (ok_out_irq h md rpc rrf Hok) as Hal.
    match type of Hirq with
    | post (apply_out ?out ?m1 ?mc1) =>
        destruct (apply_out_fields out m1 mc1)
          as (regs' & pc' & npc' & mem' & xa' & log' & trace' & mt' & Eap & Er & Em & Ex & El & Ep & En)
    end.
    rewrite Eap in Hirq.
    refine (ex_intro _ (mkMetricRiscvMachine (RiscvMachine.mkRiscvMachine regs' pc' npc' mem' xa' log' trace') mt') _).
    exists (o_h (irq_out h md rpc rrf)), (o_md (irq_out h md rpc rrf)), nil.
    refine (conj _ (conj _ (conj _ _))); [ | | | exact Hirq ].
    - eapply KamiSilent; reflexivity.
    - (* états reliés *)
      subst kupd. econstructor.
      + rewrite El. exact H1.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. rewrite Ex. exact H4.
      + rewrite Ep.
        match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x as [p |] eqn:Enp end.
        * cbv [ok_out] in Hal. rewrite Enp in Hal.
          cbn iota. split.
          -- apply AddrAligned_of_mod4. exact Hal.
          -- red. rewrite Enp in Hnpc. exact Hnpc.
        * cbn iota.
          rewrite Enp in Hnpc. rewrite Hnpc. exact (pc_related_plus4 rpc rpc (conj H2 eq_refl)).
      + exact En.
      + rewrite Er. cbv [irq_out trap_out_i o_regs]. exact H7.
      + rewrite Em. exact H9.
    - (* registre privilégié *)
      subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj Hnrel Hnok)).
  Qed.

  Lemma kamiStep_priv_case_execNm_NP:
    forall km1 t0 rm1 h md post kupd cs x3 b z
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1) (HI: m_irq x3 b = false),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      FMap.M.find "mtip"%string km1 = Some (existT _ (SyntaxKind Bool) b) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      Memory.load_Z rm1.(getMachine).(RiscvMachine.getMem) rm1.(getMachine).(RiscvMachine.getPc) 4 = Some z ->
      m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = false ->
      jump_ok (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) rm1.(getMachine).(RiscvMachine.getRegs) rm1.(getMachine).(RiscvMachine.getPc) ->
      (forall i, decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction i -> nonmem i) ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNm"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hnp Hjok Hnm Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (priv_to_base m mc h md z post Hok Hfg Hz Hnp Hjok Hnm Hrun) as Hbase.
    destruct (kamiStep_sound_case_execNm km1 t0 _ (fun b' => post (mkMPrivMachine b' (of_hw h) md)) kupd cs
                Hkinv (quiet_w_of_at _ x3 b Hpriv Hmt HI (fetch_ok_w_of_gate _ _ _ h md x3 Hsr Hrel Hfg)) Hsr Hbase Hstep) as (rm2 & t & HL & Hsr' & Hpost').
    assert (Hunch: FMap.M.find "priv"%string (FMap.M.union kupd km1)
                   = Some (existT _ (SyntaxKind rv32PrivK) x3)).
    { clear Hbase Hpost' Hsr' HL.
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
      pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
      change (isXAddr4 rpc riscvXAddrs) in Hxa.
      rt. eval_kami_fetch. rt.
      kami_cbn_nopriv.
      match goal with
      | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
      end.
      repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
      clearbody kinst.
      fb_to_I Hrel Hfg.
      assert (Hp: m_isP (Zmod.unsigned kinst) = false).
      { match goal with
        | [Hl: Memory.load_Z _ _ 4 = Some rinst, He: rinst = Zmod.unsigned kinst |- _] =>
            rewrite Hl in Hz; injection Hz as <-; rewrite He, Zmod.of_Z_unsigned in Hnp; exact Hnp
        end. }
      assert (Hk0: krf $0 = $0) by assumption.
      assert (Hv1: krf (evalUniBit (ConstExtract 15 5 12) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 15 20)).
      { rewrite (getReg_krf krf rrf _ Hk0 H9). rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst). reflexivity. }
      assert (Hv2: krf (evalUniBit (ConstExtract 20 5 7) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 20 25)).
      { rewrite (getReg_krf krf rrf _ Hk0 H9). rewrite (unsigned_split2_split1_as_bitSlice' 20 5 7 kinst). reflexivity. }
      red in H5. subst kpc.
      assert (Hjok': jump_ok (decode RV32IM (Zmod.unsigned kinst)) rrf rpc).
      { match goal with
        | [Hl: Memory.load_Z _ _ 4 = Some rinst, He: rinst = Zmod.unsigned kinst |- _] =>
            rewrite Hl in Hz; injection Hz as <-; rewrite He, Zmod.of_Z_unsigned in Hjok; exact Hjok
        end. }
      pose proof (jump_ok_J_false rrf _ _ rpc kinst Hv1 Hv2 Hjok') as HJ.
      rewrite (ev_privIsI_F _ _ _ _ _ _ HI) in H.
      rewrite ev_privIsJ, Hp, HJ in H. cbv beta iota delta [orb] in H.
      cbv iota in H.
      subst kupd. kregmap_red. reflexivity. }
    exists rm2, h, md, t.
    refine (conj HL (conj Hsr' (conj _ Hpost'))).
    exists x3. exact (conj Hunch (conj Hrel Hok)).
  Qed.

  Lemma kamiStep_priv_case_execNmZ_NP:
    forall km1 t0 rm1 h md post kupd cs x3 b z
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1) (HI: m_irq x3 b = false),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      FMap.M.find "mtip"%string km1 = Some (existT _ (SyntaxKind Bool) b) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      Memory.load_Z rm1.(getMachine).(RiscvMachine.getMem) rm1.(getMachine).(RiscvMachine.getPc) 4 = Some z ->
      m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = false ->
      jump_ok (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) rm1.(getMachine).(RiscvMachine.getRegs) rm1.(getMachine).(RiscvMachine.getPc) ->
      (forall i, decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction i -> nonmem i) ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNmZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNmZ"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hnp Hjok Hnm Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (priv_to_base m mc h md z post Hok Hfg Hz Hnp Hjok Hnm Hrun) as Hbase.
    destruct (kamiStep_sound_case_execNmZ km1 t0 _ (fun b' => post (mkMPrivMachine b' (of_hw h) md)) kupd cs
                Hkinv (quiet_w_of_at _ x3 b Hpriv Hmt HI (fetch_ok_w_of_gate _ _ _ h md x3 Hsr Hrel Hfg)) Hsr Hbase Hstep) as (rm2 & t & HL & Hsr' & Hpost').
    assert (Hunch: FMap.M.find "priv"%string (FMap.M.union kupd km1)
                   = Some (existT _ (SyntaxKind rv32PrivK) x3)).
    { clear Hbase Hpost' Hsr' HL.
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
      pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
      change (isXAddr4 rpc riscvXAddrs) in Hxa.
      rt. eval_kami_fetch. rt.
      kami_cbn_nopriv.
      match goal with
      | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
      end.
      repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
      clearbody kinst.
      fb_to_I Hrel Hfg.
      assert (Hp: m_isP (Zmod.unsigned kinst) = false).
      { match goal with
        | [Hl: Memory.load_Z _ _ 4 = Some rinst, He: rinst = Zmod.unsigned kinst |- _] =>
            rewrite Hl in Hz; injection Hz as <-; rewrite He, Zmod.of_Z_unsigned in Hnp; exact Hnp
        end. }
      assert (Hk0: krf $0 = $0) by assumption.
      assert (Hv1: krf (evalUniBit (ConstExtract 15 5 12) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 15 20)).
      { rewrite (getReg_krf krf rrf _ Hk0 H9). rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst). reflexivity. }
      assert (Hv2: krf (evalUniBit (ConstExtract 20 5 7) kinst) = getReg rrf (bitSlice (Zmod.unsigned kinst) 20 25)).
      { rewrite (getReg_krf krf rrf _ Hk0 H9). rewrite (unsigned_split2_split1_as_bitSlice' 20 5 7 kinst). reflexivity. }
      red in H5. subst kpc.
      assert (Hjok': jump_ok (decode RV32IM (Zmod.unsigned kinst)) rrf rpc).
      { match goal with
        | [Hl: Memory.load_Z _ _ 4 = Some rinst, He: rinst = Zmod.unsigned kinst |- _] =>
            rewrite Hl in Hz; injection Hz as <-; rewrite He, Zmod.of_Z_unsigned in Hjok; exact Hjok
        end. }
      pose proof (jump_ok_J_false rrf _ _ rpc kinst Hv1 Hv2 Hjok') as HJ.
      rewrite (ev_privIsI_F _ _ _ _ _ _ HI) in H.
      rewrite ev_privIsJ, Hp, HJ in H. cbv beta iota delta [orb] in H.
      cbv iota in H.
      subst kupd. kregmap_red. reflexivity. }
    exists rm2, h, md, t.
    refine (conj HL (conj Hsr' (conj _ Hpost'))).
    exists x3. exact (conj Hunch (conj Hrel Hok)).
  Qed.

  Lemma optype_priv inst : m_isP (Zmod.unsigned inst) = true ->
    (if weq (evalUniBit (Trunc 7 25) inst) $Kami.Ex.IsaRv32.opcode_LOAD then true else false) = false /\
    (if weq (evalUniBit (Trunc 7 25) inst) $Kami.Ex.IsaRv32.opcode_STORE then true else false) = false.
  Proof.
    intros Hp. destruct (m_isP_op _ Hp) as (H3 & H35 & H99). split;
      (refine (eq_trans (isEq_Bit_eqb 7 _ _) _);
       replace (Zmod.unsigned (evalUniBit (Trunc 7 25) inst)) with (bitSlice (Zmod.unsigned inst) 0 7)
         by (symmetry; exact (opcode_unsigned inst));
       first [ (rewrite k_opld; apply Z.eqb_neq; exact H3) | (rewrite k_opst; apply Z.eqb_neq; exact H35) ]).
  Qed.

  Ltac fin_nonpriv e :=
    destruct (m_isP (Zmod.unsigned e)) eqn:Hp; [exfalso | exact Hp];
    destruct (optype_priv e Hp) as [Hld Hst];
    rewrite Hld, Hst in *; cbv iota in *;
    repeat match goal with
           | [HG: (if weq ?a ?b then true else false) = true |- _] =>
               try (vm_compute in HG; discriminate HG); fail
           end.

  Ltac fin_nonpriv2 e :=
    split; [ fin_nonpriv e
           | multimatch goal with
             | HG: _ = true |- _ =>
                 refine (optype_nonjump e _ _ _ _ _ _ _ HG); vm_compute; reflexivity
             end ].

  Lemma fetch_execNm:
    forall km1 t0 m mc kupd cs
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) (mkMetricRiscvMachine m mc) ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists z, Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z /\
                (forall i, decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction i -> nonmem i).
  Proof.
    intros km1 t0 m mc kupd cs Hkinv Hsr Hxa Hstep.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: change (isXAddr4 rpc riscvXAddrs) in Hxa.
    all: (rt; eval_kami_fetch; rt).
    all: kami_cbn_nopriv.
    all: match goal with
    | [Hl: Memory.load_Z _ _ 4 = Some ?r, He: ?r = Zmod.unsigned ?e |- _] =>
        exists r; split; [exact Hl |];
        rewrite He, Zmod.of_Z_unsigned;
        multimatch goal with
        | HG: _ = true |- _ => refine (optype_nonmem e _ _ _ _ _ _ HG); vm_compute; reflexivity
        end
    | [Hl: Memory.load_Z _ _ 4 = Some (Zmod.unsigned ?e) |- _] =>
        exists (Zmod.unsigned e); split; [exact Hl |];
        rewrite Zmod.of_Z_unsigned;
        multimatch goal with
        | HG: _ = true |- _ => refine (optype_nonmem e _ _ _ _ _ _ HG); vm_compute; reflexivity
        end
    end.
  Qed.

  Lemma fetch_execNmZ:
    forall km1 t0 m mc kupd cs
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) (mkMetricRiscvMachine m mc) ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNmZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists z, Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z /\
                (forall i, decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction i -> nonmem i).
  Proof.
    intros km1 t0 m mc kupd cs Hkinv Hsr Hxa Hstep.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: change (isXAddr4 rpc riscvXAddrs) in Hxa.
    all: (rt; eval_kami_fetch; rt).
    all: kami_cbn_nopriv.
    all: match goal with
    | [Hl: Memory.load_Z _ _ 4 = Some ?r, He: ?r = Zmod.unsigned ?e |- _] =>
        exists r; split; [exact Hl |];
        rewrite He, Zmod.of_Z_unsigned;
        multimatch goal with
        | HG: _ = true |- _ => refine (optype_nonmem e _ _ _ _ _ _ HG); vm_compute; reflexivity
        end
    | [Hl: Memory.load_Z _ _ 4 = Some (Zmod.unsigned ?e) |- _] =>
        exists (Zmod.unsigned e); split; [exact Hl |];
        rewrite Zmod.of_Z_unsigned;
        multimatch goal with
        | HG: _ = true |- _ => refine (optype_nonmem e _ _ _ _ _ _ HG); vm_compute; reflexivity
        end
    end.
  Qed.

  (** * A4.2 : chargements et rangements (T-priv)

      Lemmes de décodage des chargements/rangements, passerelle entre la garde PMP du matériel
      ([rv32MemFault]) et celle de la spécification ([mem_gate]), et lemmes de récupération
      ([fetch_execLd] etc.) qui extraient du pas Kami l'instruction lue, son adresse et le résultat
      de la garde. *)

  Definition mem_sz (i: InstructionI) : Z :=
    match i with
    | Lb _ _ _ | Lbu _ _ _ | Sb _ _ _ => 1
    | Lh _ _ _ | Lhu _ _ _ | Sh _ _ _ => 2
    | _ => 4
    end.

  Lemma mem_gate_eq cs md regs i : ~ nonmem i ->
    mem_gate cs md regs i = pmp_okR cs (data_mode cs md) (mem_at i) (regToZ_unsigned (mem_addr regs i)) (mem_sz i).
  Proof. destruct i; first [ (intros H; exfalso; exact (H I)) | reflexivity ]. Qed.

  (** isa-conf2 lot C : le mode des données de la spécification est celui du matériel ([rv32PmpUm]). *)
  Lemma data_mode_hw x3 h md : hw_rel x3 h md ->
    data_mode (of_hw h) md = (if orb (hf9 x3) (andb (hf20 x3) (negb (hf8 x3))) then User else Machine).
  Proof.
    intros (_ & _ & _ & _ & _ & _ & _ & R8 & R9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R20).
    cbv [data_mode of_hw]. cbn [r_mprv r_mpp]. rewrite R9, R20, R8.
    destruct (hf9 x3), (hf20 x3), (hf8 x3); reflexivity.
  Qed.

  Lemma pmp_fault_final_hw h md pc addr cause :
    0 <= cause < 2 ^ 31 ->
    pmp_fault_final md pc addr cause (of_hw h) = of_hw (trap_hw_i h md pc cause addr).
  Proof.
    intros Hc. cbv [pmp_fault_final of_hw trap_hw_i].
    cbn [r_mscratch r_mepc r_mtval r_mtvb r_mtvm r_mcc r_mci r_mie r_mpie r_mpp r_mtie r_msie r_meie r_msip r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3 h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
    change (32 - 1) with 31.
    rewrite (@bitSlice_small_lo width cause 31 Hc ltac:(lia)), (@bitSlice_small_hi width cause 31 32 Hc ltac:(lia) ltac:(lia)).
    reflexivity.
  Qed.
  Definition mk_ld (f3 rd rs1 imm: Z) : InstructionI :=
    match f3 with 0 => Lb rd rs1 imm | 1 => Lh rd rs1 imm | 2 => Lw rd rs1 imm | 4 => Lbu rd rs1 imm | _ => Lhu rd rs1 imm end.
  Definition mk_st (f3 rs1 rs2 imm: Z) : InstructionI :=
    match f3 with 0 => Sb rs1 rs2 imm | 1 => Sh rs1 rs2 imm | _ => Sw rs1 rs2 imm end.

  Lemma decode_ld (w f3: Z) :
    bitSlice w 0 7 = 3 -> bitSlice w 12 15 = f3 -> (f3 = 0 \/ f3 = 1 \/ f3 = 2 \/ f3 = 4 \/ f3 = 5) ->
    decode RV32IM w = IInstruction (mk_ld f3 (bitSlice w 7 12) (bitSlice w 15 20) (signExtend 12 (bitSlice w 20 32))).
  Proof.
    intros Hop Hf3 Hf.
    destruct Hf as [-> | [-> | [-> | [-> | ->]]]];
      cbv beta iota delta [decode];
      rewrite ?Hop, ?Hf3;
      cbv -[bitSlice signExtend Z.lor Z.shiftl]; repeat rewrite ite_same; reflexivity.
  Qed.

  Lemma decode_st (w f3: Z) :
    bitSlice w 0 7 = 35 -> bitSlice w 12 15 = f3 -> (f3 = 0 \/ f3 = 1 \/ f3 = 2) ->
    decode RV32IM w = IInstruction (mk_st f3 (bitSlice w 15 20) (bitSlice w 20 25)
                                      (signExtend 12 (Z.lor (Z.shiftl (bitSlice w 25 32) 5) (bitSlice w 7 12)))).
  Proof.
    intros Hop Hf3 Hf.
    destruct Hf as [-> | [-> | ->]];
      cbv beta iota delta [decode];
      rewrite ?Hop, ?Hf3;
      cbv -[bitSlice signExtend Z.lor Z.shiftl]; repeat rewrite ite_same; reflexivity.
  Qed.

  Lemma decode_ld_bad (w: Z) :
    bitSlice w 0 7 = 3 -> (bitSlice w 12 15 = 3 \/ bitSlice w 12 15 = 6 \/ bitSlice w 12 15 = 7) ->
    exists u, decode RV32IM w = InvalidInstruction u.
  Proof.
    intros Hop Hf.
    destruct Hf as [Hf | [Hf | Hf]];
      cbv beta iota delta [decode]; rewrite ?Hop, ?Hf;
      cbv -[bitSlice signExtend Z.lor Z.shiftl]; repeat rewrite ite_same; eexists; reflexivity.
  Qed.

  Lemma decode_st_bad (w: Z) :
    bitSlice w 0 7 = 35 -> (bitSlice w 12 15 = 3 \/ bitSlice w 12 15 = 4 \/ bitSlice w 12 15 = 5 \/ bitSlice w 12 15 = 6 \/ bitSlice w 12 15 = 7) ->
    exists u, decode RV32IM w = InvalidInstruction u.
  Proof.
    intros Hop Hf.
    destruct Hf as [Hf | [Hf | [Hf | [Hf | Hf]]]];
      cbv beta iota delta [decode]; rewrite ?Hop, ?Hf;
      cbv -[bitSlice signExtend Z.lor Z.shiftl]; repeat rewrite ite_same; eexists; reflexivity.
  Qed.
  Definition mem_decode (w: Z) (i: InstructionI) : Prop :=
    m_pmp_at w = mem_at i /\ m_pmp_szm1 w + 1 = mem_sz i /\
    forall regs: Registers, mem_addr regs i =
      Utility.add (getReg regs (bitSlice w 15 20))
        (ZToReg (if Z.eqb (bitSlice w 0 7) 35
                 then signExtend 12 (Z.lor (Z.shiftl (bitSlice w 25 32) 5) (bitSlice w 7 12))
                 else signExtend 12 (bitSlice w 20 32))).

  Lemma bs_12_14 w : bitSlice w 12 14 = bitSlice w 12 15 mod 4.
  Proof.
    rewrite !bitSlice_alt by lia. change (2 ^ (14 - 12)) with 4. change (2 ^ (15 - 12)) with 8. change (2 ^ 12) with 4096.
    lia.
  Qed.

  Lemma IInstr_inj a b : IInstruction a = IInstruction b -> a = b.
  Proof. intros H. exact (f_equal (fun x => match x with IInstruction y => y | _ => a end) H). Qed.
  Lemma decode_mem_spec w i : ~ nonmem i -> decode RV32IM w = IInstruction i -> mem_decode w i.
  Proof.
    intros Hm H.
    pose proof (bitSlice_range_ex w 12 15 ltac:(split; lia)) as Hr. change (2 ^ (15 - 12)) with 8 in Hr.
    destruct (decode_mem_inv _ _ Hm H) as [Hop | Hop].
    - assert (Hg: (bitSlice w 12 15 = 0 \/ bitSlice w 12 15 = 1 \/ bitSlice w 12 15 = 2 \/ bitSlice w 12 15 = 4 \/ bitSlice w 12 15 = 5) \/
                  (bitSlice w 12 15 = 3 \/ bitSlice w 12 15 = 6 \/ bitSlice w 12 15 = 7)) by lia.
      destruct Hg as [Hf | Hbad]; [| destruct (decode_ld_bad w Hop Hbad) as [u Hu]; rewrite Hu in H; discriminate H].
      rewrite (decode_ld w _ Hop eq_refl Hf) in H. apply IInstr_inj in H; subst i.
      destruct Hf as [E | [E | [E | [E | E]]]];
        cbv [mem_decode mk_ld mem_at mem_sz m_pmp_at m_pmp_szm1 mem_addr];
        rewrite ?Hop, (bs_12_14 w), ?E; cbn;
        repeat split; try reflexivity.
    - assert (Hg: (bitSlice w 12 15 = 0 \/ bitSlice w 12 15 = 1 \/ bitSlice w 12 15 = 2) \/
                  (bitSlice w 12 15 = 3 \/ bitSlice w 12 15 = 4 \/ bitSlice w 12 15 = 5 \/ bitSlice w 12 15 = 6 \/ bitSlice w 12 15 = 7)) by lia.
      destruct Hg as [Hf | Hbad]; [| destruct (decode_st_bad w Hop Hbad) as [u Hu]; rewrite Hu in H; discriminate H].
      rewrite (decode_st w _ Hop eq_refl Hf) in H. apply IInstr_inj in H; subst i.
      destruct Hf as [E | [E | E]];
        cbv [mem_decode mk_st mem_at mem_sz m_pmp_at m_pmp_szm1 mem_addr];
        rewrite ?Hop, (bs_12_14 w), ?E; cbn;
        repeat split; try reflexivity.
  Qed.
  Lemma mem_of_decode w i : (bitSlice w 0 7 = 3 \/ bitSlice w 0 7 = 35) -> decode RV32IM w = IInstruction i -> ~ nonmem i.
  Proof.
    intros Hop0 H.
    pose proof (bitSlice_range_ex w 12 15 ltac:(split; lia)) as Hr. change (2 ^ (15 - 12)) with 8 in Hr.
    destruct Hop0 as [Hop | Hop].
    - assert (Hg: (bitSlice w 12 15 = 0 \/ bitSlice w 12 15 = 1 \/ bitSlice w 12 15 = 2 \/ bitSlice w 12 15 = 4 \/ bitSlice w 12 15 = 5) \/
                  (bitSlice w 12 15 = 3 \/ bitSlice w 12 15 = 6 \/ bitSlice w 12 15 = 7)) by lia.
      destruct Hg as [Hf | Hbad]; [| destruct (decode_ld_bad w Hop Hbad) as [u Hu]; rewrite Hu in H; discriminate H].
      rewrite (decode_ld w _ Hop eq_refl Hf) in H. apply IInstr_inj in H; subst i.
      destruct Hf as [E | [E | [E | [E | E]]]]; rewrite E; cbv [mk_ld nonmem]; exact (fun X => X).
    - assert (Hg: (bitSlice w 12 15 = 0 \/ bitSlice w 12 15 = 1 \/ bitSlice w 12 15 = 2) \/
                  (bitSlice w 12 15 = 3 \/ bitSlice w 12 15 = 4 \/ bitSlice w 12 15 = 5 \/ bitSlice w 12 15 = 6 \/ bitSlice w 12 15 = 7)) by lia.
      destruct Hg as [Hf | Hbad]; [| destruct (decode_st_bad w Hop Hbad) as [u Hu]; rewrite Hu in H; discriminate H].
      rewrite (decode_st w _ Hop eq_refl Hf) in H. apply IInstr_inj in H; subst i.
      destruct Hf as [E | [E | E]]; rewrite E; cbv [mk_st nonmem]; exact (fun X => X).
  Qed.
  Lemma decode_op_mem_cases w : (bitSlice w 0 7 = 3 \/ bitSlice w 0 7 = 35) ->
    (exists i, decode RV32IM w = IInstruction i) \/ (exists u, decode RV32IM w = InvalidInstruction u).
  Proof.
    intros Hop0.
    pose proof (bitSlice_range_ex w 12 15 ltac:(split; lia)) as Hr. change (2 ^ (15 - 12)) with 8 in Hr.
    destruct Hop0 as [Hop | Hop].
    - assert (Hg: (bitSlice w 12 15 = 0 \/ bitSlice w 12 15 = 1 \/ bitSlice w 12 15 = 2 \/ bitSlice w 12 15 = 4 \/ bitSlice w 12 15 = 5) \/
                  (bitSlice w 12 15 = 3 \/ bitSlice w 12 15 = 6 \/ bitSlice w 12 15 = 7)) by lia.
      destruct Hg as [Hf | Hbad]; [left; rewrite (decode_ld w _ Hop eq_refl Hf); eexists; reflexivity | right; exact (decode_ld_bad w Hop Hbad)].
    - assert (Hg: (bitSlice w 12 15 = 0 \/ bitSlice w 12 15 = 1 \/ bitSlice w 12 15 = 2) \/
                  (bitSlice w 12 15 = 3 \/ bitSlice w 12 15 = 4 \/ bitSlice w 12 15 = 5 \/ bitSlice w 12 15 = 6 \/ bitSlice w 12 15 = 7)) by lia.
      destruct Hg as [Hf | Hbad]; [left; rewrite (decode_st w _ Hop eq_refl Hf); eexists; reflexivity | right; exact (decode_st_bad w Hop Hbad)].
  Qed.

  Lemma priv_mem_decode m mc h md z post :
    @hw_ok 32 h ->
    pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = false ->
    (bitSlice (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) 0 7 = 3 \/
     bitSlice (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) 0 7 = 35) ->
    mcomp_sat_priv (run1 RV32IM : M unit) (sPriv (mkMetricRiscvMachine m mc) (of_hw h) md) (fun _ => post) post ->
    exists i, decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction i.
  Proof.
    intros Hok Hf Hl Hnp Hop Hrun.
    pose proof (run1_isXAddr4 RV32IM _ _ _ _ _ _ Hf Hrun) as Hx.
    destruct (decode_op_mem_cases _ Hop) as [Hi | [u Hu]]; [exact Hi |].
    exfalso.
    destruct (nonpriv_cases _ Hnp) as [[i Hd] | [[mm Hd] | [Hd Hw0]]]; try (rewrite Hu in Hd; discriminate Hd).
    assert (Hr: 0 <= Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) < 2 ^ width).
    { pose proof (Zmod.unsigned_range (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) as [R | [R | R]]; [| lia | lia].
      change (2 ^ width) with 4294967296. change (2 ^ (8 * Z.of_nat 4)) with 4294967296 in R. exact R. }
    destruct (run1_priv (Hw := eq_refl) RV32IM m mc h md z (InvalidInstruction (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) post Hok Hr Hf Hx Hl Hd Hrun) as (out & le & Hp & _).
    cbn [psem_ins] in Hp.
    rewrite Hw0 in Hp. discriminate Hp.
  Qed.
  Lemma kaddr_ld (krf: Word.word rv32RfIdx -> word) (rrf: Registers) (kinst: Word.word 32) :
    krf $0 = $0 -> regs_related krf rrf ->
    (evalUniBit (ZeroExtendTrunc 32 nwidth) (krf (evalUniBit (ConstExtract 15 5 12) kinst)) +
     evalUniBit (SignExtendTrunc 12 nwidth) (evalUniBit (TruncLsb 20 12) kinst))%Zmod
    = Utility.add (getReg rrf (bitSlice (Zmod.unsigned kinst) 15 20)) (ZToReg (signExtend 12 (bitSlice (Zmod.unsigned kinst) 20 32))).
  Proof.
    intros Hk0 Hrr.
    rewrite (getReg_krf krf rrf _ Hk0 Hrr).
    cbv [evalUniBit].
    rewrite kami_evalZeroExtendTrunc_32.
    rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst).
    rewrite kami_evalSignExtendTrunc by (cbv; lia).
    rewrite unsigned_split2_as_bitSlice.
    cbv [Utility.add ZToReg MachineWidth_XLEN]. rewrite !Z_of_N_wordToN. change (Z.of_nat 15) with 15. change (Z.of_nat 5) with 5. change (Z.of_nat 20) with 20. change (Z.of_nat 12) with 12. change (15 + 5) with 20. change (20 + 12) with 32. reflexivity.
    Qed.
  Lemma kaddr_st (krf: Word.word rv32RfIdx -> word) (rrf: Registers) (kinst: Word.word 32) :
    krf $0 = $0 -> regs_related krf rrf ->
    (evalUniBit (ZeroExtendTrunc 32 nwidth) (krf (evalUniBit (ConstExtract 15 5 12) kinst)) +
     evalUniBit (SignExtendTrunc nwidth nwidth)
       (evalUniBit (SignExtendTrunc 12 nwidth)
          (combine (evalUniBit (ConstExtract 7 5 20) kinst) (evalUniBit (TruncLsb 25 7) kinst))))%Zmod
    = Utility.add (getReg rrf (bitSlice (Zmod.unsigned kinst) 15 20))
        (ZToReg (signExtend 12 (Z.lor (Z.shiftl (bitSlice (Zmod.unsigned kinst) 25 32) 5) (bitSlice (Zmod.unsigned kinst) 7 12)))).
  Proof.
    intros Hk0 Hrr.
    rewrite (getReg_krf krf rrf _ Hk0 Hrr).
    cbv [evalUniBit].
    rewrite kami_evalZeroExtendTrunc_32.
    change nwidth with 32%nat.
    rewrite kami_evalSignExtendTrunc_32.
    rewrite kami_evalSignExtendTrunc by (cbv; lia).
    rewrite Z_of_N_wordToN_combine.
    rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst).
    rewrite (unsigned_split2_split1_as_bitSlice' 7 5 20 kinst).
    rewrite unsigned_split2_as_bitSlice.
    cbv [Utility.add ZToReg MachineWidth_XLEN]. rewrite !Z_of_N_wordToN.
    change (Z.of_nat 15) with 15. change (Z.of_nat 5) with 5. change (Z.of_nat 7) with 7. change (Z.of_nat 25) with 25.
    change (Z.of_nat 12) with 12. change (15 + 5) with 20. change (7 + 5) with 12. change (25 + 7) with 32. change (Z.of_nat 32) with 32.
    rewrite (Z.lor_comm (bitSlice (Zmod.unsigned kinst) 7 12)). reflexivity.
  Qed.
  Definition ld_addr (regs: Registers) (w: Z) : word :=
    Utility.add (getReg regs (bitSlice w 15 20)) (ZToReg (signExtend 12 (bitSlice w 20 32))).
  Definition st_addr (regs: Registers) (w: Z) : word :=
    Utility.add (getReg regs (bitSlice w 15 20))
      (ZToReg (signExtend 12 (Z.lor (Z.shiftl (bitSlice w 25 32) 5) (bitSlice w 7 12)))).

  Lemma kaddr_ld' (krf: Word.word rv32RfIdx -> word) (rrf: Registers) (kinst: Word.word 32) :
    krf $0 = $0 -> regs_related krf rrf ->
    (evalUniBit (ZeroExtendTrunc 32 nwidth) (krf (evalUniBit (ConstExtract 15 5 12) kinst)) +
     evalUniBit (SignExtendTrunc 12 nwidth) (evalUniBit (TruncLsb 20 12) kinst))%Zmod
    = ld_addr rrf (Zmod.unsigned kinst).
  Proof. exact (kaddr_ld krf rrf kinst). Qed.

  Lemma kaddr_st' (krf: Word.word rv32RfIdx -> word) (rrf: Registers) (kinst: Word.word 32) :
    krf $0 = $0 -> regs_related krf rrf ->
    (evalUniBit (ZeroExtendTrunc 32 nwidth) (krf (evalUniBit (ConstExtract 15 5 12) kinst)) +
     evalUniBit (SignExtendTrunc nwidth nwidth)
       (evalUniBit (SignExtendTrunc 12 nwidth)
          (combine (evalUniBit (ConstExtract 7 5 20) kinst) (evalUniBit (TruncLsb 25 7) kinst))))%Zmod
    = st_addr rrf (Zmod.unsigned kinst).
  Proof. exact (kaddr_st krf rrf kinst). Qed.

  Lemma optype_op_ld {n} (e: Word.word 32) (opLd opSt opNm c: Word.word n) :
    (if weq opSt c then true else false) = false ->
    (if weq opNm c then true else false) = false ->
    (if weq (if (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_LOAD then true else false)
             then opLd
             else if (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_STORE then true else false)
                  then opSt else opNm) c then true else false) = true ->
    bitSlice (Zmod.unsigned e) 0 7 = 3.
  Proof.
    intros Hs Hn H.
    destruct (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_LOAD then true else false) eqn:E1.
    - pose proof (eq_trans (eq_sym (isEq_Bit_eqb 7 _ _)) E1) as F1. apply Z.eqb_eq in F1.
      rewrite opcode_unsigned, k_opld in F1. exact F1.
    - destruct (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_STORE then true else false) eqn:E2;
        [rewrite Hs in H | rewrite Hn in H]; discriminate H.
  Qed.

  Lemma optype_op_st {n} (e: Word.word 32) (opLd opSt opNm c: Word.word n) :
    (if weq opLd c then true else false) = false ->
    (if weq opNm c then true else false) = false ->
    (if weq (if (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_LOAD then true else false)
             then opLd
             else if (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_STORE then true else false)
                  then opSt else opNm) c then true else false) = true ->
    bitSlice (Zmod.unsigned e) 0 7 = 35.
  Proof.
    intros Hl Hn H.
    destruct (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_LOAD then true else false) eqn:E1;
      [rewrite Hl in H; discriminate H |].
    destruct (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_STORE then true else false) eqn:E2;
      [| rewrite Hn in H; discriminate H].
    pose proof (eq_trans (eq_sym (isEq_Bit_eqb 7 _ _)) E2) as F2. apply Z.eqb_eq in F2.
    rewrite opcode_unsigned, k_opst in F2. exact F2.
  Qed.
  Lemma hw_mem_gate x3 h md (a w: Word.word 32) i regs :
    hw_rel x3 h md -> ~ nonmem i -> mem_decode (Zmod.unsigned w) i ->
    Zmod.unsigned a = regToZ_unsigned (mem_addr regs i) ->
    evalExpr (rv32MemFaultD nwidth type x3 a w) = negb (mem_gate (of_hw h) md regs i).
  Proof.
    intros Hrel Hm (Hat & Hsz & _) Ha.
    rewrite ev_memFaultD, (mem_gate_eq _ _ _ _ Hm), <- (data_mode_hw x3 h md Hrel).
    generalize (data_mode (of_hw h) md); intros dm.
    destruct Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    cbv [pmp_okR of_hw]. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3].
    rewrite R14, R15, R16, R17, R18.
    rewrite Hat, Hsz, Ha. reflexivity.
  Qed.
  Lemma mem_addr_ld w i regs : mem_decode w i -> bitSlice w 0 7 = 3 -> mem_addr regs i = ld_addr regs w.
  Proof. intros (_ & _ & H) Hop. rewrite (H regs), Hop. reflexivity. Qed.

  Lemma mem_addr_st w i regs : mem_decode w i -> bitSlice w 0 7 = 35 -> mem_addr regs i = st_addr regs w.
  Proof. intros (_ & _ & H) Hop. rewrite (H regs), Hop. reflexivity. Qed.

  (** Le garde du matériel entraîne celle de la spécification (accès permis). *)
  Lemma hw_gate_ok x3 h md (a w: Word.word 32) i regs :
    hw_rel x3 h md -> ~ nonmem i -> mem_decode (Zmod.unsigned w) i ->
    Zmod.unsigned a = regToZ_unsigned (mem_addr regs i) ->
    evalExpr (rv32MemFaultD nwidth type x3 a w) = false -> mem_gate (of_hw h) md regs i = true.
  Proof.
    intros Hrel Hm Hdm Ha Hmf. rewrite (hw_mem_gate x3 h md a w i regs Hrel Hm Hdm Ha) in Hmf.
    destruct (mem_gate (of_hw h) md regs i); [reflexivity | discriminate Hmf].
  Qed.

  Lemma hw_gate_fault x3 h md (a w: Word.word 32) i regs :
    hw_rel x3 h md -> ~ nonmem i -> mem_decode (Zmod.unsigned w) i ->
    Zmod.unsigned a = regToZ_unsigned (mem_addr regs i) ->
    evalExpr (rv32MemFaultD nwidth type x3 a w) = true -> mem_gate (of_hw h) md regs i = false.
  Proof.
    intros Hrel Hm Hdm Ha Hmf. rewrite (hw_mem_gate x3 h md a w i regs Hrel Hm Hdm Ha) in Hmf.
    destruct (mem_gate (of_hw h) md regs i); [discriminate Hmf | reflexivity].
  Qed.
  Lemma misp_of_op (w: Z) : (bitSlice w 0 7 = 3 \/ bitSlice w 0 7 = 35) -> m_isP w = false.
  Proof.
    intros Hop. destruct (m_isP w) eqn:Hp; [| reflexivity]. exfalso.
    destruct (m_isP_op _ Hp) as (H3 & H35 & _). destruct Hop as [Hop | Hop]; [exact (H3 Hop) | exact (H35 Hop)].
  Qed.

  Lemma memFault_nofault_D x3 (pc a w: Word.word 32) :
    negb (evalExpr (rv32MemFault nwidth type x3 pc a w)) = true ->
    negb (evalExpr (rv32MemFaultD nwidth type x3 a w)) = true.
  Proof.
    rewrite ev_memFault. destruct (evalExpr (rv32FetchBad nwidth type x3 pc)), (evalExpr (rv32MemFaultD nwidth type x3 a w)); cbn; auto.
  Qed.

  Lemma memFault_D_true x3 (pc a w: Word.word 32) :
    evalExpr (rv32MemFault nwidth type x3 pc a w) = true ->
    evalExpr (rv32FetchBad nwidth type x3 pc) = false ->
    evalExpr (rv32MemFaultD nwidth type x3 a w) = true.
  Proof.
    rewrite ev_memFault. intros H Hb. rewrite Hb in H. exact H.
  Qed.

  Ltac kfin_ld5 e :=
    let Hop := fresh "Hop" in
    assert (Hop: bitSlice (Zmod.unsigned e) 0 7 = 3)
      by (multimatch goal with HG: _ = true |- _ => refine (optype_op_ld e _ _ _ _ _ _ HG); vm_compute; reflexivity end);
    refine (conj (misp_of_op _ (or_introl Hop)) (conj Hop _));
    match goal with
    | [Hmf: negb (evalExpr (rv32MemFault _ _ _ _ _ _)) = true, Hrr: regs_related ?krf ?rrf |- _] =>
        let Hk0 := fresh "Hk0" in
        assert (Hk0: krf $0 = $0) by assumption;
        apply memFault_nofault_D in Hmf;
        rewrite (kaddr_ld' krf rrf e Hk0 Hrr) in Hmf;
        apply Bool.negb_true_iff in Hmf; exact Hmf
    end.

  Lemma fetch_execLd:
    forall km1 t0 m mc kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) (mkMetricRiscvMachine m mc) ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLd"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists z (w: Word.word 32),
        Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z /\
        Zmod.unsigned w = Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) /\
        m_isP (Zmod.unsigned w) = false /\ bitSlice (Zmod.unsigned w) 0 7 = 3 /\
        evalExpr (rv32MemFaultD nwidth type x3 (ld_addr m.(RiscvMachine.getRegs) (Zmod.unsigned w)) w) = false.
  Proof.
    intros km1 t0 m mc kupd cs x3 Hkinv Hsr Hpriv Hxa Hstep.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: change (isXAddr4 rpc riscvXAddrs) in Hxa.
    all: (rt; eval_kami_fetch; rt).
    all: kami_cbn_nopriv.
    all: match goal with
    | [Hl: Memory.load_Z _ _ 4 = Some ?r, He: ?r = Zmod.unsigned ?e |- _] =>
        exists r, e; split; [exact Hl |]; split; [rewrite He, Zmod.of_Z_unsigned; reflexivity |]; kfin_ld5 e
    | [Hl: Memory.load_Z _ _ 4 = Some (Zmod.unsigned ?e) |- _] =>
        exists (Zmod.unsigned e), e; split; [exact Hl |]; split; [rewrite Zmod.of_Z_unsigned; reflexivity |]; kfin_ld5 e
    end.
  Qed.

  Lemma fetch_execLdZ:
    forall km1 t0 m mc kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) (mkMetricRiscvMachine m mc) ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLdZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists z (w: Word.word 32),
        Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z /\
        Zmod.unsigned w = Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) /\
        m_isP (Zmod.unsigned w) = false /\ bitSlice (Zmod.unsigned w) 0 7 = 3 /\
        evalExpr (rv32MemFaultD nwidth type x3 (ld_addr m.(RiscvMachine.getRegs) (Zmod.unsigned w)) w) = false.
  Proof.
    intros km1 t0 m mc kupd cs x3 Hkinv Hsr Hpriv Hxa Hstep.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: change (isXAddr4 rpc riscvXAddrs) in Hxa.
    all: (rt; eval_kami_fetch; rt).
    all: kami_cbn_nopriv.
    all: match goal with
    | [Hl: Memory.load_Z _ _ 4 = Some ?r, He: ?r = Zmod.unsigned ?e |- _] =>
        exists r, e; split; [exact Hl |]; split; [rewrite He, Zmod.of_Z_unsigned; reflexivity |]; kfin_ld5 e
    | [Hl: Memory.load_Z _ _ 4 = Some (Zmod.unsigned ?e) |- _] =>
        exists (Zmod.unsigned e), e; split; [exact Hl |]; split; [rewrite Zmod.of_Z_unsigned; reflexivity |]; kfin_ld5 e
    end.
  Qed.

  Ltac kfin_st5 e :=
    let Hop := fresh "Hop" in
    assert (Hop: bitSlice (Zmod.unsigned e) 0 7 = 35)
      by (multimatch goal with HG: _ = true |- _ => refine (optype_op_st e _ _ _ _ _ _ HG); vm_compute; reflexivity end);
    refine (conj (misp_of_op _ (or_intror Hop)) (conj Hop _));
    match goal with
    | [Hmf: negb (evalExpr (rv32MemFault _ _ _ _ _ _)) = true, Hrr: regs_related ?krf ?rrf |- _] =>
        let Hk0 := fresh "Hk0" in
        assert (Hk0: krf $0 = $0) by assumption;
        apply memFault_nofault_D in Hmf;
        rewrite (kaddr_st' krf rrf e Hk0 Hrr) in Hmf;
        apply Bool.negb_true_iff in Hmf; exact Hmf
    end.

  Lemma fetch_execSt:
    forall km1 t0 m mc kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) (mkMetricRiscvMachine m mc) ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execSt"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists z (w: Word.word 32),
        Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z /\
        Zmod.unsigned w = Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) /\
        m_isP (Zmod.unsigned w) = false /\ bitSlice (Zmod.unsigned w) 0 7 = 35 /\
        evalExpr (rv32MemFaultD nwidth type x3 (st_addr m.(RiscvMachine.getRegs) (Zmod.unsigned w)) w) = false.
  Proof.
    intros km1 t0 m mc kupd cs x3 Hkinv Hsr Hpriv Hxa Hstep.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: change (isXAddr4 rpc riscvXAddrs) in Hxa.
    all: (rt; eval_kami_fetch; rt).
    all: kami_cbn_nopriv.
    all: match goal with
    | [Hl: Memory.load_Z _ _ 4 = Some ?r, He: ?r = Zmod.unsigned ?e |- _] =>
        exists r, e; split; [exact Hl |]; split; [rewrite He, Zmod.of_Z_unsigned; reflexivity |]; kfin_st5 e
    | [Hl: Memory.load_Z _ _ 4 = Some (Zmod.unsigned ?e) |- _] =>
        exists (Zmod.unsigned e), e; split; [exact Hl |]; split; [rewrite Zmod.of_Z_unsigned; reflexivity |]; kfin_st5 e
    end.
  Qed.

  Ltac kfin_ldF e :=
    let Hop := fresh "Hop" in
    assert (Hop: bitSlice (Zmod.unsigned e) 0 7 = 3)
      by (multimatch goal with HG: _ = true |- _ => refine (optype_op_ld e _ _ _ _ _ _ HG); vm_compute; reflexivity end);
    refine (conj (misp_of_op _ (or_introl Hop)) (conj Hop _));
    match goal with
    | [Hmf: evalExpr (rv32MemFault _ _ ?x ?kp _ _) = true, Hrr: regs_related ?krf ?rrf |- _] =>
        let Hk0 := fresh "Hk0" in
        let Hfb := fresh "Hfb" in
        assert (Hk0: krf $0 = $0) by assumption;
        intro Hfb;
        first [ apply (memFault_D_true _ _ _ _ Hmf) in Hfb
              | (match goal with
                 | [Hpc: pc_related ?kp0 ?rp0 |- _] =>
                     assert (Hpe: kp0 = rp0) by exact Hpc; rewrite <- Hpe in Hfb;
                     apply (memFault_D_true _ _ _ _ Hmf) in Hfb
                 end) ];
        rewrite (kaddr_ld' krf rrf e Hk0 Hrr) in Hfb; exact Hfb
    end.

  Ltac kfin_stF e :=
    let Hop := fresh "Hop" in
    assert (Hop: bitSlice (Zmod.unsigned e) 0 7 = 35)
      by (multimatch goal with HG: _ = true |- _ => refine (optype_op_st e _ _ _ _ _ _ HG); vm_compute; reflexivity end);
    refine (conj (misp_of_op _ (or_intror Hop)) (conj Hop _));
    match goal with
    | [Hmf: evalExpr (rv32MemFault _ _ ?x ?kp _ _) = true, Hrr: regs_related ?krf ?rrf |- _] =>
        let Hk0 := fresh "Hk0" in
        let Hfb := fresh "Hfb" in
        assert (Hk0: krf $0 = $0) by assumption;
        intro Hfb;
        first [ apply (memFault_D_true _ _ _ _ Hmf) in Hfb
              | (match goal with
                 | [Hpc: pc_related ?kp0 ?rp0 |- _] =>
                     assert (Hpe: kp0 = rp0) by exact Hpc; rewrite <- Hpe in Hfb;
                     apply (memFault_D_true _ _ _ _ Hmf) in Hfb
                 end) ];
        rewrite (kaddr_st' krf rrf e Hk0 Hrr) in Hfb; exact Hfb
    end.

  Lemma fetch_execLdF:
    forall km1 t0 m mc kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) (mkMetricRiscvMachine m mc) ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLdF"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists z (w: Word.word 32),
        Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z /\
        Zmod.unsigned w = Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) /\
        m_isP (Zmod.unsigned w) = false /\ bitSlice (Zmod.unsigned w) 0 7 = 3 /\
        (evalExpr (rv32FetchBad nwidth type x3 m.(RiscvMachine.getPc)) = false ->
         evalExpr (rv32MemFaultD nwidth type x3 (ld_addr m.(RiscvMachine.getRegs) (Zmod.unsigned w)) w) = true).
  Proof.
    intros km1 t0 m mc kupd cs x3 Hkinv Hsr Hpriv Hxa Hstep.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: change (isXAddr4 rpc riscvXAddrs) in Hxa.
    all: (rt; eval_kami_fetch; rt).
    all: kami_cbn_nopriv.
    all: match goal with
    | [Hl: Memory.load_Z _ _ 4 = Some ?r, He: ?r = Zmod.unsigned ?e |- _] =>
        exists r, e; split; [exact Hl |]; split; [rewrite He, Zmod.of_Z_unsigned; reflexivity |]; kfin_ldF e
    | [Hl: Memory.load_Z _ _ 4 = Some (Zmod.unsigned ?e) |- _] =>
        exists (Zmod.unsigned e), e; split; [exact Hl |]; split; [rewrite Zmod.of_Z_unsigned; reflexivity |]; kfin_ldF e
    end.
  Qed.

  Lemma fetch_execStF:
    forall km1 t0 m mc kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) (mkMetricRiscvMachine m mc) ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execStF"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists z (w: Word.word 32),
        Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z /\
        Zmod.unsigned w = Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) /\
        m_isP (Zmod.unsigned w) = false /\ bitSlice (Zmod.unsigned w) 0 7 = 35 /\
        (evalExpr (rv32FetchBad nwidth type x3 m.(RiscvMachine.getPc)) = false ->
         evalExpr (rv32MemFaultD nwidth type x3 (st_addr m.(RiscvMachine.getRegs) (Zmod.unsigned w)) w) = true).
  Proof.
    intros km1 t0 m mc kupd cs x3 Hkinv Hsr Hpriv Hxa Hstep.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    all: block_subst kupd.
    all: red_regmap.
    all: red_trivial_conds.
    all: cleanup_trivial.
    all: unblock_subst kupd.
    all: change (isXAddr4 rpc riscvXAddrs) in Hxa.
    all: (rt; eval_kami_fetch; rt).
    all: kami_cbn_nopriv.
    all: match goal with
    | [Hl: Memory.load_Z _ _ 4 = Some ?r, He: ?r = Zmod.unsigned ?e |- _] =>
        exists r, e; split; [exact Hl |]; split; [rewrite He, Zmod.of_Z_unsigned; reflexivity |]; kfin_stF e
    | [Hl: Memory.load_Z _ _ 4 = Some (Zmod.unsigned ?e) |- _] =>
        exists (Zmod.unsigned e), e; split; [exact Hl |]; split; [rewrite Zmod.of_Z_unsigned; reflexivity |]; kfin_stF e
    end.
  Qed.

  Lemma mem_base_gen m mc h md z (w: Word.word 32) post x3 (a: word) opc :
    hw_rel x3 h md -> @hw_ok 32 h ->
    pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    Zmod.unsigned w = Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) ->
    m_isP (Zmod.unsigned w) = false ->
    (opc = 3 \/ opc = 35) -> bitSlice (Zmod.unsigned w) 0 7 = opc ->
    (forall i, mem_decode (Zmod.unsigned w) i -> mem_addr m.(RiscvMachine.getRegs) i = a) ->
    evalExpr (rv32MemFaultD nwidth type x3 a w) = false ->
    mcomp_sat_priv (run1 iset : M unit) (sPriv (mkMetricRiscvMachine m mc) (of_hw h) md) (fun _ => post) post ->
    free.interp interp_action (run1 iset : M unit) (mkMetricRiscvMachine m mc)
                (fun r b' => post (mkMPrivMachine b' (of_hw h) md)).
  Proof.
    intros Hrel Hok Hfg Hz Hw Hnp Hopc Hop Haddr Hmf Hrun.
    assert (Hop2: bitSlice (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) 0 7 = 3 \/
                  bitSlice (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) 0 7 = 35)
      by (rewrite <- Hw; rewrite Hop; exact Hopc).
    assert (Hnp2: m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = false) by (rewrite <- Hw; exact Hnp).
    destruct (priv_mem_decode m mc h md z post Hok Hfg Hz Hnp2 Hop2 Hrun) as (i & Hd).
    assert (Hd2: decode RV32IM (Zmod.unsigned w) = IInstruction i) by (rewrite Hw; exact Hd).
    assert (Hopw: bitSlice (Zmod.unsigned w) 0 7 = 3 \/ bitSlice (Zmod.unsigned w) 0 7 = 35) by (rewrite Hop; exact Hopc).
    pose proof (mem_of_decode _ _ Hopw Hd2) as Hm.
    pose proof (decode_mem_spec _ _ Hm Hd2) as Hdm.
    assert (Hg: mem_gate (of_hw h) md m.(RiscvMachine.getRegs) i = true).
    { refine (hw_gate_ok x3 h md a w i m.(RiscvMachine.getRegs) Hrel Hm Hdm _ Hmf).
      rewrite (Haddr i Hdm). reflexivity. }
    exact (run1_mem_transfer iset m mc (of_hw h) md z i _ _ Hm Hg Hz Hd Hfg Hrun).
  Qed.

  Lemma hw_ok_trap_g h md (pc: Word.word 32) cause info :
    @hw_ok 32 h -> (md = User \/ md = Machine) -> 0 <= cause < 4294967296 ->
    0 <= info < 4294967296 ->
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) cause info).
  Proof.
    intros (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 & O19 & O20) Hmd Hc Hinfo.
    pose proof (Zmod.unsigned_range pc) as [Hr | [Hr | Hr]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hr.
    destruct (land_mask_bounds _ Hr) as [Hl1 Hl2].
    cbv [hw_ok trap_hw_i u32]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
    change (2 ^ Z.of_nat 32) with 4294967296 in *. change (2 ^ 32) with 4294967296 in *.
    refine (conj O1 (conj O2 (conj Hl1 (conj Hl2 (conj _ (conj _ (conj _ (conj _ (conj _ (conj O10 (conj O11 (conj O12 (conj O13 (conj O14 (conj O15 (conj O16 (conj O17 (conj O18 (conj O19 O20))))))))))))))))))).
    - lia.
    - lia.
    - left. reflexivity.
    - exact O7.
    - destruct Hmd as [E | E]; subst; cbn [encodePrivMode]; auto.
  Qed.

  (** A4.2 : faute d'accès PMP côté matériel (règles [execLdF]/[execStF]) : un trap de cause 5
      (chargement) ou 7 (rangement), [mtval] = l'adresse, pc ← base de [mtvec]. *)
  Definition pmp_hw_cause (inst: Z) : Z := if Z.eqb (bitSlice inst 0 7) 35 then 7 else 5.

  Lemma fn_mepc x3 pc addr (inst: Word.word 32) :
    Zmod.unsigned (hf3 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) = Z.land (Zmod.unsigned pc) (-4).
  Proof.
    change (hf3 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst)))
      with (evalBinBit (Band 32) (evalUniBit (ZeroExtendTrunc nwidth 32) pc) (evalUniBit (Inv 32) (evalConstT (k := Bit 32) $3))).
    cbv [evalBinBit evalUniBit]. change nwidth with 32%nat.
    rewrite kami_evalZeroExtendTrunc_32.
    change (Zmod.unsigned (Zmod.and pc (Zmod.not (evalConstT (k := Bit 32) $3))) = Z.land (Zmod.unsigned pc) (-4)).
    rewrite unsigned_and_mask. reflexivity.
  Qed.

  Lemma fn_mtval x3 pc addr (inst: Word.word 32) :
    evalExpr (rv32FetchBad nwidth type x3 pc) = false ->
    Zmod.unsigned (hf5 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) = Zmod.unsigned addr.
  Proof.
    intros Hb.
    change (hf5 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst)))
      with (if evalExpr (rv32FetchBad nwidth type x3 pc) then evalUniBit (ZeroExtendTrunc nwidth 32) pc
            else evalUniBit (ZeroExtendTrunc nwidth 32) addr).
    rewrite Hb. cbv [evalUniBit]. change nwidth with 32%nat. rewrite kami_evalZeroExtendTrunc_32. reflexivity.
  Qed.

  Lemma fn_mtval_bad x3 pc addr (inst: Word.word 32) :
    evalExpr (rv32FetchBad nwidth type x3 pc) = true ->
    Zmod.unsigned (hf5 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) = Zmod.unsigned pc.
  Proof.
    intros Hb.
    change (hf5 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst)))
      with (if evalExpr (rv32FetchBad nwidth type x3 pc) then evalUniBit (ZeroExtendTrunc nwidth 32) pc
            else evalUniBit (ZeroExtendTrunc nwidth 32) addr).
    rewrite Hb. cbv [evalUniBit]. change nwidth with 32%nat. rewrite kami_evalZeroExtendTrunc_32. reflexivity.
  Qed.

  Lemma fn_mcause x3 pc addr (inst: Word.word 32) :
    evalExpr (rv32FetchBad nwidth type x3 pc) = false ->
    Zmod.unsigned (hf4 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) = pmp_hw_cause (Zmod.unsigned inst).
  Proof.
    intros Hb.
    change (hf4 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst)))
      with (if evalExpr (rv32FetchBad nwidth type x3 pc) then evalConstT (k := Bit 32) $1
            else if evalExpr (rv32PmpIsSt type (Var type (SyntaxKind (Data rv32InstBytes)) inst)) then evalConstT (k := Bit 32) $7 else evalConstT (k := Bit 32) $5).
    rewrite Hb.
    cbv [pmp_hw_cause rv32PmpIsSt]. cbn [evalExpr]. cbv [evalUniBit evalBinBit evalUniBool].
    rewrite isEq_Bit_eqb, opcode_unsigned, k_opst.
    destruct (bitSlice (Zmod.unsigned inst) 0 7 =? 35); vm_compute; reflexivity.
  Qed.

  Lemma fn_mcause_bad x3 pc addr (inst: Word.word 32) :
    evalExpr (rv32FetchBad nwidth type x3 pc) = true ->
    Zmod.unsigned (hf4 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) = 1.
  Proof.
    intros Hb.
    change (hf4 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst)))
      with (if evalExpr (rv32FetchBad nwidth type x3 pc) then evalConstT (k := Bit 32) $1
            else if evalExpr (rv32PmpIsSt type (Var type (SyntaxKind (Data rv32InstBytes)) inst)) then evalConstT (k := Bit 32) $7 else evalConstT (k := Bit 32) $5).
    rewrite Hb. vm_compute. reflexivity.
  Qed.

  (** Trap générique côté matériel pour [rv32FaultNext] : cause et info quelconques pourvu que les champs
      [mcause] et [mtval] du matériel les portent. *)
  Lemma hw_fault_gen x3 h md (pc addr inst: Word.word 32) cause info :
    hw_rel x3 h md -> @hw_ok 32 h ->
    0 <= cause < 4294967296 -> 0 <= info < 4294967296 ->
    Zmod.unsigned (hf4 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) = cause ->
    Zmod.unsigned (hf5 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) = info ->
    evalExpr (rv32FaultNpc nwidth type x3) = trap_target h /\
    hw_rel (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))
           (trap_hw_i h md (Zmod.unsigned pc) cause info) Machine /\
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) cause info).
  Proof.
    intros Hrel Hok Hc Hib Hcause Hinfo.
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    assert (Hmd: md = User \/ md = Machine) by (rewrite R9; destruct (hf9 x3); auto).
    refine (conj _ (conj _ (hw_ok_trap_g h md pc _ _ Hok Hmd Hc Hib))).
    - change (evalExpr (rv32FaultNpc nwidth type x3))
        with (evalUniBit (ZeroExtendTrunc 32 nwidth) (evalBinBit (Band 32) (hf2 x3) (evalUniBit (Inv 32) (evalConstT (k := Bit 32) $3)))).
      cbv [evalUniBit evalBinBit]. change nwidth with 32%nat. rewrite kami_evalZeroExtendTrunc_32.
      apply Zmod.unsigned_inj.
      change (Zmod.unsigned (Zmod.and (hf2 x3) (Zmod.not (evalConstT (k := Bit 32) $3))) = Zmod.unsigned (trap_target h)).
      rewrite unsigned_and_mask.
      replace (trap_target h) with (trap_target (mkHW 0 (h_mtvec h) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) by reflexivity.
      rewrite trap_target_unsigned, R2; [reflexivity|].
      pose proof (Zmod.unsigned_range (hf2 x3)) as [Hr | [Hr | Hr]]; [|lia|lia].
      rewrite R2 in Hr. change (2 ^ Z.of_nat 32) with 4294967296 in Hr. change (2 ^ 32) with 4294967296. exact Hr.
    - cbv [hw_rel]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3 trap_hw_i].
      change (hf1 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf1 x3).
      change (hf2 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf2 x3).
      change (hf8 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (negb (hf9 x3)).
      change (hf10 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf10 x3).
      change (hf11 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf11 x3).
      change (hf12 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf12 x3).
      change (hf13 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf13 x3).
      change (hf14 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf14 x3).
      change (hf15 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf15 x3).
      change (hf16 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf16 x3).
      change (hf17 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf17 x3).
      change (hf18 (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))) with (hf18 x3).
      refine (conj R1 (conj R2 (conj (fn_mepc x3 pc addr inst) (conj Hcause (conj Hinfo
              (conj _ (conj _ (conj _ (conj _ (conj R10 (conj R11 (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 R20))))))))))))))))))).
      + reflexivity.
      + exact R6.
      + rewrite R9. destruct (hf9 x3); reflexivity.
      + reflexivity.
  Qed.

  Lemma hw_pmp_fault x3 h md (pc addr inst: Word.word 32) :
    hw_rel x3 h md -> @hw_ok 32 h ->
    evalExpr (rv32FetchBad nwidth type x3 pc) = false ->
    evalExpr (rv32FaultNpc nwidth type x3) = trap_target h /\
    hw_rel (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))
           (trap_hw_i h md (Zmod.unsigned pc) (pmp_hw_cause (Zmod.unsigned inst)) (Zmod.unsigned addr)) Machine /\
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) (pmp_hw_cause (Zmod.unsigned inst)) (Zmod.unsigned addr)).
  Proof.
    intros Hrel Hok Hb.
    assert (Hc: 0 <= pmp_hw_cause (Zmod.unsigned inst) < 4294967296)
      by (cbv [pmp_hw_cause]; destruct (_ =? 35); lia).
    assert (Hib: 0 <= Zmod.unsigned addr < 4294967296).
    { pose proof (Zmod.unsigned_range addr) as [Hr | [Hr | Hr]]; [|lia|lia].
      change (2 ^ Z.of_nat 32) with 4294967296 in Hr. exact Hr. }
    exact (hw_fault_gen x3 h md pc addr inst _ _ Hrel Hok Hc Hib (fn_mcause x3 pc addr inst Hb) (fn_mtval x3 pc addr inst Hb)).
  Qed.

  (** C4b : faute de fetch côté matériel : trap de cause 1, [mtval] = pc. *)
  Lemma hw_fetch_fault x3 h md (pc addr inst: Word.word 32) :
    hw_rel x3 h md -> @hw_ok 32 h ->
    evalExpr (rv32FetchBad nwidth type x3 pc) = true ->
    evalExpr (rv32FaultNpc nwidth type x3) = trap_target h /\
    hw_rel (evalExpr (rv32FaultNext nwidth type x3 pc addr inst))
           (trap_hw_i h md (Zmod.unsigned pc) 1 (Zmod.unsigned pc)) Machine /\
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) 1 (Zmod.unsigned pc)).
  Proof.
    intros Hrel Hok Hb.
    assert (Hib: 0 <= Zmod.unsigned pc < 4294967296).
    { pose proof (Zmod.unsigned_range pc) as [Hr | [Hr | Hr]]; [|lia|lia].
      change (2 ^ Z.of_nat 32) with 4294967296 in Hr. exact Hr. }
    exact (hw_fault_gen x3 h md pc addr inst 1 _ Hrel Hok ltac:(lia) Hib (fn_mcause_bad x3 pc addr inst Hb) (fn_mtval_bad x3 pc addr inst Hb)).
  Qed.

  Lemma trap_target_aligned h : @hw_ok 32 h -> regToZ_unsigned (trap_target h) mod 4 = 0.
  Proof.
    intros (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 & O19 & O20).
    cbv [u32] in O2. change (2 ^ width) with 4294967296 in O2. change (2 ^ 32) with 4294967296 in O2.
    cbv [trap_target].
    rewrite (regToZ_ZToReg_small).
    - apply Z.mod_mul. lia.
    - change (2 ^ width) with 4294967296. change (2 ^ Z.of_nat nwidth) with 4294967296.
      rewrite Z.shiftl_div_pow2 by lia. change (2 ^ - -2) with 4.
      pose proof (Z.mul_div_le (h_mtvec h) 4 ltac:(lia)).
      pose proof (Z.div_pos (h_mtvec h) 4 ltac:(lia) ltac:(lia)).
      lia.
  Qed.

  Lemma pmp_cause_hw w i : mem_decode w i -> pmp_cause (mem_at i) = pmp_hw_cause w.
  Proof.
    intros (Hat & _ & _). rewrite <- Hat. cbv [m_pmp_at pmp_hw_cause pmp_cause].
    destruct (bitSlice w 0 7 =? 35); reflexivity.
  Qed.

  Lemma mem_fault_gen m mc h md z (w: Word.word 32) post x3 (a: word) opc :
    hw_rel x3 h md -> @hw_ok 32 h ->
    pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    Zmod.unsigned w = Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) ->
    m_isP (Zmod.unsigned w) = false ->
    (opc = 3 \/ opc = 35) -> bitSlice (Zmod.unsigned w) 0 7 = opc ->
    (forall i, mem_decode (Zmod.unsigned w) i -> mem_addr m.(RiscvMachine.getRegs) i = a) ->
    evalExpr (rv32MemFaultD nwidth type x3 a w) = true ->
    mcomp_sat_priv (run1 iset : M unit) (sPriv (mkMetricRiscvMachine m mc) (of_hw h) md) (fun _ => post) post ->
    exists mach' mc', same_but_trace mach' m /\
      post (mkMPrivMachine
              (mkMetricRiscvMachine
                 (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg ((of_hw h).(r_mtvb) * 4)) mach')) mc')
              (of_hw (trap_hw_i h md (regToZ_unsigned m.(RiscvMachine.getPc)) (pmp_hw_cause (Zmod.unsigned w)) (Zmod.unsigned a)))
              Machine).
  Proof.
    intros Hrel Hok Hfg Hz Hw Hnp Hopc Hop Haddr Hmf Hrun.
    assert (Hop2: bitSlice (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) 0 7 = 3 \/
                  bitSlice (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) 0 7 = 35)
      by (rewrite <- Hw; rewrite Hop; exact Hopc).
    assert (Hnp2: m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = false) by (rewrite <- Hw; exact Hnp).
    destruct (priv_mem_decode m mc h md z post Hok Hfg Hz Hnp2 Hop2 Hrun) as (i & Hd).
    assert (Hd2: decode RV32IM (Zmod.unsigned w) = IInstruction i) by (rewrite Hw; exact Hd).
    assert (Hopw: bitSlice (Zmod.unsigned w) 0 7 = 3 \/ bitSlice (Zmod.unsigned w) 0 7 = 35) by (rewrite Hop; exact Hopc).
    pose proof (mem_of_decode _ _ Hopw Hd2) as Hm.
    pose proof (decode_mem_spec _ _ Hm Hd2) as Hdm.
    assert (Haddr2: Zmod.unsigned a = regToZ_unsigned (mem_addr m.(RiscvMachine.getRegs) i)) by (rewrite (Haddr i Hdm); reflexivity).
    assert (Hg: mem_gate (of_hw h) md m.(RiscvMachine.getRegs) i = false)
      by exact (hw_gate_fault x3 h md a w i m.(RiscvMachine.getRegs) Hrel Hm Hdm Haddr2 Hmf).
    destruct (run1_mem_fault iset m mc (of_hw h) md z i _ _ Hm Hg Hz Hd Hfg Hrun) as (mach' & mc' & Hs & Hp).
    exists mach', mc'. split; [exact Hs |].
    rewrite <- (pmp_cause_hw _ _ Hdm).
    assert (Hc: 0 <= pmp_cause (mem_at i) < 2 ^ 31) by (destruct (mem_at i); cbv [pmp_cause]; lia).
    rewrite <- (pmp_fault_final_hw h md (regToZ_unsigned m.(RiscvMachine.getPc)) (Zmod.unsigned a) _ Hc).
    rewrite Haddr2. exact Hp.
  Qed.

  (** Copies de [kamiStep_sound_case_pgmInit] / [pgmInitEnd] sans hypothèse de sûreté (elle n'y sert pas) :
      pendant le chargement du programme, [run1] n'a encore rien à lire. *)
  Lemma kamiStep_priv_pgmInit_nosat:
    forall km1 t0 rm1 kupd cs
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      True ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "pgmInit"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      states_related (FMap.M.union kupd km1, t0) rm1 /\
      cs = FMap.M.empty _.
  Proof.
    intros.
    inversion H; subst; clear H.
    eapply invert_Kami_pgmInit in H1; eauto;
      [|apply pgm_init_not_mmio].
    unfold kamiStMk in H1; simpl in H1.
    destruct H1 as (? & ? & km2 & ? & ? & ? & ? & ?); subst.
    clear H7.
    destruct km2 as [pc2 rf2 pinit2 pgm2 mem2]; simpl in *; subst.
    split; [|reflexivity].
    econstructor; eauto.
    intros; discriminate.
  Qed.

  Lemma kamiStep_priv_pgmInitEnd_nosat:
    forall km1 t0 rm1 kupd cs
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      True ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "pgmInitEnd"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      states_related (FMap.M.union kupd km1, t0) rm1 /\
      cs = FMap.M.empty _.
  Proof.
    intros.
    inversion H; subst; clear H.
    eapply invert_Kami_pgmInitEnd in H1; eauto;
      [|apply pgm_init_not_mmio].
    unfold kamiStMk in H1; simpl in H1.
    destruct H1 as (? & ? & pgmFull & ? & ?); subst.
    clear H7.
    specialize (H6 eq_refl); subst.
    split; [|reflexivity].
    econstructor; eauto.
    intros _.
    apply kamiPgmInitFull_RiscvXAddrsSafe; auto.
  Qed.

  (** Les règles de chargement ne touchent pas au registre privilégié. *)
  Lemma kamiStep_priv_case_pgmInit:
    forall km1 t0 rm1 kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "pgmInit"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      states_related (FMap.M.union kupd km1, t0) rm1 /\ cs = FMap.M.empty _ /\
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = Some (existT _ (SyntaxKind rv32PrivK) x3).
  Proof.
    intros km1 t0 rm1 kupd cs x3 Hkinv Hsr Hpriv Hstep.
    destruct (kamiStep_priv_pgmInit_nosat km1 t0 rm1 kupd cs Hkinv Hsr I Hstep) as [H1 H2].
    refine (conj H1 (conj H2 _)). rewrite (priv_unch_pgmInit km1 kupd cs Hstep). exact Hpriv.
  Qed.

  Lemma kamiStep_priv_case_pgmInitEnd:
    forall km1 t0 rm1 kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "pgmInitEnd"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      states_related (FMap.M.union kupd km1, t0) rm1 /\ cs = FMap.M.empty _ /\
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = Some (existT _ (SyntaxKind rv32PrivK) x3).
  Proof.
    intros km1 t0 rm1 kupd cs x3 Hkinv Hsr Hpriv Hstep.
    destruct (kamiStep_priv_pgmInitEnd_nosat km1 t0 rm1 kupd cs Hkinv Hsr I Hstep) as [H1 H2].
    refine (conj H1 (conj H2 _)). rewrite (priv_unch_pgmInitEnd km1 kupd cs Hstep). exact Hpriv.
  Qed.

  Lemma kamiStep_priv_case_execLd:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLd"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execLd"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    destruct (fetch_execLd km1 t0 m mc kupd cs x3 Hkinv Hsr Hpriv Hxa Hstep) as (z & w & Hz & Hw & Hnp & Hop & Hmf).
    pose proof (mem_base_gen m mc h md z w post x3 (ld_addr m.(RiscvMachine.getRegs) (Zmod.unsigned w)) 3 Hrel Hok Hfg Hz Hw Hnp (or_introl eq_refl) Hop
                  (fun i Hdm => mem_addr_ld (Zmod.unsigned w) i _ Hdm Hop) Hmf Hrun) as Hbase.
    destruct (kamiStep_sound_case_execLd km1 t0 _ (fun b' => post (mkMPrivMachine b' (of_hw h) md)) kupd cs
                Hkinv Hsr Hbase Hstep) as (rm2 & t & HL & Hsr' & Hpost').
    exists rm2, h, md, t.
    refine (conj HL (conj Hsr' (conj _ Hpost'))).
    exists x3. refine (conj _ (conj Hrel Hok)).
    rewrite (priv_unch_execLd km1 kupd cs Hstep). exact Hpriv.
  Qed.

  Lemma kamiStep_priv_case_execLdZ:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLdZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execLdZ"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    destruct (fetch_execLdZ km1 t0 m mc kupd cs x3 Hkinv Hsr Hpriv Hxa Hstep) as (z & w & Hz & Hw & Hnp & Hop & Hmf).
    pose proof (mem_base_gen m mc h md z w post x3 (ld_addr m.(RiscvMachine.getRegs) (Zmod.unsigned w)) 3 Hrel Hok Hfg Hz Hw Hnp (or_introl eq_refl) Hop
                  (fun i Hdm => mem_addr_ld (Zmod.unsigned w) i _ Hdm Hop) Hmf Hrun) as Hbase.
    destruct (kamiStep_sound_case_execLdZ km1 t0 _ (fun b' => post (mkMPrivMachine b' (of_hw h) md)) kupd cs
                Hkinv Hsr Hbase Hstep) as (rm2 & t & HL & Hsr' & Hpost').
    exists rm2, h, md, t.
    refine (conj HL (conj Hsr' (conj _ Hpost'))).
    exists x3. refine (conj _ (conj Hrel Hok)).
    rewrite (priv_unch_execLdZ km1 kupd cs Hstep). exact Hpriv.
  Qed.

  Lemma kamiStep_priv_case_execSt:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execSt"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execSt"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    destruct (fetch_execSt km1 t0 m mc kupd cs x3 Hkinv Hsr Hpriv Hxa Hstep) as (z & w & Hz & Hw & Hnp & Hop & Hmf).
    pose proof (mem_base_gen m mc h md z w post x3 (st_addr m.(RiscvMachine.getRegs) (Zmod.unsigned w)) 35 Hrel Hok Hfg Hz Hw Hnp (or_intror eq_refl) Hop
                  (fun i Hdm => mem_addr_st (Zmod.unsigned w) i _ Hdm Hop) Hmf Hrun) as Hbase.
    destruct (kamiStep_sound_case_execSt km1 t0 _ (fun b' => post (mkMPrivMachine b' (of_hw h) md)) kupd cs
                Hkinv Hsr Hbase Hstep) as (rm2 & t & HL & Hsr' & Hpost').
    exists rm2, h, md, t.
    refine (conj HL (conj Hsr' (conj _ Hpost'))).
    exists x3. refine (conj _ (conj Hrel Hok)).
    rewrite (priv_unch_execSt km1 kupd cs Hstep). exact Hpriv.
  Qed.

  Lemma kamiStep_priv_case_execLdF:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLdF"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execLdF"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    destruct (fetch_execLdF km1 t0 m mc kupd cs x3 Hkinv Hsr Hpriv Hxa Hstep) as (z & w & Hz & Hw & Hnp & Hop & Hmf).
    pose proof (hw_fetchBad_false x3 h md m.(RiscvMachine.getPc) Hrel (states_related_aligned _ _ _ Hsr) Hfg) as Hfb0.
    destruct (mem_fault_gen m mc h md z w post x3 (ld_addr m.(RiscvMachine.getRegs) (Zmod.unsigned w)) 3 Hrel Hok Hfg Hz Hw Hnp (or_introl eq_refl) Hop
                (fun i Hdm => mem_addr_ld (Zmod.unsigned w) i _ Hdm Hop) (Hmf Hfb0) Hrun) as (mach' & mc' & Hs & Hpost).
    clear Hrun.
    destruct mach' as [regs' pc' npc' mem' xa' log' tr'].
    destruct Hs as (S1 & S2 & S3 & S4 & S5 & S6). cbn in S1, S2, S3, S4, S5, S6, Hpost. subst regs' pc' npc' mem' xa' log'.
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
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    cbn in Hz, Hpost.
    match goal with
    | [Hl: Memory.load_Z _ _ 4 = Some ?r, He: ?r = Zmod.unsigned kinst |- _] =>
        assert (Hwk: w = kinst) by
          (apply Zmod.unsigned_inj; rewrite Hw; rewrite Hl in Hz; injection Hz as <-; rewrite He, Zmod.of_Z_unsigned; reflexivity)
    end.
    subst w.
    match goal with
    | [Hpc: pc_related ?kpc ?rpc |- _] => red in Hpc; subst kpc
    end.
    match goal with
    | [Hrr: regs_related ?krf ?rrf, Hk: kupd = _ |- _] =>
        let Hk0 := fresh "Hk0" in
        assert (Hk0: krf $0 = $0) by assumption;
        rewrite (kaddr_ld' krf rrf kinst Hk0 Hrr) in Hk
    end.
    match goal with
    | [Hrl: hw_rel ?x4 h md |- _] =>
        pose proof (hw_pmp_fault x4 h md rpc (ld_addr rrf (Zmod.unsigned kinst)) kinst Hrl Hok (hw_fetchBad_false x4 h md rpc Hrl ltac:(assumption) Hfg)) as (Hnpc & Hnrel & Hnok)
    end.
    refine (ex_intro _ (mkMetricRiscvMachine
                          (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg ((of_hw h).(r_mtvb) * 4))
                             (RiscvMachine.mkRiscvMachine rrf rpc (rpc + 4) rdataMem riscvXAddrs t' tr'))) mc') _).
    eexists (trap_hw_i h md _ (pmp_hw_cause (Zmod.unsigned kinst)) _), Machine, nil.
    refine (conj _ (conj _ (conj _ Hpost))).
    - eapply KamiSilent; reflexivity.
    - subst kupd. econstructor.
      + assumption.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. assumption.
      + cbn. split.
        * apply AddrAligned_of_mod4. exact (trap_target_aligned h Hok).
        * red. exact Hnpc.
      + cbn. reflexivity.
      + assumption.
      + assumption.
    - subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj Hnrel Hnok)).
  Qed.

  Lemma kamiStep_priv_case_execStF:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = true ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execStF"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execStF"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    destruct (fetch_execStF km1 t0 m mc kupd cs x3 Hkinv Hsr Hpriv Hxa Hstep) as (z & w & Hz & Hw & Hnp & Hop & Hmf).
    pose proof (hw_fetchBad_false x3 h md m.(RiscvMachine.getPc) Hrel (states_related_aligned _ _ _ Hsr) Hfg) as Hfb0.
    destruct (mem_fault_gen m mc h md z w post x3 (st_addr m.(RiscvMachine.getRegs) (Zmod.unsigned w)) 35 Hrel Hok Hfg Hz Hw Hnp (or_intror eq_refl) Hop
                (fun i Hdm => mem_addr_st (Zmod.unsigned w) i _ Hdm Hop) (Hmf Hfb0) Hrun) as (mach' & mc' & Hs & Hpost).
    clear Hrun.
    destruct mach' as [regs' pc' npc' mem' xa' log' tr'].
    destruct Hs as (S1 & S2 & S3 & S4 & S5 & S6). cbn in S1, S2, S3, S4, S5, S6, Hpost. subst regs' pc' npc' mem' xa' log'.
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
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    cbn in Hz, Hpost.
    match goal with
    | [Hl: Memory.load_Z _ _ 4 = Some ?r, He: ?r = Zmod.unsigned kinst |- _] =>
        assert (Hwk: w = kinst) by
          (apply Zmod.unsigned_inj; rewrite Hw; rewrite Hl in Hz; injection Hz as <-; rewrite He, Zmod.of_Z_unsigned; reflexivity)
    end.
    subst w.
    match goal with
    | [Hpc: pc_related ?kpc ?rpc |- _] => red in Hpc; subst kpc
    end.
    match goal with
    | [Hrr: regs_related ?krf ?rrf, Hk: kupd = _ |- _] =>
        let Hk0 := fresh "Hk0" in
        assert (Hk0: krf $0 = $0) by assumption;
        rewrite (kaddr_st' krf rrf kinst Hk0 Hrr) in Hk
    end.
    match goal with
    | [Hrl: hw_rel ?x4 h md |- _] =>
        pose proof (hw_pmp_fault x4 h md rpc (st_addr rrf (Zmod.unsigned kinst)) kinst Hrl Hok (hw_fetchBad_false x4 h md rpc Hrl ltac:(assumption) Hfg)) as (Hnpc & Hnrel & Hnok)
    end.
    refine (ex_intro _ (mkMetricRiscvMachine
                          (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg ((of_hw h).(r_mtvb) * 4))
                             (RiscvMachine.mkRiscvMachine rrf rpc (rpc + 4) rdataMem riscvXAddrs t' tr'))) mc') _).
    eexists (trap_hw_i h md _ (pmp_hw_cause (Zmod.unsigned kinst)) _), Machine, nil.
    refine (conj _ (conj _ (conj _ Hpost))).
    - eapply KamiSilent; reflexivity.
    - subst kupd. econstructor.
      + assumption.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. assumption.
      + cbn. split.
        * apply AddrAligned_of_mod4. exact (trap_target_aligned h Hok).
        * red. exact Hnpc.
      + cbn. reflexivity.
      + assumption.
      + assumption.
    - subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj Hnrel Hnok)).
  Qed.

  (** Les règles [execNm] et [execNmZ] lisent le registre [mtip] : il existe (A3.2). *)
  Lemma step_mtip_execNm:
    forall km1 kupd cs,
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists b, FMap.M.find "mtip"%string km1 = Some (existT _ (SyntaxKind Bool) b).
  Proof.
    intros km1 kupd cs Hstep.
    kinvert_more.
    kinv_action_dest_nosimpl.
    match goal with
    | [H: FMap.M.find "mtip"%string km1 = Some (existT _ _ ?b) |- _] => exists b; exact H
    end.
  Qed.

  Lemma step_mtip_execNmZ:
    forall km1 kupd cs,
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNmZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists b, FMap.M.find "mtip"%string km1 = Some (existT _ (SyntaxKind Bool) b).
  Proof.
    intros km1 kupd cs Hstep.
    kinvert_more.
    kinv_action_dest_nosimpl.
    match goal with
    | [H: FMap.M.find "mtip"%string km1 = Some (existT _ _ ?b) |- _] => exists b; exact H
    end.
  Qed.

  (** * C4b : faute de fetch (cause 1, [mtval] = pc)

      Le fetch à l'adresse du pc est refusé par la PMP de la spécification ([pmp_okR] faux) : le matériel
      ([rv32FetchBad] vrai) prend la faute à la place de l'instruction, quelle qu'elle soit.  Les règles
      [execLd], [execLdZ], [execSt] ne peuvent pas s'exécuter (leur garde [memFault] est fausse) ;
      [execLdF], [execStF], [execNm], [execNmZ] écrivent le même trap. *)
  (** La garde [!memFault] d'une règle mémoire est fausse quand le fetch est refusé.  Lemme séparé : la
      même preuve, faite dans le contexte de la règle, ne finit pas dans le noyau (cas [execLd]). *)
  Lemma memFault_fetch_absurd x3 h md (kp rp a i: Word.word 32) :
    hw_rel x3 h md -> AddrAligned rp -> kp = rp ->
    pmp_fetchR (of_hw h) md (Zmod.unsigned rp) = false ->
    negb (evalExpr (rv32MemFault nwidth type x3 kp a i)) = true -> False.
  Proof.
    intros Hr Hal -> Hfg Hg.
    rewrite ev_memFault, (hw_fetchBad_true x3 h md rp Hr Hal Hfg) in Hg. cbn in Hg. discriminate Hg.
  Qed.

  (** Aucune de ces règles ne s'exécute quand le fetch est refusé : leur garde est [!memFault]. *)
  Lemma kamiStep_priv_no_mem_FF:
    forall rule km1 t0 rm1 h md x3 kupd cs,
      (rule = "execLd"%string \/ rule = "execLdZ"%string \/ rule = "execSt"%string) ->
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = false ->
      Step kamiProc km1 kupd
           {| annot := Some (Some rule);
              defs := FMap.M.empty _;
              calls := cs |} -> False.
  Proof.
    intros rule km1 t0 rm1 h md x3 kupd cs Hr Hsr Hpriv Hrel Hfg Hstep.
    destruct Hr as [-> | [-> | ->]];
    (match goal with
     | [H: states_related _ _ |- _] => inversion H; subst; clear H
     end;
     match goal with
     | [Hr: RegsToT km1 = Some (kamiStMk ?kp _ _ _ _) |- _] => pose proof (RegsToT_pc _ _ _ _ _ _ Hr) as Hpc0
     end;
     kinvert_more;
     kinv_action_dest_nosimpl;
     block_subst kupd;
     red_regmap;
     red_trivial_conds;
     cleanup_trivial;
     unblock_subst kupd;
     try match goal with [H: pc_related_and_valid _ _ |- _] => destruct H end;
     pc_ident km1;
     kami_cbn_nopriv;
     match goal with
     | [Hg: negb (evalExpr (rv32MemFault _ _ ?x ?kp ?a ?i)) = true, Hpc: pc_related ?kp ?rp, Hr: hw_rel ?x ?h ?md,
        Hal: AddrAligned ?rp |- _] =>
         exact (memFault_fetch_absurd x h md kp rp a i Hr Hal Hpc Hfg Hg)
     end).
  Qed.

  Lemma kamiStep_priv_case_execNm_FF:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = false ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNm"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (run1_fetch_fault iset m mc (of_hw h) md _ _ Hfg Hrun) as Hpost0.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    match goal with
    | [Hr: RegsToT km1 = Some (kamiStMk ?kp _ _ _ _) |- _] => pose proof (RegsToT_pc _ _ _ _ _ _ Hr) as Hpc0
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    block_subst kupd.
    red_regmap.
    red_trivial_conds.
    cleanup_trivial.
    unblock_subst kupd.
    rt. eval_kami_fetch. rt.
    pc_ident km1.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    match goal with
    | [Hpc: pc_related ?kp ?rp, Hr: hw_rel ?xx _ _, Hal: AddrAligned ?rp |- _] =>
        let Hfb := fresh "Hfb" in
        assert (Hfb: evalExpr (rv32FetchBad nwidth type xx kp) = true)
          by (red in Hpc; subst kp; exact (hw_fetchBad_true xx _ _ _ Hr Hal Hfg));
        red in Hpc; subst kp
    end.
    rewrite (ev_privIsF_T _ _ _ _ _ _ Hfb) in H. cbv iota in H.
    pose proof (hw_fetch_fault x4 h md rpc rpc kinst Hrel Hok Hfb) as (Hnpc & Hnrel & Hnok).
    rewrite (pmp_fault_final_hw h md (regToZ_unsigned rpc) (regToZ_unsigned rpc) 1 ltac:(lia)) in Hpost0.
    match type of Hpost0 with
    | post (mkMPrivMachine (mkMetricRiscvMachine ?M1 ?MC1) _ _) =>
        refine (ex_intro _ (mkMetricRiscvMachine M1 MC1) _)
    end.
    eexists (trap_hw_i h md _ 1 _), Machine, nil.
    refine (conj _ (conj _ (conj _ _))); [ | | | exact Hpost0 ].
    - eapply KamiSilent; reflexivity.
    - subst kupd. econstructor.
      + assumption.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. assumption.
      + cbn. split.
        * apply AddrAligned_of_mod4. exact (trap_target_aligned h Hok).
        * red. first [rewrite (ev_privNpcF_T _ _ _ _ _ _ Hfb) | (rewrite Hfb; cbv iota beta)]. exact Hnpc.
      + cbn. reflexivity.
      + intros w Hw.
        match goal with |- context [if weq w ?d then _ else _] => destruct (weq w d) as [E | NE] end.
        * subst w. cbv iota. first [rewrite (ev_privValF_T _ _ _ _ _ _ _ Hfb) | (rewrite Hfb; cbv iota beta)]. match goal with [Hrr: regs_related _ _ |- _] => exact (Hrr _ Hw) end.
        * cbv iota. match goal with [Hrr: regs_related _ _ |- _] => exact (Hrr w Hw) end.
      + assumption.
    - subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj _ Hnok)).
      first [rewrite (ev_privNextF_T _ _ _ _ _ _ Hfb) | (rewrite Hfb; cbv iota beta)]. exact Hnrel.
  Qed.

  Lemma kamiStep_priv_case_execNmZ_FF:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = false ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNmZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNmZ"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (run1_fetch_fault iset m mc (of_hw h) md _ _ Hfg Hrun) as Hpost0.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    match goal with
    | [Hr: RegsToT km1 = Some (kamiStMk ?kp _ _ _ _) |- _] => pose proof (RegsToT_pc _ _ _ _ _ _ Hr) as Hpc0
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    block_subst kupd.
    red_regmap.
    red_trivial_conds.
    cleanup_trivial.
    unblock_subst kupd.
    rt. eval_kami_fetch. rt.
    pc_ident km1.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    match goal with
    | [Hpc: pc_related ?kp ?rp, Hr: hw_rel ?xx _ _, Hal: AddrAligned ?rp |- _] =>
        let Hfb := fresh "Hfb" in
        assert (Hfb: evalExpr (rv32FetchBad nwidth type xx kp) = true)
          by (red in Hpc; subst kp; exact (hw_fetchBad_true xx _ _ _ Hr Hal Hfg));
        red in Hpc; subst kp
    end.
    rewrite (ev_privIsF_T _ _ _ _ _ _ Hfb) in H. cbv iota in H.
    pose proof (hw_fetch_fault x4 h md rpc rpc kinst Hrel Hok Hfb) as (Hnpc & Hnrel & Hnok).
    rewrite (pmp_fault_final_hw h md (regToZ_unsigned rpc) (regToZ_unsigned rpc) 1 ltac:(lia)) in Hpost0.
    match type of Hpost0 with
    | post (mkMPrivMachine (mkMetricRiscvMachine ?M1 ?MC1) _ _) =>
        refine (ex_intro _ (mkMetricRiscvMachine M1 MC1) _)
    end.
    eexists (trap_hw_i h md _ 1 _), Machine, nil.
    refine (conj _ (conj _ (conj _ _))); [ | | | exact Hpost0 ].
    - eapply KamiSilent; reflexivity.
    - subst kupd. econstructor.
      + assumption.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. assumption.
      + cbn. split.
        * apply AddrAligned_of_mod4. exact (trap_target_aligned h Hok).
        * red. first [rewrite (ev_privNpcF_T _ _ _ _ _ _ Hfb) | (rewrite Hfb; cbv iota beta)]. exact Hnpc.
      + cbn. reflexivity.
      + assumption.
      + assumption.
    - subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj _ Hnok)).
      first [rewrite (ev_privNextF_T _ _ _ _ _ _ Hfb) | (rewrite Hfb; cbv iota beta)]. exact Hnrel.
  Qed.

  (** [execLdF] et [execStF] avec fetch refusé : la garde [memFault] est vraie à cause du fetch ; la faute
      écrite est celle de cause 1. *)
  Lemma kamiStep_priv_case_execLdF_FF:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = false ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLdF"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execLdF"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (run1_fetch_fault iset m mc (of_hw h) md _ _ Hfg Hrun) as Hpost0.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    match goal with
    | [Hr: RegsToT km1 = Some (kamiStMk ?kp _ _ _ _) |- _] => pose proof (RegsToT_pc _ _ _ _ _ _ Hr) as Hpc0
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    block_subst kupd.
    red_regmap.
    red_trivial_conds.
    cleanup_trivial.
    unblock_subst kupd.
    rt. eval_kami_fetch. rt.
    pc_ident km1.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    match goal with
    | [Hpc: pc_related ?kp ?rp, Hr: hw_rel ?xx _ _, Hal: AddrAligned ?rp |- _] =>
        let Hfb := fresh "Hfb" in
        assert (Hfb: evalExpr (rv32FetchBad nwidth type xx kp) = true)
          by (red in Hpc; subst kp; exact (hw_fetchBad_true xx _ _ _ Hr Hal Hfg));
        red in Hpc; subst kp
    end.
    match goal with
    | [Hrr: regs_related ?krf ?rrf |- _] => idtac
    end.
    epose proof (hw_fetch_fault x4 h md rpc _ kinst Hrel Hok Hfb) as (Hnpc & Hnrel & Hnok).
    rewrite (pmp_fault_final_hw h md (regToZ_unsigned rpc) (regToZ_unsigned rpc) 1 ltac:(lia)) in Hpost0.
    match type of Hpost0 with
    | post (mkMPrivMachine (mkMetricRiscvMachine ?M1 ?MC1) _ _) =>
        refine (ex_intro _ (mkMetricRiscvMachine M1 MC1) _)
    end.
    eexists (trap_hw_i h md _ 1 _), Machine, nil.
    refine (conj _ (conj _ (conj _ _))); [ | | | exact Hpost0 ].
    - eapply KamiSilent; reflexivity.
    - subst kupd. econstructor.
      + assumption.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. assumption.
      + cbn. split.
        * apply AddrAligned_of_mod4. exact (trap_target_aligned h Hok).
        * red. exact Hnpc.
      + cbn. reflexivity.
      + assumption.
      + assumption.
    - subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj Hnrel Hnok)).
  Qed.

  Lemma kamiStep_priv_case_execStF_FF:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      pmp_fetchR (of_hw h) md (regToZ_unsigned rm1.(getMachine).(RiscvMachine.getPc)) = false ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execStF"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execStF"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep.
    destruct rm1 as [m mc].
    pose proof (run1_fetch_fault iset m mc (of_hw h) md _ _ Hfg Hrun) as Hpost0.
    match goal with
    | [H: states_related _ _ |- _] => inversion H; subst; clear H
    end.
    match goal with
    | [Hr: RegsToT km1 = Some (kamiStMk ?kp _ _ _ _) |- _] => pose proof (RegsToT_pc _ _ _ _ _ _ Hr) as Hpc0
    end.
    kinvert_more.
    kinv_action_dest_nosimpl.
    block_subst kupd.
    red_regmap.
    red_trivial_conds.
    cleanup_trivial.
    unblock_subst kupd.
    rt. eval_kami_fetch. rt.
    pc_ident km1.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    match goal with
    | [Hpc: pc_related ?kp ?rp, Hr: hw_rel ?xx _ _, Hal: AddrAligned ?rp |- _] =>
        let Hfb := fresh "Hfb" in
        assert (Hfb: evalExpr (rv32FetchBad nwidth type xx kp) = true)
          by (red in Hpc; subst kp; exact (hw_fetchBad_true xx _ _ _ Hr Hal Hfg));
        red in Hpc; subst kp
    end.
    epose proof (hw_fetch_fault x4 h md rpc _ kinst Hrel Hok Hfb) as (Hnpc & Hnrel & Hnok).
    rewrite (pmp_fault_final_hw h md (regToZ_unsigned rpc) (regToZ_unsigned rpc) 1 ltac:(lia)) in Hpost0.
    match type of Hpost0 with
    | post (mkMPrivMachine (mkMetricRiscvMachine ?M1 ?MC1) _ _) =>
        refine (ex_intro _ (mkMetricRiscvMachine M1 MC1) _)
    end.
    eexists (trap_hw_i h md _ 1 _), Machine, nil.
    refine (conj _ (conj _ (conj _ _))); [ | | | exact Hpost0 ].
    - eapply KamiSilent; reflexivity.
    - subst kupd. econstructor.
      + assumption.
      + clear; cbv [RegsToT pRegsToT]; kregmap_red; exact eq_refl.
      + clear; intro; discriminate.
      + intros _. assumption.
      + cbn. split.
        * apply AddrAligned_of_mod4. exact (trap_target_aligned h Hok).
        * red. exact Hnpc.
      + cbn. reflexivity.
      + assumption.
      + assumption.
    - subst kupd. kregmap_red.
      eexists. refine (conj eq_refl (conj Hnrel Hnok)).
  Qed.

  Lemma kamiStep_priv_case_execLd_D:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLd"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execLd"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hrun Hstep.
    destruct rm1 as [m mc].
    destruct (pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc))) eqn:Hfg.
    - exact (kamiStep_priv_case_execLd km1 t0 (mkMetricRiscvMachine m mc) h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep).
    - exfalso. exact (kamiStep_priv_no_mem_FF "execLd"%string km1 t0 (mkMetricRiscvMachine m mc) h md x3 kupd cs (or_introl eq_refl) Hsr Hpriv Hrel Hfg Hstep).
  Qed.

  Lemma kamiStep_priv_case_execLdZ_D:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLdZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execLdZ"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hrun Hstep.
    destruct rm1 as [m mc].
    destruct (pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc))) eqn:Hfg.
    - exact (kamiStep_priv_case_execLdZ km1 t0 (mkMetricRiscvMachine m mc) h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep).
    - exfalso. exact (kamiStep_priv_no_mem_FF "execLdZ"%string km1 t0 (mkMetricRiscvMachine m mc) h md x3 kupd cs (or_intror (or_introl eq_refl)) Hsr Hpriv Hrel Hfg Hstep).
  Qed.

  Lemma kamiStep_priv_case_execSt_D:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execSt"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execSt"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hrun Hstep.
    destruct rm1 as [m mc].
    destruct (pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc))) eqn:Hfg.
    - exact (kamiStep_priv_case_execSt km1 t0 (mkMetricRiscvMachine m mc) h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep).
    - exfalso. exact (kamiStep_priv_no_mem_FF "execSt"%string km1 t0 (mkMetricRiscvMachine m mc) h md x3 kupd cs (or_intror (or_intror eq_refl)) Hsr Hpriv Hrel Hfg Hstep).
  Qed.

  Lemma kamiStep_priv_case_execLdF_D:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execLdF"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execLdF"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hrun Hstep.
    destruct rm1 as [m mc].
    destruct (pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc))) eqn:Hfg.
    - exact (kamiStep_priv_case_execLdF km1 t0 (mkMetricRiscvMachine m mc) h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep).
    - exact (kamiStep_priv_case_execLdF_FF km1 t0 (mkMetricRiscvMachine m mc) h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep).
  Qed.

  Lemma kamiStep_priv_case_execStF_D:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execStF"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execStF"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hrun Hstep.
    destruct rm1 as [m mc].
    destruct (pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc))) eqn:Hfg.
    - exact (kamiStep_priv_case_execStF km1 t0 (mkMetricRiscvMachine m mc) h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep).
    - exact (kamiStep_priv_case_execStF_FF km1 t0 (mkMetricRiscvMachine m mc) h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep).
  Qed.

  Lemma kamiStep_priv_case_execNm:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      (forall b, sat_step_irq b (run1 iset : M unit) (sPriv rm1 (of_hw h) md) post) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNm"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hsat Hstep.
    destruct (step_mtip_execNm km1 kupd cs Hstep) as [b Hmt].
    destruct (Hsat b) as [Hirq Hrun].
    destruct rm1 as [m mc].
    destruct (pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc))) eqn:Hfg;
      [| exact (kamiStep_priv_case_execNm_FF km1 t0 (mkMetricRiscvMachine m mc) h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep)].
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    destruct (m_irq x3 b) eqn:HI.
    - assert (Ht: irq_taken b (sPriv (mkMetricRiscvMachine m mc) (of_hw h) md))
        by exact (proj1 (m_irq_iff x3 b h md Hrel) HI).
      exact (kamiStep_priv_case_execNm_I km1 t0 _ h md post kupd cs x3 b Hkinv Hsr Hpriv Hmt Hrel Hok HI (proj2 (Hirq Ht)) Hfg Hrun Hstep).
    - destruct (fetch_execNm km1 t0 m mc kupd cs Hkinv Hsr Hxa Hstep) as (z & Hz & Hnm).
      destruct (m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) eqn:Hp.
      + exact (kamiStep_priv_case_execNm_P km1 t0 _ h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hp Hfg Hrun Hstep).
      + destruct (jmisb (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc)) eqn:Hj.
        * exact (kamiStep_priv_case_execNm_J km1 t0 _ h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hp Hj Hfg Hrun Hstep).
        * exact (kamiStep_priv_case_execNm_NP km1 t0 _ h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hp (jmisb_false_ok _ _ _ Hj) Hnm Hfg Hrun Hstep).
  Qed.

  Lemma kamiStep_priv_case_execNmZ:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      (forall b, sat_step_irq b (run1 iset : M unit) (sPriv rm1 (of_hw h) md) post) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNmZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 h2 md2 t,
        KamiLabelR
          {| annot := Some (Some "execNmZ"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                     = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv rm2 (of_hw h2) md2).
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hsat Hstep.
    destruct (step_mtip_execNmZ km1 kupd cs Hstep) as [b Hmt].
    destruct (Hsat b) as [Hirq Hrun].
    destruct rm1 as [m mc].
    destruct (pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc))) eqn:Hfg;
      [| exact (kamiStep_priv_case_execNmZ_FF km1 t0 (mkMetricRiscvMachine m mc) h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hfg Hrun Hstep)].
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hfg Hrun) as Hxa.
    destruct (m_irq x3 b) eqn:HI.
    - assert (Ht: irq_taken b (sPriv (mkMetricRiscvMachine m mc) (of_hw h) md))
        by exact (proj1 (m_irq_iff x3 b h md Hrel) HI).
      exact (kamiStep_priv_case_execNmZ_I km1 t0 _ h md post kupd cs x3 b Hkinv Hsr Hpriv Hmt Hrel Hok HI (proj2 (Hirq Ht)) Hfg Hrun Hstep).
    - destruct (fetch_execNmZ km1 t0 m mc kupd cs Hkinv Hsr Hxa Hstep) as (z & Hz & Hnm).
      destruct (m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) eqn:Hp.
      + exact (kamiStep_priv_case_execNmZ_P km1 t0 _ h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hp Hfg Hrun Hstep).
      + destruct (jmisb (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc)) eqn:Hj.
        * exact (kamiStep_priv_case_execNmZ_J km1 t0 _ h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hp Hj Hfg Hrun Hstep).
        * exact (kamiStep_priv_case_execNmZ_NP km1 t0 _ h md post kupd cs x3 b z Hkinv HI Hsr Hpriv Hmt Hrel Hok Hz Hp (jmisb_false_ok _ _ _ Hj) Hnm Hfg Hrun Hstep).
  Qed.

  (** * T-priv : un pas de Kami correspond à un pas de la spécification privilégiée

      Même découpage que [kamiStep_sound] (T-user), avec en plus l'invariant du registre privilégié
      [priv] : [hw_rel] avec l'état [(h, md)] de la plateforme privilégiée et [hw_ok]. *)
  Lemma kamiStep_priv_case_irqSample:
    forall km1 t0 rm1 kupd cs x3,
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "irqSample"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      states_related (FMap.M.union kupd km1, t0) rm1 /\ cs = FMap.M.empty _ /\
      FMap.M.find "priv"%string (FMap.M.union kupd km1) = Some (existT _ (SyntaxKind rv32PrivK) x3).
  Proof.
    intros km1 t0 rm1 kupd cs x3 Hsr Hpriv Hstep.
    destruct (kamiStep_sound_case_irqSample km1 t0 rm1 kupd cs Hsr Hstep) as [H1 H2].
    refine (conj H1 (conj H2 _)). rewrite (priv_unch_irqSample km1 kupd cs Hstep). exact Hpriv.
  Qed.

  Lemma kamiStep_priv_sound:
    forall (m1 m2: KamiMachine) (klbl: Kami.Semantics.LabelT)
           (m1': RiscvMachine) (t0: list Event) (post: MPrivMachine -> Prop)
           (h: HW) (md: PrivMode) (x3: fullType type (SyntaxKind rv32PrivK))
           (Hkreach: Kami.Semantics.reachable m1 kamiProc),
      kamiStep m1 m2 klbl ->
      states_related (m1, t0) m1' ->
      FMap.M.find "priv"%string m1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      (forall b, sat_step_irq b (run1 iset : M unit) (sPriv m1' (of_hw h) md) post) ->
      (states_related (m2, t0) m1' /\ klbl.(calls) = FMap.M.empty _ /\
       FMap.M.find "priv"%string m2 = Some (existT _ (SyntaxKind rv32PrivK) x3)) \/
      exists m2' h2 md2 t,
        KamiLabelR klbl t /\ states_related (m2, t ++ t0) m2' /\
        (exists x3', FMap.M.find "priv"%string m2 = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                     hw_rel x3' h2 md2 /\ @hw_ok 32 h2) /\
        post (sPriv m2' (of_hw h2) md2).
  Proof.
    intros m1 m2 klbl m1' t0 post h md x3 Hkreach Hks Hsr Hpriv Hrel Hok Hsat.
    pose proof (proj2 (Hsat false) : mcomp_sat_priv (run1 iset : M unit) (sPriv m1' (of_hw h) md) (fun _ => post) post) as Hrun.
    destruct Hks as [kupd [? ?]]; subst.
    assert (PHide (Step kamiProc m1 kupd klbl)) by (constructor; assumption).
    apply scmm_inv_ok in Hkreach; [|reflexivity|apply pgm_init_not_mmio].
    kinvert.

    - left; FMap.mred; fail.
    - left; FMap.mred; fail.
    - kinvert_pre; left; eapply kamiStep_priv_case_pgmInit; eauto.
    - kinvert_pre; left; eapply kamiStep_priv_case_pgmInitEnd; eauto.
    - kinvert_pre; right; eapply kamiStep_priv_case_execLd_D; eauto.
    - kinvert_pre; right; eapply kamiStep_priv_case_execLdZ_D; eauto.
    - kinvert_pre; right; eapply kamiStep_priv_case_execSt_D; eauto.
    - kinvert_pre; right; eapply kamiStep_priv_case_execLdF_D; eauto.
    - kinvert_pre; right; eapply kamiStep_priv_case_execStF_D; eauto.
    - kinvert_pre; right; eapply kamiStep_priv_case_execNm; eauto.
    - kinvert_pre; right; eapply kamiStep_priv_case_execNmZ; eauto.
    - kinvert_pre; left; eapply kamiStep_priv_case_irqSample; eauto.
  Qed.
