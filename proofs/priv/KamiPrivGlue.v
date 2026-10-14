  (** * Recollement T-priv pour Zicsr (J3b/A1.4b) *)

  (** Comme [kami_cbn_all], sans déplier les fonctions privilégiées (pour garder [privIs_csr] etc. applicables). *)
  Ltac kami_cbn_nopriv :=
    cbn [evalExpr evalUniBool evalBinBool evalBinBit
                  evalConstT getDefaultConst isEq Data BitsPerByte Nat.mul Nat.add Nat.sub
                  AlignInstT DstE DstK DstT ExecT f3Lb f3Lbu f3Lh f3Lhu f3Lw getFunct3E getFunct6E getFunct7E getOffsetIE getOffsetSBE getOffsetSE getOffsetShamtE getHiShamtE getOffsetUE getOffsetUJE getOpcodeE getRdE getRs1E getRs1ValueE getRs2E getRs2ValueE IsMMIOE IsMMIOT LdAddrCalcT LdAddrE LdAddrK LdAddrT LdDstE LdDstK LdDstT LdSrcE LdSrcK LdSrcT LdTypeE LdTypeK LdTypeT LdValCalcT MemInit memInst memOp mm mmioExec nextPc NextPcT OpcodeE OpcodeK OpcodeT opLd opNm opSt OptypeE OptypeK OptypeT Pc pinst procInitDefault procInst RqFromProc RsToProc rv32AlignInst rv32CalcLdAddr rv32CalcStAddr rv32CalcStByteEn rv32DataBytes rv32GetDst rv32GetLdAddr rv32GetLdDst rv32GetLdSrc rv32GetLdType rv32GetOptype rv32GetSrc1 rv32GetSrc2 rv32GetStAddr rv32GetStSrc rv32GetStVSrc rv32InstBytes rv32RfIdx scmm Src1E Src1K Src1T Src2E Src2K Src2T StAddrCalcT StByteEnCalcT StAddrE StAddrK StAddrT StateE StateK StateT StSrcE StSrcK StSrcT StVSrcE StVSrcK StVSrcT] in *.


  Local Notation sPriv rm cs md := (mkMPrivMachine rm cs md).

  Lemma getReg_krf (krf: Word.word rv32RfIdx -> word) (rrf: Registers) (w: Word.word rv32RfIdx) :
    krf $0 = $0 -> regs_related krf rrf -> krf w = getReg rrf (Z.of_N (wordToN w)).
  Proof.
    intros H0 Hrel.
    rewrite (regs_related_get krf H0 rrf Hrel w _ eq_refl).
    pose proof (wordToN_bound w) as Hb.
    apply N2Z.inj_lt in Hb. rewrite NatLib.Z_of_N_Npow2 in Hb.
    replace (2 ^ Z.of_nat rv32RfIdx) with 32 in Hb by reflexivity.
    pose proof (N2Z.is_nonneg (wordToN w)) as Hnn.
    cbv [getReg].
    destruct (Z.eq_dec (Z.of_N (wordToN w)) 0) as [E | NE].
    - rewrite E. reflexivity.
    - destruct (Z.ltb_spec 0 (Z.of_N (wordToN w))); [|Lia.lia].
      destruct (Z.ltb_spec (Z.of_N (wordToN w)) 32); [|Lia.lia].
      reflexivity.
  Qed.

  Definition is_csr_fetch (rm: MetricRiscvMachine) : Prop :=
    forall z, Memory.load_Z rm.(getMem) rm.(getPc) 4 = Some z ->
              bitSlice z 0 7 = 115 /\ bitSlice z 12 15 <> 0 /\ bitSlice z 12 15 <> 4 /\
              csr_addr_ok (bitSlice z 20 32).

  Lemma kamiStep_priv_case_csr_execNm:
    forall km1 t0 rm1 csrs post kupd cs x3 st
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 st -> @csr5_ok 32 st -> csr_rel st csrs ->
      is_csr_fetch rm1 ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 csrs Machine) (fun _ => post) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 csrs2 t,
        KamiLabelR
          {| annot := Some (Some "execNm"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3' st', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                         = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                         hw_rel x3' st' /\ @csr5_ok 32 st' /\ csr_rel st' csrs2) /\
        post (sPriv rm2 csrs2 Machine).
  Proof.
    intros km1 t0 rm1 csrs post kupd cs x3 st Hkinv Hsr Hpriv Hrel Hok Hcsr Hcls Hrun Hstep.
    Opaque is_csr_fetch.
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
    pose proof (run1_isXAddr4 iset _ _ _ _ _ Hrun) as Hxa.
    change (isXAddr4 rpc riscvXAddrs) in Hxa.
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    Transparent is_csr_fetch. cbv [is_csr_fetch] in Hcls.
    specialize (Hcls _ H5) as (Hop & Hf3a & Hf3b & Hca).
    rewrite H11 in Hop, Hf3a, Hf3b, Hca.
    (* [Z0] : le mot d'instruction vu comme entier, tel que le contexte l'écrit *)
    match type of H11 with _ = ?e => set (Z0 := e) in * end.
    (* funct3 est l'un des six codes CSR *)
    assert (Hsix: bitSlice Z0 12 15 = 1 \/ bitSlice Z0 12 15 = 2 \/ bitSlice Z0 12 15 = 3 \/
                  bitSlice Z0 12 15 = 5 \/ bitSlice Z0 12 15 = 6 \/ bitSlice Z0 12 15 = 7).
    { pose proof (bitSlice_range_ex Z0 12 15 ltac:(split; Lia.lia)) as Hr3.
      replace (2 ^ (15 - 12)) with 8 in Hr3 by reflexivity. Lia.lia. }
    assert (Hform: csr_form (mk_csr (bitSlice Z0 12 15) (bitSlice Z0 7 12) (bitSlice Z0 15 20) (bitSlice Z0 20 32))).
    { destruct Hsix as [E | [E | [E | [E | [E | E]]]]]; rewrite E; exact I. }
    assert (Haddr: csr_addr_ok (csr_addr_of (mk_csr (bitSlice Z0 12 15) (bitSlice Z0 7 12)
                                                (bitSlice Z0 15 20) (bitSlice Z0 20 32)))).
    { destruct Hsix as [E | [E | [E | [E | [E | E]]]]]; rewrite E; exact Hca. }
    assert (Hdec: decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst))
                  = CSRInstruction (mk_csr (bitSlice Z0 12 15) (bitSlice Z0 7 12) (bitSlice Z0 15 20) (bitSlice Z0 20 32))).
    { rewrite H11. rewrite Zmod.of_Z_unsigned. exact (decode_csr _ _ Hop eq_refl Hsix). }
    match type of Hrun with
    | mcomp_sat_priv _ (mkMPrivMachine (mkMetricRiscvMachine ?m ?mc) ?c _) _ =>
        pose proof (run1_csr (Hw := eq_refl) iset m mc c st _ rinst _ Hform Haddr Hok Hcsr Hxaddr H5 Hdec Hrun) as Hfin
    end.
    eexists _, _, nil; split; [|split; [|split; [|exact Hfin]]].
    - eapply KamiSilent; reflexivity.
    - subst kupd. prove_states_related.
      + (* pc *)
        rewrite (privIs_csr x4 _ kpc kinst Hop Hf3a); cbv iota.
        exact (pc_related_plus4 kpc rpc (conj H2 H3)).
      + (* registres *)
        rewrite (privIs_csr x4 _ kpc kinst Hop Hf3a); cbv iota.
        assert (Hnb: (if weq (evalUniBit (Trunc 7 25) kinst) $Kami.Ex.IsaRv32.opcode_BRANCH then true else false) = false).
        { refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
          replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice Z0 0 7)
            by (symmetry; exact (opcode_unsigned kinst)).
          rewrite Hop. vm_compute. reflexivity. }
        rewrite Hnb; cbv iota.
        assert (Hv: forall v pc, evalExpr (rv32PrivVal nwidth type x4 v pc kinst)
                                 = Zmod.of_Z (2 ^ 32) (csr_get st (riscv.Spec.CSR.lookupCSR (bitSlice Z0 20 32)))).
        { intros v pc. exact (read_word x4 st kinst Hrel Hok Hca). }
        rewrite Hv.
        assert (Hrdk: Z.of_N (wordToN (evalUniBit (ConstExtract 7 5 20) kinst)) = bitSlice Z0 7 12).
        { exact (unsigned_split2_split1_as_bitSlice' 7 5 20 kinst). }
        assert (Hrdnz: bitSlice Z0 7 12 <> 0).
        { rewrite Hnb in H14. cbv iota in H14.
          intro Hz.
          assert (Ez: evalUniBit (ConstExtract 7 5 20) kinst = $0).
          { apply Zmod.unsigned_inj. rewrite <- Z_of_N_wordToN, Hrdk, Hz. vm_compute. reflexivity. }
          rewrite Ez in H14. revert H14.
          match goal with |- context [weq ?a ?b] => destruct (weq a b) as [_ | Ne] end.
          - cbn. intro H14. inversion H14.
          - exfalso. apply Ne. reflexivity. }
        assert (Hrdlt: bitSlice Z0 7 12 < 32).
        { pose proof (bitSlice_range_ex Z0 7 12 ltac:(split; Lia.lia)) as Hr.
          replace (2 ^ (12 - 7)) with 32 in Hr by reflexivity. Lia.lia. }
        pose proof (bitSlice_range_ex Z0 7 12 ltac:(split; Lia.lia)) as Hrdge.
        match goal with
        | |- regs_related _ (fst (csr_res ?ci ?regs ?cs0 ?st0)) =>
            assert (Hci: rd_of ci <> 0 /\ csr_addr_of ci = bitSlice Z0 20 32 /\ rd_of ci = bitSlice Z0 7 12)
              by (destruct Hsix as [E | [E | [E | [E | [E | E]]]]]; rewrite E; cbn; auto);
            destruct Hci as (Hci1 & Hci2 & Hci3);
            rewrite (csr_res_fst ci regs cs0 st0 Hform Hci1), Hci2, Hci3
        end.
        rewrite setReg_put by (split; Lia.lia).
        refine (regs_related_put Registers_ok _ _ _ _ _ _ H7 Hrdk _). reflexivity.
    - subst kupd.
      kregmap_red.
      rewrite (privIs_csr x4 _ kpc kinst Hop Hf3a); cbv iota.
      eexists _,
        (csr_res_stx (mk_csr (bitSlice Z0 12 15) (bitSlice Z0 7 12) (bitSlice Z0 15 20) (bitSlice Z0 20 32))
                     (krf (evalUniBit (ConstExtract 15 5 12) kinst)) st).
      refine (conj eq_refl (conj _ (conj _ _))).
      + exact (privNext_correct x4 st _ kpc kinst _ Hrel Hok Hca Hop eq_refl Hsix).
      + exact (csr_res_stx_ok (Hw := eq_refl) _ _ _ Hform Hok).
      + apply csr_res_stx_rel; [exact Hform | exact Haddr | exact Hcsr |].
        assert (Hk0: krf $0 = $0) by exact H17.
        assert (Hrs1: krf (evalUniBit (ConstExtract 15 5 12) kinst)
                      = getReg (getRegs {| getRegs := rrf; getPc := rpc; RiscvMachine.getNextPc := rpc + 4;
                                           getMem := rdataMem; getXAddrs := riscvXAddrs; getLog := t'; getTrace := k |})
                               (bitSlice Z0 15 20)).
        { rewrite (getReg_krf krf rrf _ Hk0 H7). cbn [getRegs].
          rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst). reflexivity. }
        destruct Hsix as [E | [E | [E | [E | [E | E]]]]]; rewrite E; cbn [mk_csr rs1_val]; auto.
  Qed.

  Lemma kamiStep_priv_case_csr_execNmZ:
    forall km1 t0 rm1 csrs post kupd cs x3 st
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 st -> @csr5_ok 32 st -> csr_rel st csrs ->
      is_csr_fetch rm1 ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 csrs Machine) (fun _ => post) ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNmZ"%string);
              defs := FMap.M.empty _;
              calls := cs |} ->
      exists rm2 csrs2 t,
        KamiLabelR
          {| annot := Some (Some "execNmZ"%string);
             defs := FMap.M.empty _;
             calls := cs |} t /\
        states_related (FMap.M.union kupd km1, t ++ t0) rm2 /\
        (exists x3' st', FMap.M.find "priv"%string (FMap.M.union kupd km1)
                         = Some (existT _ (SyntaxKind rv32PrivK) x3') /\
                         hw_rel x3' st' /\ @csr5_ok 32 st' /\ csr_rel st' csrs2) /\
        post (sPriv rm2 csrs2 Machine).
  Proof.
    intros km1 t0 rm1 csrs post kupd cs x3 st Hkinv Hsr Hpriv Hrel Hok Hcsr Hcls Hrun Hstep.
    Opaque is_csr_fetch.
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
    pose proof (run1_isXAddr4 iset _ _ _ _ _ Hrun) as Hxa.
    change (isXAddr4 rpc riscvXAddrs) in Hxa.
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    match goal with
    | [H: context [instrMem ?ipc] |- _] => set (kinst:= instrMem ipc)
    end.
    repeat match goal with [H: context [instrMem ?ipc] |- _] => change (instrMem ipc) with kinst in H end.
    clearbody kinst.
    Transparent is_csr_fetch. cbv [is_csr_fetch] in Hcls.
    specialize (Hcls _ H5) as (Hop & Hf3a & Hf3b & Hca).
    rewrite H11 in Hop, Hf3a, Hf3b, Hca.
    (* [Z0] : le mot d'instruction vu comme entier, tel que le contexte l'écrit *)
    match type of H11 with _ = ?e => set (Z0 := e) in * end.
    (* funct3 est l'un des six codes CSR *)
    assert (Hsix: bitSlice Z0 12 15 = 1 \/ bitSlice Z0 12 15 = 2 \/ bitSlice Z0 12 15 = 3 \/
                  bitSlice Z0 12 15 = 5 \/ bitSlice Z0 12 15 = 6 \/ bitSlice Z0 12 15 = 7).
    { pose proof (bitSlice_range_ex Z0 12 15 ltac:(split; Lia.lia)) as Hr3.
      replace (2 ^ (15 - 12)) with 8 in Hr3 by reflexivity. Lia.lia. }
    assert (Hform: csr_form (mk_csr (bitSlice Z0 12 15) (bitSlice Z0 7 12) (bitSlice Z0 15 20) (bitSlice Z0 20 32))).
    { destruct Hsix as [E | [E | [E | [E | [E | E]]]]]; rewrite E; exact I. }
    assert (Haddr: csr_addr_ok (csr_addr_of (mk_csr (bitSlice Z0 12 15) (bitSlice Z0 7 12)
                                                (bitSlice Z0 15 20) (bitSlice Z0 20 32)))).
    { destruct Hsix as [E | [E | [E | [E | [E | E]]]]]; rewrite E; exact Hca. }
    assert (Hdec: decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) rinst))
                  = CSRInstruction (mk_csr (bitSlice Z0 12 15) (bitSlice Z0 7 12) (bitSlice Z0 15 20) (bitSlice Z0 20 32))).
    { rewrite H11. rewrite Zmod.of_Z_unsigned. exact (decode_csr _ _ Hop eq_refl Hsix). }
    match type of Hrun with
    | mcomp_sat_priv _ (mkMPrivMachine (mkMetricRiscvMachine ?m ?mc) ?c _) _ =>
        pose proof (run1_csr (Hw := eq_refl) iset m mc c st _ rinst _ Hform Haddr Hok Hcsr Hxaddr H5 Hdec Hrun) as Hfin
    end.
    eexists _, _, nil; split; [|split; [|split; [|exact Hfin]]].
    - eapply KamiSilent; reflexivity.
    - subst kupd. prove_states_related.
      + (* pc *)
        rewrite (privIs_csr x4 _ kpc kinst Hop Hf3a); cbv iota.
        exact (pc_related_plus4 kpc rpc (conj H2 H3)).
      + (* registres : rd = 0, le banc de registres ne change pas *)
        assert (Hnb: (if weq (evalUniBit (Trunc 7 25) kinst) $Kami.Ex.IsaRv32.opcode_BRANCH then true else false) = false).
        { refine (eq_trans (isEq_Bit_eqb 7 _ _) _).
          replace (Zmod.unsigned (evalUniBit (Trunc 7 25) kinst)) with (bitSlice Z0 0 7)
            by (symmetry; exact (opcode_unsigned kinst)).
          rewrite Hop. vm_compute. reflexivity. }
        assert (Hrdk: Z.of_N (wordToN (evalUniBit (ConstExtract 7 5 20) kinst)) = bitSlice Z0 7 12).
        { exact (unsigned_split2_split1_as_bitSlice' 7 5 20 kinst). }
        assert (Hrd0: bitSlice Z0 7 12 = 0).
        { rewrite Hnb in H14. cbv iota in H14.
          pose proof (eq_trans (eq_sym (isEq_Bit_eqb 5 _ _)) H14) as E.
          apply Z.eqb_eq in E.
          rewrite <- Hrdk, Z_of_N_wordToN, E. vm_compute. reflexivity. }
        match goal with
        | |- regs_related _ (fst (csr_res ?ci ?regs ?cs0 ?st0)) =>
            assert (Hci: rd_of ci = 0)
              by (destruct Hsix as [E | [E | [E | [E | [E | E]]]]]; rewrite E; cbn; exact Hrd0);
            rewrite (csr_res_fst0 (Hw := eq_refl) ci regs cs0 st0 Hform Hci)
        end.
        exact H7.
    - subst kupd.
      kregmap_red.
      rewrite (privIs_csr x4 _ kpc kinst Hop Hf3a); cbv iota.
      eexists _,
        (csr_res_stx (mk_csr (bitSlice Z0 12 15) (bitSlice Z0 7 12) (bitSlice Z0 15 20) (bitSlice Z0 20 32))
                     (krf (evalUniBit (ConstExtract 15 5 12) kinst)) st).
      refine (conj eq_refl (conj _ (conj _ _))).
      + exact (privNext_correct x4 st _ kpc kinst _ Hrel Hok Hca Hop eq_refl Hsix).
      + exact (csr_res_stx_ok (Hw := eq_refl) _ _ _ Hform Hok).
      + apply csr_res_stx_rel; [exact Hform | exact Haddr | exact Hcsr |].
        assert (Hk0: krf $0 = $0) by exact H17.
        assert (Hrs1: krf (evalUniBit (ConstExtract 15 5 12) kinst)
                      = getReg (getRegs {| getRegs := rrf; getPc := rpc; RiscvMachine.getNextPc := rpc + 4;
                                           getMem := rdataMem; getXAddrs := riscvXAddrs; getLog := t'; getTrace := k |})
                               (bitSlice Z0 15 20)).
        { rewrite (getReg_krf krf rrf _ Hk0 H7). cbn [getRegs].
          rewrite (unsigned_split2_split1_as_bitSlice' 15 5 12 kinst). reflexivity. }
        destruct Hsix as [E | [E | [E | [E | [E | E]]]]]; rewrite E; cbn [mk_csr rs1_val]; auto.
  Qed.
