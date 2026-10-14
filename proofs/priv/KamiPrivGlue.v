  (** * Recollement T-priv (J3b/A2.1) *)

  (** Comme [kami_cbn_all], sans déplier les fonctions privilégiées (pour garder [ev_privIs] etc. applicables). *)
  Ltac kami_cbn_nopriv :=
    cbn [evalExpr evalUniBool evalBinBool evalBinBit
                  evalConstT getDefaultConst isEq Data BitsPerByte Nat.mul Nat.add Nat.sub
                  AlignInstT DstE DstK DstT ExecT f3Lb f3Lbu f3Lh f3Lhu f3Lw getFunct3E getFunct6E getFunct7E getOffsetIE getOffsetSBE getOffsetSE getOffsetShamtE getHiShamtE getOffsetUE getOffsetUJE getOpcodeE getRdE getRs1E getRs1ValueE getRs2E getRs2ValueE IsMMIOE IsMMIOT LdAddrCalcT LdAddrE LdAddrK LdAddrT LdDstE LdDstK LdDstT LdSrcE LdSrcK LdSrcT LdTypeE LdTypeK LdTypeT LdValCalcT MemInit memInst memOp mm mmioExec nextPc NextPcT OpcodeE OpcodeK OpcodeT opLd opNm opSt OptypeE OptypeK OptypeT Pc pinst procInitDefault procInst RqFromProc RsToProc rv32AlignInst rv32CalcLdAddr rv32CalcStAddr rv32CalcStByteEn rv32DataBytes rv32GetDst rv32GetLdAddr rv32GetLdDst rv32GetLdSrc rv32GetLdType rv32GetOptype rv32GetSrc1 rv32GetSrc2 rv32GetStAddr rv32GetStSrc rv32GetStVSrc rv32InstBytes rv32RfIdx scmm Src1E Src1K Src1T Src2E Src2K Src2T StAddrCalcT StByteEnCalcT StAddrE StAddrK StAddrT StateE StateK StateT StSrcE StSrcK StSrcT StVSrcE StVSrcK StVSrcT] in *.

  Local Notation sPriv rm cs md := (mkMPrivMachine rm cs md).

  Lemma probe_execNm:
    forall km1 t0 rm1 h md post kupd cs x3
           (Hkinv: scmm_inv (Z.to_nat memSizeLg) rv32RfIdx rv32Fetch km1),
      states_related (km1, t0) rm1 ->
      FMap.M.find "priv"%string km1 = Some (existT _ (SyntaxKind rv32PrivK) x3) ->
      hw_rel x3 h md -> @hw_ok 32 h ->
      mcomp_sat_priv (run1 iset : M unit) (sPriv rm1 (of_hw h) md) (fun _ => post) post ->
      Step kamiProc km1 kupd
           {| annot := Some (Some "execNm"%string);
              defs := FMap.M.empty _;
              calls := cs |} -> False.
  Proof.
    intros km1 t0 rm1 h md post kupd cs x3 Hkinv Hsr Hpriv Hrel Hok Hrun Hstep.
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
    pose proof (run1_isXAddr4 iset _ _ _ _ _ _ Hrun) as Hxa.
    change (isXAddr4 rpc riscvXAddrs) in Hxa.
    rt. eval_kami_fetch. rt.
    kami_cbn_nopriv.
    Show.
  Abort.
