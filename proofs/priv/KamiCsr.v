(** * Zicsr : décodage et matériel Kami.

    J3b/A1.4b.  Deuxième moitié de T-priv : le décodage de riscv-coq pour les instructions CSR,
    puis le lien entre les fonctions Kami [rv32Priv*] (IsaRv32.v, patch kami/0006) et le modèle de
    [CsrSpec.v]. *)

From Coq Require Import ZArith List String.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import processor.KamiRiscvStep.
Require Import processor.CsrSpec.
Require Import riscv.Utility.MkMachineWidth.
Require Import Kami.Syntax Kami.Semantics Kami.Ex.IsaRv32.
Require Kami.Notations Kami.Lib.VectorFacts.
Require Import Kami.Lib.Word.

Local Open Scope Z_scope.

Section DecodeCsr.

  Lemma ite_same {A} (b: bool) (x: A) : (if b then x else x) = x.
  Proof. destruct b; reflexivity. Qed.

  Lemma decode_csr (w f3: Z) :
    bitSlice w 0 7 = 115 -> bitSlice w 12 15 = f3 ->
    (f3 = 1 \/ f3 = 2 \/ f3 = 3 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7) ->
    decode iset w =
    CSRInstruction (mk_csr f3 (bitSlice w 7 12) (bitSlice w 15 20) (bitSlice w 20 32)).
  Proof.
    intros Hop Hf3 Hf.
    destruct Hf as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      cbv beta iota delta [decode iset];
      rewrite ?Hop, ?Hf3;
      cbv -[bitSlice]; repeat rewrite ite_same; reflexivity.
  Qed.

End DecodeCsr.



Section HwCsr.
  Local Notation nwidth := (Z.to_nat width).
  Local Notation VI := (Var type (SyntaxKind (MemTypes.Data rv32InstBytes))).

  Lemma isEq_Bit_eqb n (a b: Word.word n) :
    (if isEq (Bit n) a b then true else false) = Z.eqb (Zmod.unsigned a) (Zmod.unsigned b).
  Proof.
    cbv [isEq]. destruct (weq a b) as [e | ne].
    - subst. symmetry. apply Z.eqb_refl.
    - symmetry. apply Z.eqb_neq. intro H. apply ne. apply Zmod.unsigned_inj. exact H.
  Qed.

  Ltac field_tac :=
    cbn [evalExpr evalUniBit];
    rewrite <- Z_of_N_wordToN;
    first [rewrite unsigned_split1_as_bitSlice
          | rewrite unsigned_split2_split1_as_bitSlice
          | rewrite unsigned_split2_as_bitSlice];
    rewrite Z_of_N_wordToN; reflexivity.

  Lemma opcode_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (getOpcodeE (VI inst))) = bitSlice (Zmod.unsigned inst) 0 7.
  Proof. cbv [getOpcodeE]. field_tac. Qed.

  Lemma funct3_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (getFunct3E (VI inst))) = bitSlice (Zmod.unsigned inst) 12 15.
  Proof. cbv [getFunct3E]. field_tac. Qed.

  Lemma rs1_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (getRs1E (VI inst))) = bitSlice (Zmod.unsigned inst) 15 20.
  Proof. cbv [getRs1E]. field_tac. Qed.

  Lemma csr12_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (getOffsetIE (VI inst))) = bitSlice (Zmod.unsigned inst) 20 32.
  Proof. cbv [getOffsetIE]. field_tac. Qed.

  Lemma privIs_csr (x3: fullType type (SyntaxKind rv32PrivK)) (v1 pc inst: Word.word 32) :
    bitSlice (Zmod.unsigned inst) 0 7 = 115 -> bitSlice (Zmod.unsigned inst) 12 15 <> 0 ->
    evalExpr (rv32PrivIs nwidth type x3 v1 pc inst) = true.
  Proof.
    intros Hop Hf3.
    cbv [rv32PrivIs]. cbn [evalExpr].
    rewrite !isEq_Bit_eqb, opcode_unsigned, funct3_unsigned, Hop.
    cbn [evalUniBool evalBinBool].
    assert (E1: Zmod.unsigned (evalConstT (k := Bit 7) $kopcode_SYSTEM) = 115) by (vm_compute; reflexivity).
    assert (E2: Zmod.unsigned (evalConstT (k := Bit 3) $0) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2.
    destruct (Z.eqb_spec (bitSlice (Zmod.unsigned inst) 12 15) 0); [contradiction | reflexivity].
  Qed.

  (** Le registre privilégié de Kami (une structure de cinq mots) représente un [Csr5]. *)
  Definition hw_mscratch (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 := x Fin.F1.
  Definition hw_mtvec (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 := x (Fin.FS Fin.F1).
  Definition hw_mepc (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    x (Fin.FS (Fin.FS Fin.F1)).
  Definition hw_mcause (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    x (Fin.FS (Fin.FS (Fin.FS Fin.F1))).
  Definition hw_mtval (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))).

  Definition hw_rel (x: fullType type (SyntaxKind rv32PrivK)) (st: Csr5) : Prop :=
    Zmod.unsigned (hw_mscratch x) = c_mscratch st /\
    Zmod.unsigned (hw_mtvec x) = c_mtvec st /\
    Zmod.unsigned (hw_mepc x) = c_mepc st /\
    Zmod.unsigned (hw_mcause x) = c_mcause st /\
    Zmod.unsigned (hw_mtval x) = c_mtval st.

  Lemma privVal_correct (x3: fullType type (SyntaxKind rv32PrivK)) st (v1 pc inst: Word.word 32) :
    hw_rel x3 st -> csr_addr_ok (bitSlice (Zmod.unsigned inst) 20 32) ->
    Zmod.unsigned (evalExpr (rv32PrivVal nwidth type x3 v1 pc inst))
    = csr_get st (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32)).
  Proof.
    intros (H1 & H2 & H3 & H4 & H5) Hc.
    cbv [rv32PrivVal rv32CsrRead]. cbn [evalExpr].
    rewrite !isEq_Bit_eqb, csr12_unsigned.
    assert (K1: Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MSCRATCH) = 832) by (vm_compute; reflexivity).
    assert (K2: Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MTVEC) = 773) by (vm_compute; reflexivity).
    assert (K3: Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MEPC) = 833) by (vm_compute; reflexivity).
    assert (K4: Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MCAUSE) = 834) by (vm_compute; reflexivity).
    assert (K5: Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MTVAL) = 835) by (vm_compute; reflexivity).
    rewrite K1, K2, K3, K4, K5.
    destruct Hc as [E | [E | [E | [E | E]]]]; rewrite E; cbn [Z.eqb Pos.eqb];
      cbv [riscv.Spec.CSR.lookupCSR]; cbn [Z.eqb Pos.eqb csr_get].
    - exact H2.
    - exact H1.
    - exact H3.
    - exact H4.
    - exact H5.
  Qed.
  (** Valeurs numériques des constantes de funct3 / adresses, côté Kami. *)
  Lemma c_rw : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_CSRRW) = 1.
  Proof. vm_compute; reflexivity. Qed.
  Lemma c_rs : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_CSRRS) = 2.
  Proof. vm_compute; reflexivity. Qed.
  Lemma c_rwi : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_CSRRWI) = 5.
  Proof. vm_compute; reflexivity. Qed.
  Lemma c_rsi : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_CSRRSI) = 6.
  Proof. vm_compute; reflexivity. Qed.
  Lemma c_rci : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_CSRRCI) = 7.
  Proof. vm_compute; reflexivity. Qed.

  Lemma const_f3 (m: nat) : (m < 8)%nat ->
    Zmod.unsigned (evalConstT (k := Bit 3) $m) = Z.of_nat m.
  Proof.
    intros H. do 8 (destruct m as [|m]; [vm_compute; reflexivity|]). lia.
  Qed.

  Ltac rw_f3 :=
    rewrite ?c_rw, ?c_rs, ?c_rwi, ?c_rsi, ?c_rci.

  Lemma wen_eval (inst: Word.word 32) f3 :
    bitSlice (Zmod.unsigned inst) 12 15 = f3 ->
    evalExpr (rv32CsrWen type (VI inst)) = csr_wen f3 (bitSlice (Zmod.unsigned inst) 15 20).
  Proof.
    intros Hf3.
    cbv [rv32CsrWen csr_wen]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite !isEq_Bit_eqb, funct3_unsigned, rs1_unsigned, Hf3.
    assert (E5: Zmod.unsigned (evalConstT (k := Bit 5) $0) = 0) by (vm_compute; reflexivity).
    rewrite E5. rw_f3.
    reflexivity.
  Qed.

  Definition hw_src (f3 rs1f: Z) (v1: Word.word 32) : Word.word 32 :=
    if orb (orb (Z.eqb f3 5) (Z.eqb f3 6)) (Z.eqb f3 7) then Zmod.of_Z (2 ^ 32) rs1f else v1.

  Definition hw_new (f3: Z) (old src: Word.word 32) : Word.word 32 :=
    if orb (Z.eqb f3 1) (Z.eqb f3 5) then src
    else if orb (Z.eqb f3 2) (Z.eqb f3 6) then Zmod.or old src
    else Zmod.and old (Zmod.not src).

  Lemma src_eval (inst v1: Word.word 32) f3 :
    bitSlice (Zmod.unsigned inst) 12 15 = f3 ->
    evalExpr (rv32CsrSrc type (Var type (SyntaxKind (MemTypes.Data rv32DataBytes)) v1) (VI inst))
    = hw_src f3 (bitSlice (Zmod.unsigned inst) 15 20) v1.
  Proof.
    intros Hf3.
    cbv [rv32CsrSrc hw_src]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite !isEq_Bit_eqb, funct3_unsigned, Hf3.
    rw_f3.
    destruct (orb (orb (Z.eqb f3 5) (Z.eqb f3 6)) (Z.eqb f3 7)) eqn:E; [|reflexivity].
    cbn [evalUniBit].
    rewrite kami_evalZeroExtendTrunc by (cbv [rv32DataBytes MemTypes.BitsPerByte]; lia).
    rewrite Z_of_N_wordToN, rs1_unsigned. reflexivity.
  Qed.

  Lemma new_eval (inst: Word.word 32) f3 (oe se: Expr type (SyntaxKind (MemTypes.Data rv32DataBytes))) :
    bitSlice (Zmod.unsigned inst) 12 15 = f3 ->
    evalExpr (rv32CsrNewVal type oe se (VI inst)) = hw_new f3 (evalExpr oe) (evalExpr se).
  Proof.
    intros Hf3.
    cbv [rv32CsrNewVal hw_new]. cbn [evalExpr evalUniBool evalBinBool evalBinBit evalUniBit].
    rewrite !isEq_Bit_eqb, funct3_unsigned, Hf3.
    rw_f3.
    destruct (orb (Z.eqb f3 1) (Z.eqb f3 5)); [reflexivity|].
    destruct (orb (Z.eqb f3 2) (Z.eqb f3 6)); reflexivity.
  Qed.

  Lemma read_word (x3: fullType type (SyntaxKind rv32PrivK)) st (inst: Word.word 32) :
    hw_rel x3 st -> @csr5_ok 32 st -> csr_addr_ok (bitSlice (Zmod.unsigned inst) 20 32) ->
    evalExpr (rv32CsrRead type (Var type (SyntaxKind rv32PrivK) x3) (getOffsetIE (VI inst))
              : Expr type (SyntaxKind (MemTypes.Data rv32DataBytes)))
    = Zmod.of_Z (2 ^ 32) (csr_get st (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))).
  Proof.
    intros Hrel Hok Hc.
    apply Zmod.unsigned_inj.
    pose proof (privVal_correct x3 st (Zmod.zero) (Zmod.zero) inst Hrel Hc) as H.
    pose proof (@csr_get_u32 32 eq_refl st (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32)) Hok) as Hu.
    transitivity (csr_get st (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32)));
      [exact H|].
    rewrite Zmod.unsigned_of_Z, Z.mod_small by (cbv [u32] in Hu; lia).
    reflexivity.
  Qed.

  (** Les cinq champs de [rv32PrivNext], projetés. *)
  Local Notation NW x3 v1 inst :=
    (rv32CsrNewVal type
       (rv32CsrRead type (Var type (SyntaxKind rv32PrivK) x3) (getOffsetIE (VI inst)))
       (rv32CsrSrc type (Var type (SyntaxKind (MemTypes.Data rv32DataBytes)) v1) (VI inst))
       (VI inst)).
  Local Notation FLD x3 v1 inst nm k :=
    (rv32CsrField type (getOffsetIE (VI inst)) k
       (ReadField (Kami.Lib.VectorFacts.Vector_find (Kami.Notations.fieldAccessor nm) rv32PrivStr)
                  (Var type (SyntaxKind rv32PrivK) x3))
       (NW x3 v1 inst) (rv32CsrWen type (VI inst))).

  Lemma next_1 x3 v1 pc inst :
    hw_mscratch (evalExpr (rv32PrivNext nwidth type x3 v1 pc inst))
    = evalExpr (FLD x3 v1 inst "mscratch" kcsr_MSCRATCH).
  Proof. reflexivity. Qed.
  Lemma next_2 x3 v1 pc inst :
    hw_mtvec (evalExpr (rv32PrivNext nwidth type x3 v1 pc inst))
    = evalExpr (FLD x3 v1 inst "mtvec" kcsr_MTVEC).
  Proof. reflexivity. Qed.
  Lemma next_3 x3 v1 pc inst :
    hw_mepc (evalExpr (rv32PrivNext nwidth type x3 v1 pc inst))
    = evalExpr (FLD x3 v1 inst "mepc" kcsr_MEPC).
  Proof. reflexivity. Qed.
  Lemma next_4 x3 v1 pc inst :
    hw_mcause (evalExpr (rv32PrivNext nwidth type x3 v1 pc inst))
    = evalExpr (FLD x3 v1 inst "mcause" kcsr_MCAUSE).
  Proof. reflexivity. Qed.
  Lemma next_5 x3 v1 pc inst :
    hw_mtval (evalExpr (rv32PrivNext nwidth type x3 v1 pc inst))
    = evalExpr (FLD x3 v1 inst "mtval" kcsr_MTVAL).
  Proof. reflexivity. Qed.

  Lemma field_eval (a: Expr type (SyntaxKind (Bit 12))) k (kz: Z) cur nw wen :
    Zmod.unsigned (evalConstT (k := Bit 12) $k) = kz ->
    evalExpr (rv32CsrField type a k cur nw wen)
    = if andb (evalExpr wen) (Z.eqb (Zmod.unsigned (evalExpr a)) kz) then evalExpr nw else evalExpr cur.
  Proof.
    intros K. cbv [rv32CsrField]. cbn [evalExpr evalBinBool].
    rewrite isEq_Bit_eqb, K. reflexivity.
  Qed.

  Local Notation W := (Z.of_nat nwidth).

  Lemma hw_new_eq f3 (old src: Word.word 32) :
    hw_new f3 old src = @csr_new W BW f3 old src.
  Proof.
    cbv [hw_new csr_new]. rewrite (@lnot_eq W BW eq_refl). reflexivity.
  Qed.

  Lemma hw_src_eq f3 rs1f (v1: Word.word 32) :
    hw_src f3 rs1f v1 = @csr_src W BW f3 rs1f v1.
  Proof. reflexivity. Qed.


  Lemma privNext_correct (x3: fullType type (SyntaxKind rv32PrivK)) st (v1 pc inst: Word.word 32) f3 :
    hw_rel x3 st -> @csr5_ok 32 st -> csr_addr_ok (bitSlice (Zmod.unsigned inst) 20 32) ->
    bitSlice (Zmod.unsigned inst) 0 7 = 115 -> bitSlice (Zmod.unsigned inst) 12 15 = f3 ->
    (f3 = 1 \/ f3 = 2 \/ f3 = 3 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7) ->
    hw_rel (evalExpr (rv32PrivNext nwidth type x3 v1 pc inst))
           (@csr_res_stx W BW
              (mk_csr f3 (bitSlice (Zmod.unsigned inst) 7 12) (bitSlice (Zmod.unsigned inst) 15 20)
                 (bitSlice (Zmod.unsigned inst) 20 32)) v1 st).
  Proof.
    intros Hrel Hok Hc Hop Hf3 Hf.
    pose proof (read_word x3 st inst Hrel Hok Hc) as Hold.
    pose proof (wen_eval inst f3 Hf3) as Hwen.
    pose proof (src_eval inst v1 f3 Hf3) as Hsrc.
    pose proof (csr12_unsigned inst) as H12.
    assert (K1: Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MSCRATCH) = 832) by (vm_compute; reflexivity).
    assert (K2: Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MTVEC) = 773) by (vm_compute; reflexivity).
    assert (K3: Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MEPC) = 833) by (vm_compute; reflexivity).
    assert (K4: Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MCAUSE) = 834) by (vm_compute; reflexivity).
    assert (K5: Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MTVAL) = 835) by (vm_compute; reflexivity).
    destruct Hrel as (R1 & R2 & R3 & R4 & R5).
    cbv [hw_rel].
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    1: rewrite next_1, (field_eval _ _ _ _ _ _ K1), (new_eval inst f3 _ _ Hf3), Hwen, H12, Hsrc, Hold; generalize R1; intro R.
    2: rewrite next_2, (field_eval _ _ _ _ _ _ K2), (new_eval inst f3 _ _ Hf3), Hwen, H12, Hsrc, Hold; generalize R2; intro R.
    3: rewrite next_3, (field_eval _ _ _ _ _ _ K3), (new_eval inst f3 _ _ Hf3), Hwen, H12, Hsrc, Hold; generalize R3; intro R.
    4: rewrite next_4, (field_eval _ _ _ _ _ _ K4), (new_eval inst f3 _ _ Hf3), Hwen, H12, Hsrc, Hold; generalize R4; intro R.
    5: rewrite next_5, (field_eval _ _ _ _ _ _ K5), (new_eval inst f3 _ _ Hf3), Hwen, H12, Hsrc, Hold; generalize R5; intro R.
    all: rewrite (csr_res_stx_unified f3 _ _ _ _ _ Hf).
    all: (destruct (csr_wen f3 (bitSlice (Zmod.unsigned inst) 15 20)) eqn:Ew; cbn [andb];
          [ destruct Hc as [E | [E | [E | [E | E]]]]; rewrite E; cbn [Z.eqb Pos.eqb];
            cbv [riscv.Spec.CSR.lookupCSR]; cbn [Z.eqb Pos.eqb csr_set csr_get c_mscratch c_mtvec c_mepc c_mcause c_mtval];
            match goal with
            | |- context [hw_new _ _ _] => rewrite hw_new_eq, hw_src_eq; reflexivity
            | _ => exact R
            end
          | exact R ]).
  Qed.
End HwCsr.
