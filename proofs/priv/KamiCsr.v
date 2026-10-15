(** * Instructions privilégiées : décodage et matériel Kami.

    J3b/A1.4b puis A2.1.  Deuxième moitié de T-priv : le décodage de riscv-coq pour les mots
    privilégiés, puis le lien entre les fonctions Kami [rv32Priv*] (IsaRv32.v, patch kami/0006 et
    0007) et le modèle de [CsrSpec.v] ([psem_ins]).  Ce fichier est inséré tel quel dans
    [KamiRiscvStep.v] avant [Section Equiv] (scripts/mk-priv-bridge.sh). *)

From Coq Require Import ZArith List String.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import processor.CsrSpec.
Require Import riscv.Utility.MkMachineWidth.
Require Import Kami.Syntax Kami.Semantics Kami.Ex.IsaRv32.
Require Kami.Notations Kami.Lib.VectorFacts.
Require Import Kami.Lib.Word.

Local Open Scope Z_scope.

(* >>> début de l'insertion dans KamiRiscvStep.v *)
From Stdlib Require Import Btauto.

Section DecodeCsr.

  Lemma ite_same {A} (b: bool) (x: A) : (if b then x else x) = x.
  Proof. destruct b; reflexivity. Qed.

  Lemma decode_csr (w f3: Z) :
    bitSlice w 0 7 = 115 -> bitSlice w 12 15 = f3 ->
    (f3 = 1 \/ f3 = 2 \/ f3 = 3 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7) ->
    decode RV32IM w =
    CSRInstruction (mk_csr f3 (bitSlice w 7 12) (bitSlice w 15 20) (bitSlice w 20 32)).
  Proof.
    intros Hop Hf3 Hf.
    destruct Hf as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      cbv beta iota delta [decode];
      rewrite ?Hop, ?Hf3;
      cbv -[bitSlice]; repeat rewrite ite_same; reflexivity.
  Qed.

  (** funct3 = 4 : aucun décodeur ne reconnaît le mot. *)
  Lemma decode_f3_4 (w: Z) :
    bitSlice w 0 7 = 115 -> bitSlice w 12 15 = 4 ->
    decode RV32IM w = InvalidInstruction w.
  Proof.
    intros Hop Hf3.
    cbv beta iota delta [decode];
      rewrite ?Hop, ?Hf3;
      cbv -[bitSlice]; repeat rewrite ite_same; reflexivity.
  Qed.

  Lemma decode_zero : decode RV32IM 0 = InvalidInstruction 0.
  Proof. vm_compute. reflexivity. Qed.
  Lemma decode_ecall : decode RV32IM 115 = CSRInstruction Ecall.
  Proof. vm_compute. reflexivity. Qed.
  Lemma decode_ebreak : decode RV32IM 1048691 = CSRInstruction Ebreak.
  Proof. vm_compute. reflexivity. Qed.
  Lemma decode_mret : decode RV32IM 807403635 = CSRInstruction Mret.
  Proof. vm_compute. reflexivity. Qed.
  Lemma decode_sret : decode RV32IM 270532723 = CSRInstruction Sret.
  Proof. vm_compute. reflexivity. Qed.


  (** Forme du décodage de riscv-coq pour RV32IM : le résultat est toujours une instruction I, M,
      CSR (opcode SYSTEM) ou [InvalidInstruction w]. *)
  Lemma decode_shape (w: Z) (P: Instruction -> Prop) :
    (forall i, P (IInstruction i)) -> (forall m, P (MInstruction m)) ->
    (forall c, bitSlice w 0 7 = 115 -> P (CSRInstruction c)) -> P (InvalidInstruction w) ->
    P (decode RV32IM w).
  Proof.
    intros HI HM HC HV.
    cbv beta iota delta [decode]. cbn -[bitSlice].
    match goal with |- context [isValidCSR ?d] =>
      assert (HCv: isValidCSR d = true -> bitSlice w 0 7 = 115);
      [ intros Hv; destruct (Z.eqb_spec (bitSlice w 0 7) 115) as [e | ne]; [exact e | exfalso];
        assert (Hn: Z.eqb (bitSlice w 0 7) opcode_SYSTEM = false) by (apply Z.eqb_neq; exact ne);
        rewrite Hn in Hv; cbn in Hv; discriminate Hv
      | generalize d, HCv; clear HCv ] end.
    match goal with |- context [isValidM ?d] => generalize d end.
    match goal with |- context [isValidI ?d] => generalize d end.
    intros dI dM dC HCv.
    destruct (isValidI dI) eqn:E1; destruct (isValidM dM) eqn:E2; destruct (isValidCSR dC) eqn:E3;
      cbn;
      repeat match goal with |- context [Z.gtb (Z.of_nat ?n) 1] =>
        let e := eval compute in (Z.gtb (Z.of_nat n) 1) in change (Z.gtb (Z.of_nat n) 1) with e end;
      cbn; auto.
  Qed.

  Lemma decode_csr_op (w: Z) ci : decode RV32IM w = CSRInstruction ci -> bitSlice w 0 7 = 115.
  Proof.
    intros H. revert H.
    apply (decode_shape w (fun ins => ins = CSRInstruction ci -> bitSlice w 0 7 = 115));
      cbn; intros; try discriminate; assumption.
  Qed.

  Lemma decode_invalid_arg (w i: Z) : decode RV32IM w = InvalidInstruction i -> i = w.
  Proof.
    intros H. revert H.
    apply (decode_shape w (fun ins => ins = InvalidInstruction i -> i = w));
      cbn; intros; try discriminate; congruence.
  Qed.

  Lemma decode_cases (w: Z) :
    (exists i, decode RV32IM w = IInstruction i) \/ (exists m, decode RV32IM w = MInstruction m) \/
    (exists c, decode RV32IM w = CSRInstruction c) \/ decode RV32IM w = InvalidInstruction w.
  Proof.
    set (D := decode RV32IM w).
    apply (decode_shape w (fun ins => (exists i, ins = IInstruction i) \/ (exists m, ins = MInstruction m) \/
              (exists c, ins = CSRInstruction c) \/ ins = InvalidInstruction w));
      intros; eauto 8.
  Qed.

  Definition sysD (rd rs1 rs2 f7 f12: Z) : InstructionCSR :=
    if andb (Z.eqb rd 0) (Z.eqb f7 funct7_SFENCE_VMA) then Sfence_vma rs1 rs2
    else if andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_ECALL)) then Ecall
    else if andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_EBREAK)) then Ebreak
    else if andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_URET)) then Uret
    else if andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_SRET)) then Sret
    else if andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_MRET)) then Mret
    else if andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_WFI)) then Wfi
    else InvalidCSR.

  Lemma decode_sys0 (w: Z) :
    bitSlice w 0 7 = 115 -> bitSlice w 12 15 = 0 ->
    decode RV32IM w =
      (let D := sysD (bitSlice w 7 12) (bitSlice w 15 20) (bitSlice w 20 25) (bitSlice w 25 32) (bitSlice w 20 32) in
       if isValidCSR D then CSRInstruction D else InvalidInstruction w).
  Proof.
    intros Hop Hf3.
    cbv beta iota delta [decode];
      rewrite ?Hop, ?Hf3;
      cbn -[bitSlice]. unfold sysD.
    match goal with |- context [isValidCSR ?d] => generalize d as D end.
    intros D. destruct (isValidCSR D); cbn; reflexivity.
  Qed.

  Lemma ex3 rd rs1 f12 k :
    andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 k)) = true -> rd = 0 /\ rs1 = 0 /\ f12 = k.
  Proof.
    intros H. repeat rewrite Bool.andb_true_iff in H. repeat rewrite Z.eqb_eq in H. tauto.
  Qed.

  Lemma sysD_cases rd rs1 rs2 f7 f12 c :
    sysD rd rs1 rs2 f7 f12 = c ->
    (c = Sfence_vma rs1 rs2) \/ (c = Ecall /\ rd = 0 /\ rs1 = 0 /\ f12 = 0) \/
    (c = Ebreak /\ rd = 0 /\ rs1 = 0 /\ f12 = 1) \/ c = Uret \/
    (c = Sret /\ rd = 0 /\ rs1 = 0 /\ f12 = 258) \/ (c = Mret /\ rd = 0 /\ rs1 = 0 /\ f12 = 770) \/
    c = Wfi \/ c = InvalidCSR.
  Proof.
    unfold sysD. intros <-.
    destruct (andb (Z.eqb rd 0) (Z.eqb f7 funct7_SFENCE_VMA)) eqn:E1; [left; reflexivity |].
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_ECALL))) eqn:E2.
    { right; left. exact (conj eq_refl (ex3 _ _ _ _ E2)). }
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_EBREAK))) eqn:E3.
    { right; right; left. exact (conj eq_refl (ex3 _ _ _ _ E3)). }
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_URET))) eqn:E4.
    { right; right; right; left. reflexivity. }
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_SRET))) eqn:E5.
    { right; right; right; right; left. exact (conj eq_refl (ex3 _ _ _ _ E5)). }
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_MRET))) eqn:E6.
    { right; right; right; right; right; left. exact (conj eq_refl (ex3 _ _ _ _ E6)). }
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_WFI))) eqn:E7.
    { right; right; right; right; right; right; left. reflexivity. }
    right; right; right; right; right; right; right. reflexivity.
  Qed.

  (** Un mot SYSTEM que le matériel ne juge pas privilégié et que le décodage lit comme une
      instruction CSR est un [uret], un [wfi] ou un [sfence.vma]. *)
  Lemma decode_csr_nonpriv_aux (w: Z) ci :
    bitSlice w 0 7 = 115 -> bitSlice w 12 15 = 0 ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) 0)) = false ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) 1)) = false ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) 770)) = false ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) 258)) = false ->
    decode RV32IM w = CSRInstruction ci ->
    ci = Uret \/ ci = Wfi \/ exists a b, ci = Sfence_vma a b.
  Proof.
    intros Hop Hf3 N0 N1 N770 N258 Hd.
    rewrite (decode_sys0 w Hop Hf3) in Hd. cbv zeta in Hd.
    destruct (isValidCSR (sysD _ _ _ _ _)) eqn:Hv; [| discriminate Hd].
    injection Hd as Hd.
    destruct (sysD_cases _ _ _ _ _ _ Hd) as [E | [E | [E | [E | [E | [E | [E | E]]]]]]].
    - right; right. eexists; eexists; exact E.
    - destruct E as [E1 [E2 [E3 E4]]]. exfalso. rewrite E2, E3, E4 in N0. cbn in N0. discriminate N0.
    - destruct E as [E1 [E2 [E3 E4]]]. exfalso. rewrite E2, E3, E4 in N1. cbn in N1. discriminate N1.
    - left. exact E.
    - destruct E as [E1 [E2 [E3 E4]]]. exfalso. rewrite E2, E3, E4 in N258. cbn in N258. discriminate N258.
    - destruct E as [E1 [E2 [E3 E4]]]. exfalso. rewrite E2, E3, E4 in N770. cbn in N770. discriminate N770.
    - right; left. exact E.
    - rewrite Hd, E in Hv. discriminate Hv.
  Qed.

  (** Un mot d'opcode SYSTEM se décode en instruction CSR ou n'est pas valide. *)
  Lemma decode_op115 (w: Z) :
    bitSlice w 0 7 = 115 ->
    (exists c, decode RV32IM w = CSRInstruction c) \/ decode RV32IM w = InvalidInstruction w.
  Proof.
    intros Hop.
    cbv beta iota delta [decode]; rewrite ?Hop; cbn -[bitSlice].
    match goal with |- context [isValidCSR ?d] => generalize d as D end.
    intros D. destruct (isValidCSR D); cbn;
      repeat match goal with |- context [Z.gtb (Z.of_nat ?n) 1] =>
        let e := eval compute in (Z.gtb (Z.of_nat n) 1) in change (Z.gtb (Z.of_nat n) 1) with e end;
      cbn; eauto.
  Qed.
End DecodeCsr.

Section HwEval.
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

  Lemma rd_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (getRdE (VI inst))) = bitSlice (Zmod.unsigned inst) 7 12.
  Proof. cbv [getRdE]. field_tac. Qed.

  Lemma rs1_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (getRs1E (VI inst))) = bitSlice (Zmod.unsigned inst) 15 20.
  Proof. cbv [getRs1E]. field_tac. Qed.

  Lemma csr12_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (getOffsetIE (VI inst))) = bitSlice (Zmod.unsigned inst) 20 32.
  Proof. cbv [getOffsetIE]. field_tac. Qed.

  Lemma bit28_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (UniBit (ConstExtract 28 1 3) (VI inst))) = bitSlice (Zmod.unsigned inst) 28 29.
  Proof. field_tac. Qed.

  Lemma hi2_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (UniBit (ConstExtract 30 2 0) (VI inst))) = bitSlice (Zmod.unsigned inst) 30 32.
  Proof. field_tac. Qed.

  (** Champs lus par la légalité d'un mot (A2.3). *)
  Lemma funct7_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (getFunct7E (VI inst))) = bitSlice (Zmod.unsigned inst) 25 32.
  Proof. cbv [getFunct7E]. field_tac. Qed.

  Lemma funct6_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (getFunct6E (VI inst))) = bitSlice (Zmod.unsigned inst) 26 32.
  Proof. cbv [getFunct6E]. field_tac. Qed.

  Lemma hishamt_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (getHiShamtE (VI inst))) = bitSlice (Zmod.unsigned inst) 25 26.
  Proof. cbv [getHiShamtE]. field_tac. Qed.

  Lemma msb4_unsigned (inst: Word.word 32) :
    Zmod.unsigned (evalUniBit (ConstExtract 28 4 0) inst) = bitSlice (Zmod.unsigned inst) 28 32.
  Proof. field_tac. Qed.

End HwEval.

Section HwModel.
  Local Notation nwidth := (Z.to_nat width).
  Local Notation VI := (Var type (SyntaxKind (MemTypes.Data rv32InstBytes))).

  (** Le registre privilégié de Kami (une structure de neuf champs) représente un [HW] et un mode. *)
  Definition hf1 (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 := x Fin.F1.
  Definition hf2 (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 := x (Fin.FS Fin.F1).
  Definition hf3 (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 := x (Fin.FS (Fin.FS Fin.F1)).
  Definition hf4 (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    x (Fin.FS (Fin.FS (Fin.FS Fin.F1))).
  Definition hf5 (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))).
  Definition hf6 (x: fullType type (SyntaxKind rv32PrivK)) : bool :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1))))).
  Definition hf7 (x: fullType type (SyntaxKind rv32PrivK)) : bool :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))))).
  Definition hf8 (x: fullType type (SyntaxKind rv32PrivK)) : bool :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1))))))).
  Definition hf9 (x: fullType type (SyntaxKind rv32PrivK)) : bool :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))))))).

  Definition hw_rel (x: fullType type (SyntaxKind rv32PrivK)) (h: HW) (md: PrivMode) : Prop :=
    Zmod.unsigned (hf1 x) = h_mscratch h /\ Zmod.unsigned (hf2 x) = h_mtvec h /\
    Zmod.unsigned (hf3 x) = h_mepc h /\ Zmod.unsigned (hf4 x) = h_mcause h /\
    Zmod.unsigned (hf5 x) = h_mtval h /\
    h_mie h = (if hf6 x then 1 else 0) /\ h_mpie h = (if hf7 x then 1 else 0) /\
    h_mpp h = (if hf8 x then 3 else 0) /\ md = (if hf9 x then User else Machine).

  (** Constantes numériques côté Kami. *)
  Lemma k_sys : Zmod.unsigned (evalConstT (k := Bit 7) $kopcode_SYSTEM) = 115.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_op0 : Zmod.unsigned (evalConstT (k := Bit 7) $0) = 0.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_f30 : Zmod.unsigned (evalConstT (k := Bit 3) $0) = 0.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_r50 : Zmod.unsigned (evalConstT (k := Bit 5) $0) = 0.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_w0 : Zmod.unsigned (evalConstT (k := Bit 32) $0) = 0.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_b1 : Zmod.unsigned (evalConstT (k := Bit 1) $1) = 1.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_b2_3 : Zmod.unsigned (evalConstT (k := Bit 2) $3) = 3.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_832 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MSCRATCH) = 832.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_773 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MTVEC) = 773.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_833 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MEPC) = 833.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_834 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MCAUSE) = 834.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_835 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MTVAL) = 835.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_3860 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MHARTID) = 3860.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_3072 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_CYCLE) = 3072.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_3073 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_TIME) = 3073.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_3074 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_INSTRET) = 3074.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_0 : Zmod.unsigned (evalConstT (k := Bit 12) $0) = 0.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_1 : Zmod.unsigned (evalConstT (k := Bit 12) $1) = 1.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_770 : Zmod.unsigned (evalConstT (k := Bit 12) $770) = 770.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_258 : Zmod.unsigned (evalConstT (k := Bit 12) $258) = 258.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_2 : Zmod.unsigned (evalConstT (k := Bit 12) $2) = 2.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_261 : Zmod.unsigned (evalConstT (k := Bit 12) $261) = 261.
  Proof. vm_compute; reflexivity. Qed.

  (** Constantes de la légalité d'un mot (A2.3). *)
  Lemma k_f31 : Zmod.unsigned (evalConstT (k := Bit 3) $1) = 1.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_f34 : Zmod.unsigned (evalConstT (k := Bit 3) $4) = 4.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_f35 : Zmod.unsigned (evalConstT (k := Bit 3) $5) = 5.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_f60 : Zmod.unsigned (evalConstT (k := Bit 6) $0) = 0.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_f616 : Zmod.unsigned (evalConstT (k := Bit 6) $16) = 16.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_b10 : Zmod.unsigned (evalConstT (k := Bit 1) $0) = 0.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_b40 : Zmod.unsigned (evalConstT (k := Bit 4) $0) = 0.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_f71 : Zmod.unsigned (evalConstT (k := Bit 7) $1) = 1.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_f732 : Zmod.unsigned (evalConstT (k := Bit 7) $32) = 32.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_f79 : Zmod.unsigned (evalConstT (k := Bit 7) $9) = 9.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_opld : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_LOAD) = 3.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_opst : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_STORE) = 35.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_oplui : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_LUI) = 55.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_opauipc : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_AUIPC) = 23.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_opimm : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_OP_IMM) = 19.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_opop : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_OP) = 51.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_opmisc : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.kopcode_MISC_MEM) = 15.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_opjal : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_JAL) = 111.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_opjalr : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_JALR) = 103.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_opbr : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_BRANCH) = 99.
  Proof. vm_compute; reflexivity. Qed.

  (** Le modèle entier des conditions matérielles. *)
  Definition m_isCsr (w: Z) : bool :=
    andb (Z.eqb (bitSlice w 0 7) 115)
         (andb (negb (Z.eqb (bitSlice w 12 15) 0)) (negb (Z.eqb (bitSlice w 12 15) 4))).
  Definition m_isSys (w c: Z) : bool :=
    andb (andb (andb (andb (Z.eqb (bitSlice w 0 7) 115) (Z.eqb (bitSlice w 12 15) 0))
                     (Z.eqb (bitSlice w 7 12) 0)) (Z.eqb (bitSlice w 15 20) 0)) (Z.eqb (bitSlice w 20 32) c).
  (** Un mot est privilégié pour le matériel : Zicsr, ecall, ebreak, mret, sret, ou illégal
      ([m_ill] de DecodeValid.v : ni valide ni d'opcode LOAD, STORE ou BRANCH). *)
  Definition m_isP (w: Z) : bool :=
    orb (orb (orb (orb (m_isCsr w) (m_isSys w 0)) (m_isSys w 1)) (orb (m_isSys w 770) (m_isSys w 258)))
        (m_ill w).
  Definition m_wen (w: Z) : bool :=
    orb (orb (Z.eqb (bitSlice w 12 15) 1) (Z.eqb (bitSlice w 12 15) 5)) (negb (Z.eqb (bitSlice w 15 20) 0)).
  Definition m_csrTrap (um: bool) (w: Z) : bool :=
    andb (m_isCsr w)
         (orb (orb (orb (orb (andb um (Z.eqb (bitSlice w 28 29) 1))
                             (andb (Z.eqb (bitSlice w 30 32) 3) (m_wen w)))
                        (Z.eqb (bitSlice w 20 32) 3072)) (Z.eqb (bitSlice w 20 32) 3073))
              (Z.eqb (bitSlice w 20 32) 3074)).
  Definition m_trap (um: bool) (w: Z) : bool :=
    orb (orb (orb (orb (orb (m_csrTrap um w) (m_isSys w 0)) (m_isSys w 1)) (m_isSys w 258))
             (m_ill w)) (andb (m_isSys w 770) um).

  Ltac ev :=
    cbn [evalExpr evalUniBool evalBinBool evalBinBit evalUniBit];
    rewrite ?isEq_Bit_eqb;
    (* l'ordre compte : les champs de ConstExtract proches (hishamt, msb4, bit28) se confondent à
       l'unification et la font exploser s'ils sont tentés avant que les autres soient réécrits *)
    rewrite ?funct7_unsigned, ?funct6_unsigned, ?hishamt_unsigned, ?msb4_unsigned, ?opcode_unsigned,
      ?funct3_unsigned, ?rd_unsigned, ?rs1_unsigned, ?csr12_unsigned, ?bit28_unsigned, ?hi2_unsigned;
    rewrite ?k_sys, ?k_op0, ?k_f30, ?k_r50, ?k_w0, ?k_b1, ?k_b2_3, ?k_c12_0, ?k_c12_1, ?k_c12_770,
      ?k_c12_258, ?k_c12_3072, ?k_c12_3073, ?k_c12_3074, ?k_c12_2, ?k_c12_261, ?k_f31, ?k_f34, ?k_f35,
      ?k_f60, ?k_f616, ?k_b10, ?k_b40, ?k_f71, ?k_f732, ?k_f79, ?k_opld, ?k_opst, ?k_oplui, ?k_opauipc,
      ?k_opimm, ?k_opop, ?k_opmisc, ?k_opjal, ?k_opjalr, ?k_opbr;
    reflexivity.

  (** Variante pour les lemmes de légalité : sans [evalUniBit] (pour ne pas évaluer [ConstExtract 28 4 0]
      en [split2 ...]) ; elle suppose [Keyed Unification] désactivé (le mode « clé » tente des
      unifications entre champs voisins dont la conversion de repli est exponentielle). *)
  Ltac evl :=
    cbn [evalExpr evalUniBool evalBinBool evalBinBit];
    rewrite ?isEq_Bit_eqb;
    rewrite ?funct7_unsigned, ?funct6_unsigned, ?hishamt_unsigned, ?msb4_unsigned, ?opcode_unsigned,
      ?funct3_unsigned, ?rd_unsigned, ?rs1_unsigned, ?csr12_unsigned;
    rewrite ?k_sys, ?k_op0, ?k_f30, ?k_r50, ?k_c12_0, ?k_c12_1, ?k_c12_770,
      ?k_c12_258, ?k_c12_2, ?k_c12_261, ?k_f31, ?k_f34, ?k_f35,
      ?k_f60, ?k_f616, ?k_b10, ?k_b40, ?k_f71, ?k_f732, ?k_f79, ?k_opld, ?k_opst, ?k_oplui, ?k_opauipc,
      ?k_opimm, ?k_opop, ?k_opmisc, ?k_opjal, ?k_opjalr, ?k_opbr;
    reflexivity.

  Lemma ev_isCsr (inst: Word.word 32) :
    evalExpr (rv32IsCsr type (VI inst)) = m_isCsr (Zmod.unsigned inst).
  Proof. cbv [rv32IsCsr m_isCsr]. ev. Qed.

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

  Ltac ev_sys :=
    cbv [rv32IsEcall rv32IsEbreak rv32IsMret rv32IsSret rv32IsSys m_isSys];
    cbn [evalExpr evalUniBool evalBinBool evalBinBit evalUniBit];
    rewrite !isEq_Bit_eqb, opcode_unsigned, funct3_unsigned, rd_unsigned, rs1_unsigned, csr12_unsigned;
    rewrite k_sys, k_f30, k_r50;
    first [rewrite k_c12_0 | rewrite k_c12_1 | rewrite k_c12_770 | rewrite k_c12_258];
    reflexivity.

  Lemma ev_ecall (inst: Word.word 32) :
    evalExpr (rv32IsEcall type (VI inst)) = m_isSys (Zmod.unsigned inst) 0.
  Proof. ev_sys. Qed.
  Lemma ev_ebreak (inst: Word.word 32) :
    evalExpr (rv32IsEbreak type (VI inst)) = m_isSys (Zmod.unsigned inst) 1.
  Proof. ev_sys. Qed.
  Lemma ev_mret (inst: Word.word 32) :
    evalExpr (rv32IsMret type (VI inst)) = m_isSys (Zmod.unsigned inst) 770.
  Proof. ev_sys. Qed.
  Lemma ev_sret (inst: Word.word 32) :
    evalExpr (rv32IsSret type (VI inst)) = m_isSys (Zmod.unsigned inst) 258.
  Proof. ev_sys. Qed.
  Local Unset Keyed Unification.
  (** La légalité, par morceaux (chaque morceau est une petite expression : les réécritures restent
      rapides). *)
  Lemma ev_opimmok (inst: Word.word 32) :
    evalExpr (rv32OpImmOk type (VI inst))
    = m_opimm (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 26 32)
              (bitSlice (Zmod.unsigned inst) 25 26).
  Proof. cbv [rv32OpImmOk m_opimm]. evl. Qed.

  Lemma ev_opok (inst: Word.word 32) :
    evalExpr (rv32OpOk type (VI inst))
    = m_op (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 25 32).
  Proof. cbv [rv32OpOk m_op]. evl. Qed.

  Lemma ev_miscok (inst: Word.word 32) :
    evalExpr (rv32MiscOk type (VI inst))
    = m_misc (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 7 12)
             (bitSlice (Zmod.unsigned inst) 15 20) (bitSlice (Zmod.unsigned inst) 28 32)
             (bitSlice (Zmod.unsigned inst) 20 32).
  Proof. cbv [rv32MiscOk m_misc]. evl. Qed.

  Lemma ev_sysok (inst: Word.word 32) :
    evalExpr (rv32SysOk type (VI inst))
    = m_sys (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 7 12)
            (bitSlice (Zmod.unsigned inst) 15 20) (bitSlice (Zmod.unsigned inst) 25 32)
            (bitSlice (Zmod.unsigned inst) 20 32).
  Proof. cbv [rv32SysOk m_sys m_sysf0]. evl. Qed.

  Lemma ev_ill (inst: Word.word 32) :
    evalExpr (rv32IsIllegal type (VI inst)) = m_ill (Zmod.unsigned inst).
  Proof.
    cbv [rv32IsIllegal rv32Legal m_ill m_legal]. cbv zeta.
    cbn [evalExpr evalUniBool evalBinBool].
    rewrite ev_opimmok, ev_opok, ev_miscok, ev_sysok.
    evl.
  Qed.
  Local Set Keyed Unification.

  Lemma ev_wen (inst: Word.word 32) :
    evalExpr (rv32CsrWen type (VI inst)) = m_wen (Zmod.unsigned inst).
  Proof.
    cbv [rv32CsrWen m_wen]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite !isEq_Bit_eqb, funct3_unsigned, rs1_unsigned, k_r50.
    rewrite c_rw, c_rwi. reflexivity.
  Qed.

  Lemma ev_privIs x3 v1 pc inst :
    evalExpr (rv32PrivIs nwidth type x3 v1 v1 pc inst) = m_isP (Zmod.unsigned inst).
  Proof.
    cbv [rv32PrivIs m_isP]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite ev_isCsr, ev_ecall, ev_ebreak, ev_mret, ev_sret, ev_ill. reflexivity.
  Qed.

  Lemma ev_privIs_false x3 v1 pc inst :
    m_isP (Zmod.unsigned inst) = false ->
    evalExpr (rv32PrivIs nwidth type x3 v1 v1 pc inst) = false.
  Proof. intros H. rewrite ev_privIs. exact H. Qed.

  Lemma ev_csrTrap x3 inst :
    evalExpr (rv32CsrTrap type (Var type (SyntaxKind rv32PrivK) x3) (VI inst))
    = m_csrTrap (hf9 x3) (Zmod.unsigned inst).
  Proof.
    cbv [rv32CsrTrap m_csrTrap]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite ev_isCsr, ev_wen.
    rewrite !isEq_Bit_eqb, bit28_unsigned, hi2_unsigned, csr12_unsigned.
    rewrite k_b1, k_b2_3, k_c12_3072, k_c12_3073, k_c12_3074.
    reflexivity.
  Qed.

  Lemma ev_trap x3 inst :
    evalExpr (rv32TrapNow type (Var type (SyntaxKind rv32PrivK) x3) (VI inst))
    = m_trap (hf9 x3) (Zmod.unsigned inst).
  Proof.
    cbv [rv32TrapNow m_trap]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite ev_csrTrap, ev_ecall, ev_ebreak, ev_sret, ev_ill, ev_mret.
    reflexivity.
  Qed.

  Definition m_read3 (x: fullType type (SyntaxKind rv32PrivK)) (a: Z) : Word.word 32 :=
    if Z.eqb a 832 then hf1 x else if Z.eqb a 773 then hf2 x else if Z.eqb a 833 then hf3 x
    else if Z.eqb a 834 then hf4 x else if Z.eqb a 835 then hf5 x
    else if Z.eqb a 3860 then Zmod.zero else Zmod.not Zmod.zero.

  Lemma ev_read x inst :
    evalExpr (rv32CsrRead type (Var type (SyntaxKind rv32PrivK) x) (getOffsetIE (VI inst)))
    = m_read3 x (bitSlice (Zmod.unsigned inst) 20 32).
  Proof.
    cbv [rv32CsrRead m_read3]. cbn [evalExpr evalUniBool evalBinBool evalUniBit].
    rewrite !isEq_Bit_eqb, csr12_unsigned.
    rewrite k_c12_832, k_c12_773, k_c12_833, k_c12_834, k_c12_835, k_c12_3860.
    reflexivity.
  Qed.

  Lemma ev_privVal x3 v1 rdOld pc inst :
    evalExpr (rv32PrivVal nwidth type x3 v1 v1 rdOld pc inst)
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then rdOld
      else m_read3 x3 (bitSlice (Zmod.unsigned inst) 20 32).
  Proof.
    cbv [rv32PrivVal]. cbn [evalExpr].
    rewrite ev_trap, ev_read. destruct (m_trap _ _); reflexivity.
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
    rewrite c_rwi, c_rsi, c_rci.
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
    rewrite c_rw, c_rwi, c_rs, c_rsi.
    destruct (orb (Z.eqb f3 1) (Z.eqb f3 5)); [reflexivity|].
    destruct (orb (Z.eqb f3 2) (Z.eqb f3 6)); reflexivity.
  Qed.

  Lemma field_eval (a: Expr type (SyntaxKind (Bit 12))) k (kz: Z) cur nw wen :
    Zmod.unsigned (evalConstT (k := Bit 12) $k) = kz ->
    evalExpr (rv32CsrField type a k cur nw wen)
    = if andb (evalExpr wen) (Z.eqb (Zmod.unsigned (evalExpr a)) kz) then evalExpr nw else evalExpr cur.
  Proof.
    intros K. cbv [rv32CsrField]. cbn [evalExpr evalBinBool].
    rewrite isEq_Bit_eqb, K. reflexivity.
  Qed.

  Local Notation XS x := (Var type (SyntaxKind rv32PrivK) x).
  Local Notation RF nm x := (ReadField (Kami.Lib.VectorFacts.Vector_find (Kami.Notations.fieldAccessor nm) rv32PrivStr) (XS x)).

  (** Les neuf champs de [rv32PrivNext], projetés. *)
  Lemma nx1 x3 v1 pc inst :
    hf1 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxMscratch type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx2 x3 v1 pc inst :
    hf2 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxMtvec type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx3 x3 v1 pc inst :
    hf3 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxMepc nwidth type (Var type (SyntaxKind (Pc nwidth)) pc) (XS x3)
                  (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx4 x3 v1 pc inst :
    hf4 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxMcause type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx5 x3 v1 pc inst :
    hf5 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxMtval type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx6 x3 v1 pc inst :
    hf6 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) = evalExpr (rv32NxMie type (XS x3) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx7 x3 v1 pc inst :
    hf7 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) = evalExpr (rv32NxMpie type (XS x3) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx8 x3 v1 pc inst :
    hf8 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) = evalExpr (rv32NxMppm type (XS x3) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx9 x3 v1 pc inst :
    hf9 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) = evalExpr (rv32NxUmode type (XS x3) (VI inst)).
  Proof. reflexivity. Qed.

  Definition m_nw (x3: fullType type (SyntaxKind rv32PrivK)) (v1: Word.word 32) (w: Z) : Word.word 32 :=
    hw_new (bitSlice w 12 15) (m_read3 x3 (bitSlice w 20 32)) (hw_src (bitSlice w 12 15) (bitSlice w 15 20) v1).

  Lemma ev_nw x3 v1 inst :
    evalExpr (rv32CsrNw type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst))
    = m_nw x3 v1 (Zmod.unsigned inst).
  Proof.
    cbv [rv32CsrNw m_nw].
    rewrite (new_eval inst (bitSlice (Zmod.unsigned inst) 12 15) _ _ eq_refl).
    rewrite (src_eval inst v1 _ eq_refl), ev_read. reflexivity.
  Qed.

  Local Notation EV1 e := (evalExpr e).

  Lemma ev_mask : evalExpr (rv32Mask type) = Zmod.not (evalConstT (k := Bit 32) $3).
  Proof. reflexivity. Qed.

  (** Les neuf champs, côté modèle. *)
  Definition m_fld (x3: fullType type (SyntaxKind rv32PrivK)) (w: Z) (k: Z) (cur nw: Word.word 32) : Word.word 32 :=
    if m_trap (hf9 x3) w then cur
    else if m_isSys w 770 then cur
    else if andb (m_wen w) (Z.eqb (bitSlice w 20 32) k) then nw else cur.

  Lemma ev_nx1 x3 v1 pc inst :
    hf1 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = m_fld x3 (Zmod.unsigned inst) 832 (hf1 x3) (m_nw x3 v1 (Zmod.unsigned inst)).
  Proof.
    rewrite nx1. cbv [rv32NxMscratch m_fld]. cbn [evalExpr].
    rewrite ev_trap, ev_mret.
    rewrite (field_eval _ _ 832 _ _ _ k_c12_832), ev_nw, ev_wen, csr12_unsigned.
    reflexivity.
  Qed.

  Lemma ev_nx2 x3 v1 pc inst :
    hf2 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = m_fld x3 (Zmod.unsigned inst) 773 (hf2 x3) (m_nw x3 v1 (Zmod.unsigned inst)).
  Proof.
    rewrite nx2. cbv [rv32NxMtvec m_fld]. cbn [evalExpr].
    rewrite ev_trap, ev_mret.
    rewrite (field_eval _ _ 773 _ _ _ k_c12_773), ev_nw, ev_wen, csr12_unsigned.
    reflexivity.
  Qed.

  Lemma ev_nx4 x3 v1 pc inst :
    hf4 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst)
      then (if m_isSys (Zmod.unsigned inst) 0 then (if hf9 x3 then evalConstT (k := Bit 32) $8 else evalConstT (k := Bit 32) $11)
            else if m_isSys (Zmod.unsigned inst) 1 then evalConstT (k := Bit 32) $3 else evalConstT (k := Bit 32) $2)
      else if m_isSys (Zmod.unsigned inst) 770 then hf4 x3
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 834)
           then m_nw x3 v1 (Zmod.unsigned inst) else hf4 x3.
  Proof.
    rewrite nx4. cbv [rv32NxMcause rv32Cause]. cbn [evalExpr].
    rewrite ev_trap, ev_mret, ev_ecall, ev_ebreak.
    rewrite (field_eval _ _ 834 _ _ _ k_c12_834), ev_nw, ev_wen, csr12_unsigned.
    reflexivity.
  Qed.

  Lemma ev_nx5 x3 v1 pc inst :
    hf5 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst)
      then (if m_ill (Zmod.unsigned inst) then inst else evalConstT (k := Bit 32) $0)
      else if m_isSys (Zmod.unsigned inst) 770 then hf5 x3
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 835)
           then m_nw x3 v1 (Zmod.unsigned inst) else hf5 x3.
  Proof.
    rewrite nx5. cbv [rv32NxMtval]. cbn [evalExpr].
    rewrite ev_trap, ev_mret, ev_ill.
    rewrite (field_eval _ _ 835 _ _ _ k_c12_835), ev_nw, ev_wen, csr12_unsigned.
    reflexivity.
  Qed.

  Lemma ev_nx6 x3 v1 pc inst :
    hf6 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then false
      else if m_isSys (Zmod.unsigned inst) 770 then hf7 x3 else hf6 x3.
  Proof.
    rewrite nx6. cbv [rv32NxMie]. cbn [evalExpr]. rewrite ev_trap, ev_mret. reflexivity.
  Qed.
  Lemma ev_nx7 x3 v1 pc inst :
    hf7 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then hf6 x3
      else if m_isSys (Zmod.unsigned inst) 770 then true else hf7 x3.
  Proof.
    rewrite nx7. cbv [rv32NxMpie]. cbn [evalExpr]. rewrite ev_trap, ev_mret. reflexivity.
  Qed.
  Lemma ev_nx8 x3 v1 pc inst :
    hf8 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then negb (hf9 x3)
      else if m_isSys (Zmod.unsigned inst) 770 then false else hf8 x3.
  Proof.
    rewrite nx8. cbv [rv32NxMppm]. cbn [evalExpr evalUniBool]. rewrite ev_trap, ev_mret. reflexivity.
  Qed.
  Lemma ev_nx9 x3 v1 pc inst :
    hf9 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then false
      else if m_isSys (Zmod.unsigned inst) 770 then negb (hf8 x3) else hf9 x3.
  Proof.
    rewrite nx9. cbv [rv32NxUmode]. cbn [evalExpr evalUniBool]. rewrite ev_trap, ev_mret. reflexivity.
  Qed.

  Definition K3 : Word.word 32 := evalConstT (k := Bit 32) $3.

  Lemma ev_nx3 x3 v1 pc inst :
    hf3 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then Zmod.and pc (Zmod.not K3)
      else if m_isSys (Zmod.unsigned inst) 770 then hf3 x3
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 833)
           then Zmod.and (m_nw x3 v1 (Zmod.unsigned inst)) (Zmod.not K3) else hf3 x3.
  Proof.
    rewrite nx3. cbv [rv32NxMepc rv32Mask]. cbn [evalExpr evalUniBit evalBinBit].
    rewrite ev_trap, ev_mret.
    rewrite (field_eval _ _ 833 _ _ _ k_c12_833). cbn [evalExpr evalUniBit evalBinBit].
    rewrite ev_nw, ev_wen, csr12_unsigned.
    rewrite kami_evalZeroExtendTrunc_32. reflexivity.
  Qed.

  Lemma ev_privNpc x3 v1 pc inst :
    evalExpr (rv32PrivNpc nwidth type x3 v1 v1 pc inst)
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then Zmod.and (hf2 x3) (Zmod.not K3)
      else if m_isSys (Zmod.unsigned inst) 770 then hf3 x3
      else (pc ^+ $4).
  Proof.
    cbv [rv32PrivNpc]. cbn [evalExpr evalUniBit evalBinBit].
    rewrite ev_trap, ev_mret.
    destruct (m_trap _ _).
    - rewrite kami_evalZeroExtendTrunc_32. reflexivity.
    - destruct (m_isSys _ _); [rewrite kami_evalZeroExtendTrunc_32 |]; reflexivity.
  Qed.

End HwModel.

(** * Table des classes d'adresses CSR (vérification exhaustive sur 4096 adresses) *)
Section ClassTable.

  Definition ccls_tag (c: ccls) : Z :=
    match c with CFive => 0 | CTrap => 1 | CZero => 2 | COnes => 3 | CFree => 4 end.

  Definition five_addr (a: Z) : bool :=
    orb (orb (orb (orb (Z.eqb a 773) (Z.eqb a 832)) (Z.eqb a 833)) (Z.eqb a 834)) (Z.eqb a 835).
  Definition trap_addr (a: Z) : bool :=
    orb (orb (Z.eqb a 3072) (Z.eqb a 3073)) (Z.eqb a 3074).

  (** Ce que le matériel suppose de la table de la spécification. *)
  Definition class_ok (a: Z) : bool :=
    let t := ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a)) in
    andb (andb (Bool.eqb (Z.eqb t 0) (five_addr a))
               (Bool.eqb (Z.eqb t 1) (trap_addr a)))
         (andb (Bool.eqb (Z.eqb t 2) (Z.eqb a 3860))
               (Bool.eqb (orb (Z.eqb t 3) (Z.eqb t 4))
                         (negb (orb (orb (five_addr a) (trap_addr a)) (Z.eqb a 3860))))).

  Lemma class_table : forall a, 0 <= a < 4096 -> class_ok a = true.
  Proof.
    assert (H: forallb class_ok (map Z.of_nat (seq 0 4096)) = true) by (vm_compute; reflexivity).
    intros a Ha. rewrite forallb_forall in H. apply H.
    apply in_map_iff. exists (Z.to_nat a). split; [lia|]. apply in_seq. lia.
  Qed.

  Lemma class_five a : 0 <= a < 4096 -> five_addr a = true -> ccls_of (riscv.Spec.CSR.lookupCSR a) = CFive.
  Proof.
    intros Ha H. pose proof (class_table a Ha) as T. cbv [class_ok] in T.
    destruct (ccls_of (riscv.Spec.CSR.lookupCSR a)); cbn [ccls_tag] in T;
      repeat match goal with
             | H1: andb _ _ = true |- _ => apply andb_prop in H1; destruct H1
             end;
      rewrite ?H in *; cbn in *; try discriminate; reflexivity.
  Qed.
End ClassTable.

(** * Faits arithmétiques sur les mots et les tranches de bits *)
Section HwArith.
  Local Notation W := (Z.of_nat (Z.to_nat width)).

  Lemma bitSlice_bitSlice w a b i j :
    0 <= a -> 0 <= i <= j -> j <= b - a ->
    bitSlice (bitSlice w a b) i j = bitSlice w (a + i) (a + j).
  Proof.
    intros Ha Hij Hjb. unfold bitSlice. Z.bitblast.
  Qed.

  Lemma K3_unsigned : Zmod.unsigned K3 = 3.
  Proof. vm_compute. reflexivity. Qed.

  Lemma unsigned_and_mask (a: Word.word 32) :
    Zmod.unsigned (Zmod.and a (Zmod.not K3)) = Z.land (Zmod.unsigned a) (-4).
  Proof.
    rewrite bits.unsigned_and, bits.unsigned_not, K3_unsigned.
    pose proof (Zmod.unsigned_range a) as [Hr | [Hr | Hr]]; [|lia|lia].
    assert (Hhi: forall i, 32 <= i -> Z.testbit (Zmod.unsigned a) i = false).
    { intros i Hi. destruct Hr as [Hc0 Hc1]. change (Z.of_nat 32) with 32 in Hc1.
      destruct (Z.eq_dec (Zmod.unsigned a) 0) as [E|E]; [rewrite E; apply Z.testbit_0_l|].
      apply Z.bits_above_log2; [exact Hc0|].
      apply Z.log2_lt_pow2; [lia|].
      eapply Z.lt_le_trans; [exact Hc1|]. apply Z.pow_le_mono_r; lia. }
    change (-4) with (Z.lnot 3). Z.bitblast. rewrite Hhi by (change (Z.of_nat 32) with 32 in *; lia). reflexivity.
  Qed.

  Lemma not_zero_eq : Zmod.not (Zmod.zero : Word.word 32) = Zmod.of_Z (2 ^ 32) (-1).
  Proof.
    apply Zmod.unsigned_inj. rewrite bits.unsigned_not, Zmod.unsigned_of_Z, Zmod.unsigned_0.
    cbv [Z.ones]. vm_compute. reflexivity.
  Qed.

  (** Le mode : la relation avec [hf9]. *)
  Lemma perm_model (um: bool) (w isW: _) :
    perm_trap (if um then User else Machine) isW (bitSlice w 20 32)
    = orb (andb um (Z.eqb (bitSlice w 28 29) 1)) (andb (Z.eqb (bitSlice w 30 32) 3) isW).
  Proof.
    cbv [perm_trap].
    rewrite (bitSlice_bitSlice w 20 32 8 10) by lia.
    rewrite (bitSlice_bitSlice w 20 32 10 12) by lia.
    change (20 + 8) with 28. change (20 + 10) with 30. change (20 + 12) with 32.
    destruct um.
    - assert (Hb: bitSlice w 28 29 = (bitSlice w 28 30) mod 2).
      { rewrite !bitSlice_alt by lia. change (2 ^ 28) with 268435456. change (2 ^ (29 - 28)) with 2.
        change (2 ^ (30 - 28)) with 4. lia. }
      pose proof (bitSlice_range_ex w 28 30 ltac:(split; lia)) as Hr.
      change (2 ^ (30 - 28)) with 4 in Hr.
      assert (Hc: bitSlice w 28 30 = 0 \/ bitSlice w 28 30 = 1 \/ bitSlice w 28 30 = 2 \/ bitSlice w 28 30 = 3) by lia.
      destruct Hc as [E | [E | [E | E]]]; rewrite E in Hb |- *; cbn in Hb; rewrite Hb; cbv; reflexivity.
    - destruct (decodePrivMode (bitSlice w 28 30)); cbn; reflexivity.
  Qed.
End HwArith.

(** * Cas des instructions Zicsr : le matériel suit [csr_out] *)
Section HwCsrCase.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)} {mmio_spec: MMIOSpec}.
  Local Notation nwidth := (Z.to_nat width).

  Definition six (f3: Z) : Prop := f3 = 1 \/ f3 = 2 \/ f3 = 3 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7.

  (** Les mots Zicsr, ecall, ebreak, sret, mret sont légaux (valides). *)
  Lemma ill_csr_false (w: Z) : bitSlice w 0 7 = 115 -> six (bitSlice w 12 15) -> m_ill w = false.
  Proof.
    intros Hop Hf. unfold m_ill, m_legal, m_sys, m_sysf0, m_opimm, m_op, m_misc. cbv zeta.
    rewrite Hop. destruct Hf as [E | [E | [E | [E | [E | E]]]]]; rewrite E; reflexivity.
  Qed.

  Lemma ill_sys_false (w c: Z) :
    m_isSys w c = true -> (c = 0 \/ c = 1 \/ c = 258 \/ c = 770) -> m_ill w = false.
  Proof.
    intros Hs Hc. cbv [m_isSys] in Hs.
    repeat (apply Bool.andb_true_iff in Hs; destruct Hs as [Hs ?]).
    repeat match goal with H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end.
    unfold m_ill, m_legal, m_sys, m_sysf0, m_opimm, m_op, m_misc. cbv zeta.
    match goal with H1: bitSlice w 0 7 = 115, H2: bitSlice w 12 15 = 0, H3: bitSlice w 7 12 = 0,
                    H4: bitSlice w 15 20 = 0, H5: bitSlice w 20 32 = c |- _ =>
      rewrite H1, H2, H3, H4, H5 end.
    destruct (Z.eqb (bitSlice w 25 32) 9) eqn:E9; destruct Hc as [-> | [-> | [-> | ->]]]; reflexivity.
  Qed.

  Lemma class_tag_trap a : 0 <= a < 4096 ->
    Z.eqb (ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a))) 1 = trap_addr a.
  Proof.
    intros Ha. pose proof (class_table a Ha) as T. cbv [class_ok] in T.
    repeat match goal with H: andb _ _ = true |- _ => apply andb_prop in H; destruct H end.
    match goal with H: Bool.eqb (Z.eqb _ 1) _ = true |- _ => apply Bool.eqb_prop in H; exact H end.
  Qed.

  Lemma csr_trap_model (um: bool) (w: Z) :
    0 <= w < 2 ^ 32 -> bitSlice w 0 7 = 115 -> six (bitSlice w 12 15) ->
    m_trap um w
    = orb (perm_trap (if um then User else Machine) (csr_isw
              (mk_csr (bitSlice w 12 15) (bitSlice w 7 12) (bitSlice w 15 20) (bitSlice w 20 32)))
              (bitSlice w 20 32))
          (Z.eqb (ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice w 20 32)))) 1).
  Proof.
    intros Hw Hop Hf.
    rewrite (csr_isw_unified (bitSlice w 12 15) (bitSlice w 7 12)
               (bitSlice w 15 20) (bitSlice w 20 32) Hf).
    rewrite perm_model.
    pose proof (bitSlice_range_ex w 20 32 ltac:(split; lia)) as H12. change (2 ^ (32 - 20)) with 4096 in H12.
    rewrite class_tag_trap by lia.
    cbv [m_trap m_csrTrap m_isCsr m_isSys m_wen trap_addr csr_wen].
    assert (Hill: m_ill w = false) by exact (ill_csr_false w Hop Hf).
    rewrite Hop. destruct Hf as [E | [E | [E | [E | [E | E]]]]]; rewrite E;
      cbn [Z.eqb Pos.eqb orb andb negb]; rewrite Hill; btauto.
  Qed.

  Lemma ZToReg_eq z : (ZToReg z : bits 32) = Zmod.of_Z (2 ^ 32) z.
  Proof. reflexivity. Qed.

  Lemma hw_word_eq (x: Word.word 32) z : Zmod.unsigned x = z -> x = ZToReg z.
  Proof. intros <-. rewrite ZToReg_eq. symmetry. apply Zmod.of_Z_unsigned. Qed.

  Lemma five_addr_spec a : five_addr a = true -> a = 773 \/ a = 832 \/ a = 833 \/ a = 834 \/ a = 835.
  Proof. intros H. cbv [five_addr] in H. rewrite !Bool.orb_true_iff, !Z.eqb_eq in H. tauto. Qed.

  Lemma read_model x3 h md a :
    hw_rel x3 h md -> 0 <= a < 4096 ->
    (ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a)) = 0 \/ ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a)) = 2
     \/ ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a)) = 3) ->
    m_read3 x3 a = cread (ccls_of (riscv.Spec.CSR.lookupCSR a)) h (riscv.Spec.CSR.lookupCSR a).
  Proof.
    intros (R1 & R2 & R3 & R4 & R5 & _) Ha Ht.
    pose proof (class_table a Ha) as T. cbv [class_ok] in T.
    repeat match goal with H: andb _ _ = true |- _ => apply andb_prop in H; destruct H end.
    match goal with
    | H1: Bool.eqb (Z.eqb _ 0) (five_addr a) = true, H2: Bool.eqb (Z.eqb _ 1) _ = true,
      H3: Bool.eqb (Z.eqb _ 2) _ = true, H4: Bool.eqb (orb _ _) _ = true |- _ =>
        apply Bool.eqb_prop in H1; apply Bool.eqb_prop in H2; apply Bool.eqb_prop in H3; apply Bool.eqb_prop in H4;
        rename H1 into T0; rename H2 into T1; rename H3 into T2; rename H4 into T3
    end.
    cbv [m_read3].
    destruct Ht as [Ht | [Ht | Ht]].
    - (* classe CFive *)
      rewrite Ht in T0. cbn in T0. symmetry in T0.
      apply five_addr_spec in T0.
      destruct T0 as [-> | [-> | [-> | [-> | ->]]]]; cbv [riscv.Spec.CSR.lookupCSR]; cbn [Z.eqb Pos.eqb ccls_of cread csr_get];
        cbn [Z.eqb Pos.eqb]; apply hw_word_eq; assumption.
    - (* classe CZero *)
      rewrite Ht in T2. cbn in T2. symmetry in T2. apply Z.eqb_eq in T2. subst a.
      cbv [riscv.Spec.CSR.lookupCSR]; cbn [Z.eqb Pos.eqb ccls_of cread]; cbn [Z.eqb Pos.eqb].
      rewrite ZToReg_eq. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_of_Z. vm_compute. reflexivity.
    - (* classe COnes *)
      rewrite Ht in T3. cbn in T3. symmetry in T3.
      apply Bool.negb_true_iff in T3. rewrite !Bool.orb_false_iff in T3.
      destruct T3 as [[F Tr] Z0]. cbv [five_addr] in F. rewrite !Bool.orb_false_iff in F.
      destruct F as [[[[L2 L1] L3] L4] L5].
      rewrite L1, L2, L3, L4, L5, Z0.
      cbv [cread]. destruct (ccls_of (riscv.Spec.CSR.lookupCSR a)) eqn:Ec; cbn [ccls_tag] in Ht; try discriminate.
      rewrite ZToReg_eq, not_zero_eq. reflexivity.
  Qed.

  Lemma testbit3 l : 0 <= l -> Z.testbit 3 l = Z.ltb l 2.
  Proof. intros Hl. change 3 with (Z.ones 2). rewrite Z.testbit_ones_nonneg by lia. reflexivity. Qed.

  Lemma trap_target_unsigned (m: Z) : 0 <= m < 2 ^ 32 ->
    Zmod.unsigned (trap_target (mkHW 0 m 0 0 0 0 0 0)) = Z.land m (-4).
  Proof.
    intros Hm. cbv [trap_target]. cbn [h_mtvec]. rewrite ZToReg_eq, Zmod.unsigned_of_Z.
    assert (E: Z.shiftl m (-2) * 4 = Z.land m (-4)).
    { replace 4 with (2 ^ 2) by reflexivity. rewrite <- Z.shiftl_mul_pow2 by lia. change (-4) with (Z.lnot 3).
      Z.bitblast.
      all: rewrite testbit3 by lia; first [rewrite (proj2 (Z.ltb_lt l 2)) by lia | rewrite (proj2 (Z.ltb_ge l 2)) by lia].
      all: destruct (Z.testbit m l); reflexivity. }
    assert (Es: Z.shiftl m (-2) = m / 4).
    { change (Z.shiftl m (-2)) with (Z.shiftl m (- (2))). rewrite Z.shiftl_opp_r, Z.shiftr_div_pow2 by lia. reflexivity. }
    rewrite <- E, Es. apply Z.mod_small. change (2 ^ 32) with 4294967296 in *. lia.
  Qed.

  Lemma k32_0 : Zmod.unsigned (evalConstT (k := Bit 32) $0) = 0. Proof. vm_compute; reflexivity. Qed.
  Lemma k32_2 : Zmod.unsigned (evalConstT (k := Bit 32) $2) = 2. Proof. vm_compute; reflexivity. Qed.
  Lemma k32_3 : Zmod.unsigned (evalConstT (k := Bit 32) $3) = 3. Proof. vm_compute; reflexivity. Qed.
  Lemma k32_8 : Zmod.unsigned (evalConstT (k := Bit 32) $8) = 8. Proof. vm_compute; reflexivity. Qed.
  Lemma k32_11 : Zmod.unsigned (evalConstT (k := Bit 32) $11) = 11. Proof. vm_compute; reflexivity. Qed.

  Lemma land_mask_div4 (x: Z) : 0 <= x -> Z.land x (-4) = x / 4 * 4.
  Proof.
    intros Hx. change (-4) with (Z.lnot 3).
    assert (E1: Z.land x (Z.lnot 3) = Z.shiftl (Z.shiftr x 2) 2).
    { Z.bitblast.
      all: rewrite testbit3 by lia; first [rewrite (proj2 (Z.ltb_lt l 2)) by lia | rewrite (proj2 (Z.ltb_ge l 2)) by lia].
      all: destruct (Z.testbit x l); reflexivity. }
    rewrite E1, Z.shiftr_div_pow2 by lia. rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
  Qed.

  Lemma land_mask_bounds (x: Z) : 0 <= x < 4294967296 ->
    0 <= Z.land x (-4) < 4294967296 /\ Z.land (Z.land x (-4)) 3 = 0.
  Proof.
    intros Hx. split.
    - rewrite land_mask_div4 by lia. lia.
    - change (-4) with (Z.lnot 3). Z.bitblast.
  Qed.

  Lemma hw_ok_trap_i h md (pc: Word.word 32) cause info :
    @hw_ok 32 h -> (md = User \/ md = Machine) -> (cause = 2 \/ cause = 3 \/ cause = 8 \/ cause = 11) ->
    0 <= info < 4294967296 ->
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) cause info).
  Proof.
    intros (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9) Hmd Hc Hinfo.
    pose proof (Zmod.unsigned_range pc) as [Hr | [Hr | Hr]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hr.
    destruct (land_mask_bounds _ Hr) as [Hl1 Hl2].
    cbv [hw_ok trap_hw_i u32]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp].
    change (2 ^ Z.of_nat 32) with 4294967296 in *. change (2 ^ 32) with 4294967296 in *.
    refine (conj O1 (conj O2 (conj Hl1 (conj Hl2 (conj _ (conj _ (conj _ (conj _ _)))))))).
    - destruct Hc as [E | [E | [E | E]]]; subst; lia.
    - lia.
    - left. reflexivity.
    - exact O7.
    - destruct Hmd as [E | E]; subst; cbn [encodePrivMode]; auto.
  Qed.

  Lemma hw_ok_trap h md (pc: Word.word 32) cause :
    @hw_ok 32 h -> (md = User \/ md = Machine) -> (cause = 2 \/ cause = 3 \/ cause = 8 \/ cause = 11) ->
    @hw_ok 32 (trap_hw h md (Zmod.unsigned pc) cause).
  Proof. intros Hok Hmd Hc. exact (hw_ok_trap_i h md pc cause 0 Hok Hmd Hc ltac:(lia)). Qed.

  Lemma unsigned_cause_expr (s0 s1 um: bool) :
    Zmod.unsigned (if s0 then (if um then evalConstT (k := Bit 32) $8 else evalConstT (k := Bit 32) $11)
                   else if s1 then evalConstT (k := Bit 32) $3 else evalConstT (k := Bit 32) $2)
    = (if s0 then (if um then 8 else 11) else if s1 then 3 else 2).
  Proof. destruct s0; [destruct um | destruct s1]; vm_compute; reflexivity. Qed.

  (** Un trap côté matériel : tout ce que le matériel écrit est celui de [trap_out_i] (A2.3 : l'info
      du trap est le mot lui-même quand il est illégal, 0 sinon). *)
  Lemma hw_trap_common_i x3 h md (v1 pc inst rdOld: Word.word 32) (cause info: Z) :
    hw_rel x3 h md -> @hw_ok 32 h ->
    m_trap (hf9 x3) (Zmod.unsigned inst) = true ->
    (if m_isSys (Zmod.unsigned inst) 0 then (if hf9 x3 then 8 else 11)
     else if m_isSys (Zmod.unsigned inst) 1 then 3 else 2) = cause ->
    (cause = 2 \/ cause = 3 \/ cause = 8 \/ cause = 11) ->
    (if m_ill (Zmod.unsigned inst) then Zmod.unsigned inst else 0) = info ->
    evalExpr (rv32PrivVal nwidth type x3 v1 v1 rdOld pc inst) = rdOld /\
    evalExpr (rv32PrivNpc nwidth type x3 v1 v1 pc inst) = trap_target h /\
    hw_rel (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) (trap_hw_i h md (Zmod.unsigned pc) cause info) Machine /\
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) cause info).
  Proof.
    intros Hrel Hok Ht Hcause Hc Hinfo.
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
    assert (Hmd: md = User \/ md = Machine) by (rewrite R9; destruct (hf9 x3); auto).
    assert (Hib: 0 <= info < 4294967296).
    { rewrite <- Hinfo. pose proof (Zmod.unsigned_range inst) as [Hr | [Hr | Hr]]; [|lia|lia].
      change (2 ^ Z.of_nat 32) with 4294967296 in Hr. destruct (m_ill (Zmod.unsigned inst)); cbn iota; [exact Hr | lia]. }
    refine (conj _ (conj _ (conj _ (hw_ok_trap_i h md pc cause info Hok Hmd Hc Hib)))).
    - rewrite ev_privVal, Ht. reflexivity.
    - rewrite ev_privNpc, Ht.
      apply Zmod.unsigned_inj. rewrite unsigned_and_mask.
      replace (trap_target h) with (trap_target (mkHW 0 (h_mtvec h) 0 0 0 0 0 0)) by reflexivity.
      rewrite trap_target_unsigned, R2; [reflexivity|].
      pose proof (Zmod.unsigned_range (hf2 x3)) as [Hr | [Hr | Hr]]; [|lia|lia].
      rewrite R2 in Hr. change (2 ^ Z.of_nat 32) with 4294967296 in Hr. change (2 ^ 32) with 4294967296. exact Hr.
    - cbv [hw_rel]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp trap_hw trap_hw_i].
      rewrite ev_nx1, ev_nx2, ev_nx3, ev_nx4, ev_nx5, ev_nx6, ev_nx7, ev_nx8, ev_nx9, Ht.
      cbv [m_fld]. rewrite Ht.
      refine (conj R1 (conj R2 (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      + rewrite unsigned_and_mask. reflexivity.
      + rewrite unsigned_cause_expr. exact Hcause.
      + cbn iota. rewrite <- Hinfo.
        destruct (m_ill (Zmod.unsigned inst)) eqn:Hi; rewrite ?Hi; cbn iota;
          [reflexivity | vm_compute; reflexivity].
      + reflexivity.
      + exact R6.
      + rewrite R9. destruct (hf9 x3); reflexivity.
      + reflexivity.
  Qed.

  (** Les traps d'info nulle (tous sauf l'instruction illégale). *)
  Lemma hw_trap_common x3 h md (v1 pc inst rdOld: Word.word 32) (cause: Z) :
    hw_rel x3 h md -> @hw_ok 32 h ->
    m_trap (hf9 x3) (Zmod.unsigned inst) = true ->
    (if m_isSys (Zmod.unsigned inst) 0 then (if hf9 x3 then 8 else 11)
     else if m_isSys (Zmod.unsigned inst) 1 then 3 else 2) = cause ->
    (cause = 2 \/ cause = 3 \/ cause = 8 \/ cause = 11) ->
    m_ill (Zmod.unsigned inst) = false ->
    evalExpr (rv32PrivVal nwidth type x3 v1 v1 rdOld pc inst) = rdOld /\
    evalExpr (rv32PrivNpc nwidth type x3 v1 v1 pc inst) = trap_target h /\
    hw_rel (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) (trap_hw h md (Zmod.unsigned pc) cause) Machine /\
    @hw_ok 32 (trap_hw h md (Zmod.unsigned pc) cause).
  Proof.
    intros Hrel Hok Ht Hcause Hc Hill.
    exact (hw_trap_common_i x3 h md v1 pc inst rdOld cause 0 Hrel Hok Ht Hcause Hc ltac:(rewrite Hill; reflexivity)).
  Qed.

  Lemma hw_new_eq f3 (old src: Word.word 32) :
    hw_new f3 old src = @csr_new 32 BW f3 old src.
  Proof. cbv [hw_new csr_new]. rewrite (@lnot_eq 32 BW eq_refl). reflexivity. Qed.

  Lemma hw_src_eq f3 rs1f (v1: Word.word 32) :
    hw_src f3 rs1f v1 = @csr_src 32 BW f3 rs1f v1.
  Proof. reflexivity. Qed.

  Lemma m_isSys_false_f3 w c : six (bitSlice w 12 15) -> m_isSys w c = false.
  Proof.
    intros Hf. cbv [m_isSys].
    destruct Hf as [E | [E | [E | [E | [E | E]]]]]; rewrite E; cbn [Z.eqb Pos.eqb]; btauto.
  Qed.

  Lemma hw_csr_nontrap_core x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) :
    hw_rel x3 h md -> @hw_ok 32 h ->
    bitSlice (Zmod.unsigned inst) 0 7 = 115 -> six (bitSlice (Zmod.unsigned inst) 12 15) ->
    v1 = getReg regs (bitSlice (Zmod.unsigned inst) 15 20) ->
    m_trap (hf9 x3) (Zmod.unsigned inst) = false ->
    ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32)) <> CFree ->
    evalExpr (rv32PrivNpc nwidth type x3 v1 v1 pc inst) = (pc ^+ $4) /\
    evalExpr (rv32PrivVal nwidth type x3 v1 v1 rdOld pc inst)
    = cread (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) h
            (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32)).
  Proof.
    intros Hrel Hok Hop Hf Hv1 Hnt Hnf.
    pose proof (m_isSys_false_f3 (Zmod.unsigned inst) 770 Hf) as S770.
    split.
    - rewrite ev_privNpc, Hnt, S770. reflexivity.
    - pose proof (Zmod.unsigned_range inst) as [Hw0 | [Hw0 | Hw0]]; [|lia|lia].
      change (2 ^ Z.of_nat 32) with 4294967296 in Hw0.
      assert (Hnt': Z.eqb (ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32)))) 1 = false).
      { assert (Hw1: 0 <= Zmod.unsigned inst < 2 ^ 32) by exact Hw0.
        rewrite (csr_trap_model _ _ Hw1 Hop Hf) in Hnt.
        apply Bool.orb_false_iff in Hnt. exact (proj2 Hnt). }
      rewrite ev_privVal, Hnt.
      pose proof (bitSlice_range_ex (Zmod.unsigned inst) 20 32 ltac:(split; lia)) as H12.
      change (2 ^ (32 - 20)) with 4096 in H12.
      apply (read_model x3 h md _ Hrel H12).
      destruct (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) eqn:Ec;
        cbn [ccls_tag] in *; try (left; reflexivity); try (right; left; reflexivity); try (right; right; reflexivity).
      + discriminate Hnt'.
      + exfalso. exact (Hnf eq_refl).
  Qed.

  (** Les mots de [m_fld] : sans écriture ou hors des cinq adresses, le champ ne change pas. *)
  Lemma m_fld_nowrite x3 w k cur nw :
    m_trap (hf9 x3) w = false -> m_isSys w 770 = false -> andb (m_wen w) (Z.eqb (bitSlice w 20 32) k) = false ->
    m_fld x3 w k cur nw = cur.
  Proof. intros H1 H2 H3. cbv [m_fld]. rewrite H1, H2, H3. reflexivity. Qed.

  Lemma m_fld_write x3 w k cur nw :
    m_trap (hf9 x3) w = false -> m_isSys w 770 = false -> andb (m_wen w) (Z.eqb (bitSlice w 20 32) k) = true ->
    m_fld x3 w k cur nw = nw.
  Proof. intros H1 H2 H3. cbv [m_fld]. rewrite H1, H2, H3. reflexivity. Qed.

  Lemma cwrite_other c12 h v :
    0 <= c12 < 4096 -> five_addr c12 = false -> ccls_of (riscv.Spec.CSR.lookupCSR c12) <> CFive ->
    cwrite (ccls_of (riscv.Spec.CSR.lookupCSR c12)) h (riscv.Spec.CSR.lookupCSR c12) v = h.
  Proof.
    intros _ _ H. destruct (ccls_of (riscv.Spec.CSR.lookupCSR c12)); try reflexivity. exfalso. exact (H eq_refl).
  Qed.

  Lemma next_fields_write x3 h md (w c12: Z) (NW: Word.word 32) :
    hw_rel x3 h md -> bitSlice w 20 32 = c12 -> 0 <= c12 < 4096 ->
    m_trap (hf9 x3) w = false -> m_isSys w 770 = false -> m_wen w = true ->
    let hn := cwrite (ccls_of (riscv.Spec.CSR.lookupCSR c12)) h (riscv.Spec.CSR.lookupCSR c12) (Zmod.unsigned NW) in
    Zmod.unsigned (m_fld x3 w 832 (hf1 x3) NW) = h_mscratch hn /\
    Zmod.unsigned (m_fld x3 w 773 (hf2 x3) NW) = h_mtvec hn /\
    Zmod.unsigned (if andb (m_wen w) (Z.eqb (bitSlice w 20 32) 833) then Zmod.and NW (Zmod.not K3) else hf3 x3)
    = h_mepc hn /\
    Zmod.unsigned (if andb (m_wen w) (Z.eqb (bitSlice w 20 32) 834) then NW else hf4 x3) = h_mcause hn /\
    Zmod.unsigned (if andb (m_wen w) (Z.eqb (bitSlice w 20 32) 835) then NW else hf5 x3) = h_mtval hn /\
    h_mie hn = h_mie h /\ h_mpie hn = h_mpie h /\ h_mpp hn = h_mpp h.
  Proof.
    intros (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9) Hc Hr Hnt S770 Hm hn.
    cbv [m_fld]. rewrite Hnt, S770, Hm, Hc. cbn [orb andb].
    cbv [hn].
    destruct (Z.eqb_spec c12 832) as [-> | N832].
    - cbv [riscv.Spec.CSR.lookupCSR]. cbn [Z.eqb Pos.eqb ccls_of cwrite csr_set h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp].
      cbn [Z.eqb Pos.eqb]. auto 10.
    - destruct (Z.eqb_spec c12 773) as [-> | N773].
      + cbv [riscv.Spec.CSR.lookupCSR]. cbn [Z.eqb Pos.eqb ccls_of cwrite csr_set h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp].
        cbn [Z.eqb Pos.eqb]. auto 10.
      + destruct (Z.eqb_spec c12 833) as [-> | N833].
        * cbv [riscv.Spec.CSR.lookupCSR]. cbn [Z.eqb Pos.eqb ccls_of cwrite csr_set h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp].
          cbn [Z.eqb Pos.eqb]. rewrite unsigned_and_mask. auto 10.
        * destruct (Z.eqb_spec c12 834) as [-> | N834].
          -- cbv [riscv.Spec.CSR.lookupCSR]. cbn [Z.eqb Pos.eqb ccls_of cwrite csr_set h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp].
             cbn [Z.eqb Pos.eqb]. auto 10.
          -- destruct (Z.eqb_spec c12 835) as [-> | N835].
             ++ cbv [riscv.Spec.CSR.lookupCSR]. cbn [Z.eqb Pos.eqb ccls_of cwrite csr_set h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp].
                cbn [Z.eqb Pos.eqb]. auto 10.
             ++ (* hors des cinq adresses : la classe n'est pas CFive *)
                assert (F: five_addr c12 = false).
                { cbv [five_addr]. rewrite !Bool.orb_false_iff. apply Z.eqb_neq in N832, N773, N833, N834, N835. tauto. }
                pose proof (class_table c12 Hr) as T. cbv [class_ok] in T.
                apply andb_prop in T; destruct T as [T _]; apply andb_prop in T; destruct T as [T0 _].
                apply Bool.eqb_prop in T0.
                assert (Hcl: ccls_of (riscv.Spec.CSR.lookupCSR c12) <> CFive).
                { intro E. rewrite E in T0. cbn in T0. rewrite F in T0. discriminate. }
                rewrite (cwrite_other c12 h _ Hr F Hcl).
                apply Z.eqb_neq in N832, N773, N833, N834, N835.
                auto 10.
  Qed.

  Lemma hw_csr_nontrap_next x3 h md (v1 pc inst: Word.word 32) (regs: Registers) :
    hw_rel x3 h md -> @hw_ok 32 h ->
    bitSlice (Zmod.unsigned inst) 0 7 = 115 -> six (bitSlice (Zmod.unsigned inst) 12 15) ->
    v1 = getReg regs (bitSlice (Zmod.unsigned inst) 15 20) ->
    m_trap (hf9 x3) (Zmod.unsigned inst) = false ->
    ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32)) <> CFree ->
    hw_rel (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
           (snd (csr_nontrap (mk_csr (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 7 12)
                                (bitSlice (Zmod.unsigned inst) 15 20) (bitSlice (Zmod.unsigned inst) 20 32))
                   (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) regs h)) md.
  Proof.
    intros Hrel Hok Hop Hf Hv1 Hnt Hnf.
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
    rewrite (csr_nontrap_unified _ _ _ _ _ _ _ Hf). cbn [snd].
    pose proof (m_isSys_false_f3 (Zmod.unsigned inst) 770 Hf) as S770.
    cbv [hw_rel].
    rewrite ev_nx1, ev_nx2, ev_nx3, ev_nx4, ev_nx5, ev_nx6, ev_nx7, ev_nx8, ev_nx9, Hnt, S770.
    cbn iota.
    destruct (csr_wen (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 15 20)) eqn:Ew.
    - pose proof (Zmod.unsigned_range inst) as [Hw0 | [Hw0 | Hw0]]; [|lia|lia].
      change (2 ^ Z.of_nat 32) with 4294967296 in Hw0.
      pose proof (bitSlice_range_ex (Zmod.unsigned inst) 20 32 ltac:(split; lia)) as H12.
      change (2 ^ (32 - 20)) with 4096 in H12.
      assert (Hm: m_wen (Zmod.unsigned inst) = true) by exact Ew.
      assert (Htag: ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) = 0 \/
                    ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) = 2 \/
                    ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) = 3).
      { assert (Hw1: 0 <= Zmod.unsigned inst < 2 ^ 32) by exact Hw0.
        pose proof (csr_trap_model (hf9 x3) _ Hw1 Hop Hf) as Hmod. rewrite Hnt in Hmod. symmetry in Hmod.
        apply Bool.orb_false_iff in Hmod as [_ Hmod].
        destruct (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) eqn:Ec;
          cbn [ccls_tag] in *; try (left; reflexivity); try (right; left; reflexivity); try (right; right; reflexivity).
        - discriminate Hmod.
        - exfalso. exact (Hnf eq_refl). }
      assert (HNW: m_nw x3 v1 (Zmod.unsigned inst)
                   = csr_new (bitSlice (Zmod.unsigned inst) 12 15)
                       (cread (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) h
                              (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32)))
                       (csr_src (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 15 20)
                                (getReg regs (bitSlice (Zmod.unsigned inst) 15 20)))).
      { cbv [m_nw]. rewrite (read_model x3 h md _ Hrel H12 Htag). rewrite hw_new_eq, hw_src_eq, Hv1. reflexivity. }
      pose proof (next_fields_write x3 h md (Zmod.unsigned inst) (bitSlice (Zmod.unsigned inst) 20 32)
                    (m_nw x3 v1 (Zmod.unsigned inst)) Hrel eq_refl H12 Hnt S770 Hm) as F.
      rewrite HNW in F.
      destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
      cbv [m_fld]. rewrite Hnt, S770, Hm. cbn [orb andb].
      rewrite HNW.
      cbv [m_fld] in F1, F2. rewrite Hnt, S770, Hm in F1, F2. cbn [orb andb] in F1, F2.
      rewrite Hm in F3, F4, F5. cbn [andb] in F3, F4, F5.
      refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj _ (conj _ (conj _ R9)))))))).
      + rewrite F6. exact R6.
      + rewrite F7. exact R7.
      + rewrite F8. exact R8.
    - assert (Hnw: m_wen (Zmod.unsigned inst) = false) by (exact Ew).
      cbv [m_fld]. rewrite Hnt, S770, Hnw. cbn [andb orb].
      cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp].
      auto 10.
  Qed.

  Lemma hw_ok_cwrite cl h c v :
    @hw_ok 32 h -> 0 <= v < 4294967296 -> (cl = CFive -> five c) ->
    @hw_ok 32 (cwrite cl h c v).
  Proof.
    intros Hok Hv Hf. destruct cl; try exact Hok.
    cbv [cwrite]. destruct (Hf eq_refl) as [-> | [-> | [-> | [-> | ->]]]];
      cbv [csr_set]; destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9);
      cbv [hw_ok u32] in *; cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp] in *;
      change (2 ^ Z.of_nat 32) with 4294967296 in *; change (2 ^ 32) with 4294967296 in *.
    all: (destruct (land_mask_bounds v ltac:(lia)) as [B1 B2]; repeat split; try assumption; try lia).
  Qed.

  Lemma csr_addr_mk f3 rd r1 c12 : six f3 -> csr_addr_of (mk_csr f3 rd r1 c12) = c12.
  Proof. intros Hf. destruct Hf as [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity. Qed.

  Definition hw_post x3 (v1 pc inst rdOld: Word.word 32) (regs: Registers) (out: Out) (rd: Z) : Prop :=
    m_trap (hf9 x3) (Zmod.unsigned inst) = o_tr out /\
    ((o_tr out = true /\ o_regs out = regs)
     \/ o_regs out = setReg rd (evalExpr (rv32PrivVal nwidth type x3 v1 v1 rdOld pc inst)) regs
     \/ (rd = 0 /\ o_regs out = regs)) /\
    (o_tr out = true -> evalExpr (rv32PrivVal nwidth type x3 v1 v1 rdOld pc inst) = rdOld) /\
    evalExpr (rv32PrivNpc nwidth type x3 v1 v1 pc inst)
    = (match o_npc out with Some p => p | None => pc ^+ $4 end) /\
    hw_rel (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) (o_h out) (o_md out) /\
    @hw_ok 32 (o_h out).

  Lemma hw_post_npc_some x3 v1 pc inst rdOld regs out rd p :
    hw_post x3 v1 pc inst rdOld regs out rd -> o_npc out = Some p ->
    evalExpr (rv32PrivNpc nwidth type x3 v1 v1 pc inst) = p.
  Proof. intros (_ & _ & _ & H & _) E. rewrite E in H. exact H. Qed.

  Lemma hw_post_npc_none x3 v1 pc inst rdOld regs out rd :
    hw_post x3 v1 pc inst rdOld regs out rd -> o_npc out = None ->
    evalExpr (rv32PrivNpc nwidth type x3 v1 v1 pc inst) = (pc ^+ $4)%Zmod.
  Proof. intros (_ & _ & _ & H & _) E. rewrite E in H. exact H. Qed.

  Lemma hw_csr_nontrap_all x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) :
    hw_rel x3 h md -> @hw_ok 32 h ->
    bitSlice (Zmod.unsigned inst) 0 7 = 115 -> six (bitSlice (Zmod.unsigned inst) 12 15) ->
    v1 = getReg regs (bitSlice (Zmod.unsigned inst) 15 20) ->
    m_trap (hf9 x3) (Zmod.unsigned inst) = false ->
    ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32)) <> CFree ->
    hw_post x3 v1 pc inst rdOld regs
      (mkOut (fst (csr_nontrap (mk_csr (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 7 12)
                                 (bitSlice (Zmod.unsigned inst) 15 20) (bitSlice (Zmod.unsigned inst) 20 32))
                       (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) regs h))
             (snd (csr_nontrap (mk_csr (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 7 12)
                                 (bitSlice (Zmod.unsigned inst) 15 20) (bitSlice (Zmod.unsigned inst) 20 32))
                       (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) regs h))
             md None false)
      (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok Hop Hf Hv1 Hnt Hnf.
    destruct (hw_csr_nontrap_core x3 h md v1 pc inst rdOld regs Hrel Hok Hop Hf Hv1 Hnt Hnf) as [Hnpc Hval].
    pose proof (hw_csr_nontrap_next x3 h md v1 pc inst regs Hrel Hok Hop Hf Hv1 Hnt Hnf) as Hnext.
    refine (conj Hnt (conj (or_intror (or_introl _)) (conj (fun H => False_ind _ (Bool.diff_false_true H)) (conj Hnpc (conj Hnext _))))).
    - cbv [o_regs]. rewrite (csr_nontrap_unified _ _ _ _ _ _ _ Hf). cbn [fst]. rewrite Hval. reflexivity.
    - cbv [o_h]. rewrite (csr_nontrap_unified _ _ _ _ _ _ _ Hf). cbn [snd].
      destruct (csr_wen (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 15 20)); [|exact Hok].
      apply hw_ok_cwrite; [exact Hok| | intro E; apply five_of_cls; exact E].
      match goal with |- context [regToZ_unsigned ?x] => pose proof (Zmod.unsigned_range x) as [Hr | [Hr | Hr]] end; [|lia|lia].
      change (2 ^ Z.of_nat 32) with 4294967296 in Hr. exact Hr.
  Qed.

  Lemma hw_csr x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    bitSlice (Zmod.unsigned inst) 0 7 = 115 -> six (bitSlice (Zmod.unsigned inst) 12 15) ->
    v1 = getReg regs (bitSlice (Zmod.unsigned inst) 15 20) ->
    csr_out (mk_csr (bitSlice (Zmod.unsigned inst) 12 15) (bitSlice (Zmod.unsigned inst) 7 12)
               (bitSlice (Zmod.unsigned inst) 15 20) (bitSlice (Zmod.unsigned inst) 20 32)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok Hop Hf Hv1 Hout.
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
    pose proof (Zmod.unsigned_range inst) as [Hw0 | [Hw0 | Hw0]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hw0.
    assert (Hw1: 0 <= Zmod.unsigned inst < 2 ^ 32) by exact Hw0.
    pose proof (csr_trap_model (hf9 x3) _ Hw1 Hop Hf) as Hmod.
    pose proof (m_isSys_false_f3 (Zmod.unsigned inst) 0 Hf) as S0.
    pose proof (m_isSys_false_f3 (Zmod.unsigned inst) 1 Hf) as S1.
    pose proof (m_isSys_false_f3 (Zmod.unsigned inst) 770 Hf) as S770.
    assert (Hmd: md = (if hf9 x3 then User else Machine)) by exact R9.
    rewrite <- Hmd in Hmod.
    cbv [csr_out] in Hout. rewrite (csr_addr_mk _ _ _ _ Hf) in Hout.
    revert Hout.
    match goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:Ep end.
    - (* trap de permission *)
      intro Hout. cbn iota in Hout. injection Hout as <-.
      assert (Htr: m_trap (hf9 x3) (Zmod.unsigned inst) = true) by (rewrite Hmod; reflexivity).
      destruct (hw_trap_common x3 h md v1 pc inst rdOld 2 Hrel Hok Htr
                  ltac:(rewrite S0, S1; reflexivity) ltac:(auto) (ill_csr_false _ Hop Hf)) as (T1 & T2 & T3 & T4).
      cbv [hw_post trap_out o_tr o_regs o_npc o_h o_md]. refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4))))).
    - destruct (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice (Zmod.unsigned inst) 20 32))) eqn:Ec.
      + (* CFive *)
        intro Hout. injection Hout as <-. rewrite <- Ec.
        apply hw_csr_nontrap_all; try assumption.
        all: first [ (rewrite Hmod; first [reflexivity | (cbn [orb]; rewrite Ec; reflexivity)]) | (rewrite Ec; discriminate) ].
      + (* CTrap *)
        intro Hout. injection Hout as <-.
        assert (Htr: m_trap (hf9 x3) (Zmod.unsigned inst) = true).
        { rewrite Hmod. first [reflexivity | (cbn [orb]; rewrite Ec; reflexivity)]. }
        destruct (hw_trap_common x3 h md v1 pc inst rdOld 2 Hrel Hok Htr
                    ltac:(rewrite S0, S1; reflexivity) ltac:(auto) (ill_csr_false _ Hop Hf)) as (T1 & T2 & T3 & T4).
        cbv [hw_post trap_out o_tr o_regs o_npc o_h o_md]. refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4))))).
      + intro Hout. injection Hout as <-. rewrite <- Ec.
        apply hw_csr_nontrap_all; try assumption.
        all: first [ (rewrite Hmod; first [reflexivity | (cbn [orb]; rewrite Ec; reflexivity)]) | (rewrite Ec; discriminate) ].
      + intro Hout. injection Hout as <-. rewrite <- Ec.
        apply hw_csr_nontrap_all; try assumption.
        all: first [ (rewrite Hmod; first [reflexivity | (cbn [orb]; rewrite Ec; reflexivity)]) | (rewrite Ec; discriminate) ].
      + intro Hout. discriminate Hout.
  Qed.

  (** ** [ecall], [ebreak], [mret], [sret], mot nul *)

  Lemma isSys_word (w c: Z) : 0 <= w < 4294967296 -> m_isSys w c = true -> w = 115 + c * 1048576.
  Proof.
    intros Hw H. cbv [m_isSys] in H.
    repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
    repeat match goal with H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end.
    rewrite bitSlice_alt in * by lia.
    change (2 ^ 0) with 1 in *. change (2 ^ (7 - 0)) with 128 in *. change (2 ^ 7) with 128 in *.
    change (2 ^ (12 - 7)) with 32 in *. change (2 ^ (15 - 12)) with 8 in *. change (2 ^ (20 - 15)) with 32 in *.
    change (2 ^ 12) with 4096 in *. change (2 ^ 15) with 32768 in *. change (2 ^ 20) with 1048576 in *.
    change (2 ^ (32 - 20)) with 4096 in *.
    rewrite Z.div_1_r in *. lia.
  Qed.

  Lemma bitSlice_rd_zero (w c: Z) : 0 <= w < 4294967296 -> m_isSys w c = true -> bitSlice w 7 12 = 0.
  Proof. intros Hw H. cbv [m_isSys] in H. repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
         repeat match goal with H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end. assumption. Qed.

  Lemma hw_ecall x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    Zmod.unsigned inst = 115 ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok Hw Hout. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
    rewrite Hw in Hout. rewrite decode_ecall in Hout. cbn [psem_ins psem_ci] in Hout.
    assert (Htr: m_trap (hf9 x3) (Zmod.unsigned inst) = true) by (rewrite Hw; destruct (hf9 x3); vm_compute; reflexivity).
    destruct (hw_trap_common x3 h md v1 pc inst rdOld (if hf9 x3 then 8 else 11) Hrel Hok Htr
                ltac:(rewrite Hw; destruct (hf9 x3); vm_compute; reflexivity) ltac:(destruct (hf9 x3); auto)
                ltac:(rewrite Hw; vm_compute; reflexivity))
      as (T1 & T2 & T3 & T4).
    cbv [hw_post]. destruct (hf9 x3); subst md; cbn [orb] in Hout; injection Hout as <-;
      (cbv [hw_post trap_out o_tr o_regs o_npc o_h o_md];
       refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4)))))).
  Qed.

  Lemma hw_ebreak x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    Zmod.unsigned inst = 1048691 ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok Hw Hout. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
    rewrite Hw in Hout. rewrite decode_ebreak in Hout. cbn [psem_ins psem_ci] in Hout.
    injection Hout as <-.
    assert (Htr: m_trap (hf9 x3) (Zmod.unsigned inst) = true) by (rewrite Hw; destruct (hf9 x3); vm_compute; reflexivity).
    destruct (hw_trap_common x3 h md v1 pc inst rdOld 3 Hrel Hok Htr
                ltac:(rewrite Hw; destruct (hf9 x3); vm_compute; reflexivity) ltac:(auto)
                ltac:(rewrite Hw; vm_compute; reflexivity))
      as (T1 & T2 & T3 & T4).
    cbv [hw_post trap_out o_tr o_regs o_npc o_h o_md].
    refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4))))).
  Qed.

  Lemma hw_sret x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    Zmod.unsigned inst = 270532723 ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok Hw Hout. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
    rewrite Hw in Hout. rewrite decode_sret in Hout. cbn [psem_ins psem_ci] in Hout.
    assert (Htr: m_trap (hf9 x3) (Zmod.unsigned inst) = true) by (rewrite Hw; destruct (hf9 x3); vm_compute; reflexivity).
    destruct (hw_trap_common x3 h md v1 pc inst rdOld 2 Hrel Hok Htr
                ltac:(rewrite Hw; destruct (hf9 x3); vm_compute; reflexivity) ltac:(auto)
                ltac:(rewrite Hw; vm_compute; reflexivity))
      as (T1 & T2 & T3 & T4).
    cbv [hw_post]. destruct (hf9 x3); subst md; cbn in Hout; [|discriminate Hout]. injection Hout as <-.
    cbv [trap_out o_tr o_regs o_npc o_h o_md].
    refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4))))).
  Qed.

  (** Un mot illégal : trap de cause 2, [mtval] = le mot. *)
  Lemma hw_ill x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    m_ill (Zmod.unsigned inst) = true ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok Hill Hout. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
    pose proof (Zmod.unsigned_range inst) as [Hr | [Hr | Hr]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hr.
    rewrite (legal_sound _ ltac:(unfold m_ill in Hill; apply Bool.negb_true_iff in Hill; exact Hill)) in Hout.
    cbn [psem_ins] in Hout.
    destruct (memop (Zmod.unsigned inst)) eqn:Hm; [discriminate Hout |].
    injection Hout as <-.
    assert (Htr: m_trap (hf9 x3) (Zmod.unsigned inst) = true).
    { cbv [m_trap]. rewrite Hill. destruct (m_csrTrap _ _), (m_isSys (Zmod.unsigned inst) 0),
        (m_isSys (Zmod.unsigned inst) 1), (m_isSys (Zmod.unsigned inst) 258), (m_isSys (Zmod.unsigned inst) 770),
        (hf9 x3); reflexivity. }
    assert (Hcz: (if m_isSys (Zmod.unsigned inst) 0 then (if hf9 x3 then 8 else 11)
                  else if m_isSys (Zmod.unsigned inst) 1 then 3 else 2) = 2).
    { destruct (m_isSys (Zmod.unsigned inst) 0) eqn:E0.
      { exfalso. pose proof (ill_sys_false _ 0 E0 ltac:(auto)) as H. rewrite Hill in H. discriminate H. }
      destruct (m_isSys (Zmod.unsigned inst) 1) eqn:E1; [| reflexivity].
      exfalso. pose proof (ill_sys_false _ 1 E1 ltac:(auto)) as H. rewrite Hill in H. discriminate H. }
    destruct (hw_trap_common_i x3 h md v1 pc inst rdOld 2 (Zmod.unsigned inst) Hrel Hok Htr Hcz ltac:(auto)
                ltac:(rewrite Hill; reflexivity))
      as (T1 & T2 & T3 & T4).
    cbv [hw_post trap_out_i o_tr o_regs o_npc o_h o_md].
    refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4))))).
  Qed.

  Lemma hw_mret x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    Zmod.unsigned inst = 807403635 ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok Hw Hout. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
    rewrite Hw in Hout. rewrite decode_mret in Hout. cbn [psem_ins psem_ci] in Hout.
    destruct (hf9 x3) eqn:Eu.
    - (* mode U : mret trappe *)
      subst md. cbn in Hout. injection Hout as <-.
      assert (Htr: m_trap (hf9 x3) (Zmod.unsigned inst) = true) by (rewrite Hw, Eu; vm_compute; reflexivity).
      destruct (hw_trap_common x3 h User v1 pc inst rdOld 2 Hrel Hok Htr
                  ltac:(rewrite Hw, Eu; vm_compute; reflexivity) ltac:(auto)
                  ltac:(rewrite Hw; vm_compute; reflexivity))
        as (T1 & T2 & T3 & T4).
      cbv [hw_post trap_out o_tr o_regs o_npc o_h o_md].
      refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4))))).
    - (* mode M : mret *)
      subst md. cbn in Hout. injection Hout as <-.
      assert (Hnt: m_trap (hf9 x3) (Zmod.unsigned inst) = false) by (rewrite Hw, Eu; vm_compute; reflexivity).
      assert (S770: m_isSys (Zmod.unsigned inst) 770 = true) by (rewrite Hw; vm_compute; reflexivity).
      cbv [hw_post o_tr o_regs o_npc o_h o_md].
      refine (conj Hnt (conj (or_intror (or_intror (conj _ eq_refl))) (conj (fun H => False_ind _ (Bool.diff_false_true H)) (conj _ (conj _ _))))).
      + rewrite Hw. vm_compute (bitSlice 807403635 7 12). reflexivity.
      + rewrite ev_privNpc, Hnt, S770. cbn iota. apply hw_word_eq in R3. exact R3.
      + cbv [hw_rel]. cbn [mret_hw h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp].
        rewrite ev_nx1, ev_nx2, ev_nx3, ev_nx4, ev_nx5, ev_nx6, ev_nx7, ev_nx8, ev_nx9, Hnt, S770.
        cbv [m_fld]. rewrite Hnt, S770. cbn iota.
        refine (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj _ (conj _ (conj _ _)))))))).
        * exact R7.
        * reflexivity.
        * reflexivity.
        * rewrite R8. destruct (hf8 x3); reflexivity.
      + cbv [hw_ok mret_hw u32] in *. destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9).
        cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp].
        refine (conj O1 (conj O2 (conj O3 (conj O4 (conj O5 (conj O6 (conj O8 (conj _ _)))))))); auto.
  Qed.

  Lemma psem_ci_mk f3 rd r1 c12 regs h md pc :
    six f3 -> psem_ci (mk_csr f3 rd r1 c12) regs h md pc = csr_out (mk_csr f3 rd r1 c12) regs h md pc.
  Proof. intros Hf. destruct Hf as [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity. Qed.

  (** Le résultat central : sur un mot que le matériel juge privilégié, ce qu'il calcule est
      ce que [psem_ins] dit. *)
  Lemma hw_matches x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    m_isP (Zmod.unsigned inst) = true ->
    v1 = getReg regs (bitSlice (Zmod.unsigned inst) 15 20) ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok HP Hv1 Hout.
    pose proof (Zmod.unsigned_range inst) as [Hw0 | [Hw0 | Hw0]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hw0.
    destruct (m_ill (Zmod.unsigned inst)) eqn:Hill.
    - exact (hw_ill x3 h md v1 pc inst rdOld regs out Hrel Hok Hill Hout).
    - cbv [m_isP] in HP. rewrite Hill, Bool.orb_false_r in HP.
      repeat rewrite Bool.orb_true_iff in HP.
      destruct HP as [[[HP | HP] | HP] | [HP | HP]].
      + (* Zicsr : opcode SYSTEM, funct3 hors de {0, 4} *)
        cbv [m_isCsr] in HP. apply Bool.andb_true_iff in HP. destruct HP as [Hop HP].
        apply Bool.andb_true_iff in HP. destruct HP as [HP0 HP4].
        apply Z.eqb_eq in Hop. apply Bool.negb_true_iff, Z.eqb_neq in HP0, HP4.
        pose proof (bitSlice_range_ex (Zmod.unsigned inst) 12 15 ltac:(split; lia)) as H3.
        change (2 ^ (15 - 12)) with 8 in H3.
        assert (Hf: six (bitSlice (Zmod.unsigned inst) 12 15)) by (cbv [six]; lia).
        rewrite (decode_csr _ _ Hop eq_refl Hf) in Hout. cbn [psem_ins] in Hout.
        rewrite (psem_ci_mk _ _ _ _ _ _ _ _ Hf) in Hout.
        exact (hw_csr x3 h md v1 pc inst rdOld regs out Hrel Hok Hop Hf Hv1 Hout).
      + pose proof (isSys_word _ _ Hw0 HP) as Hw. rewrite Z.mul_0_l, Z.add_0_r in Hw.
        exact (hw_ecall x3 h md v1 pc inst rdOld regs out Hrel Hok Hw Hout).
      + pose proof (isSys_word _ _ Hw0 HP) as Hw. change (115 + 1 * 1048576) with 1048691 in Hw.
        exact (hw_ebreak x3 h md v1 pc inst rdOld regs out Hrel Hok Hw Hout).
      + pose proof (isSys_word _ _ Hw0 HP) as Hw. change (115 + 770 * 1048576) with 807403635 in Hw.
        exact (hw_mret x3 h md v1 pc inst rdOld regs out Hrel Hok Hw Hout).
      + pose proof (isSys_word _ _ Hw0 HP) as Hw. change (115 + 258 * 1048576) with 270532723 in Hw.
        exact (hw_sret x3 h md v1 pc inst rdOld regs out Hrel Hok Hw Hout).
  Qed.

  (** ** Mots que le matériel ne juge pas privilégiés *)
  Lemma isSys_nonP w c : bitSlice w 0 7 = 115 -> bitSlice w 12 15 = 0 -> m_isSys w c = false ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) c)) = false.
  Proof.
    intros Hop Hf3 H. cbv [m_isSys] in H. rewrite Hop, Hf3 in H. cbn in H.
    rewrite <- H. btauto.
  Qed.

  Lemma m_isCsr_true w : bitSlice w 0 7 = 115 -> bitSlice w 12 15 <> 0 -> bitSlice w 12 15 <> 4 ->
    m_isCsr w = true.
  Proof.
    intros Hop N N4. cbv [m_isCsr]. rewrite Hop.
    assert (E1: Z.eqb (bitSlice w 12 15) 0 = false) by (apply Z.eqb_neq; exact N).
    assert (E2: Z.eqb (bitSlice w 12 15) 4 = false) by (apply Z.eqb_neq; exact N4).
    rewrite E1, E2. reflexivity.
  Qed.

  (** Un mot non privilégié se décode en une instruction I ou M, en [uret], [wfi], [sfence.vma]
      (valides, que la spécification traite comme des no-op ou refuse), ou en une instruction
      invalide d'opcode LOAD, STORE ou BRANCH (le matériel les exécute comme [lw], [sw], branche
      non prise ; la plateforme privilégiée refuse leur trap : [memop]). *)
  Lemma nonpriv_cases (w: Z) :
    m_isP w = false ->
    (exists i, decode RV32IM w = IInstruction i) \/ (exists m, decode RV32IM w = MInstruction m) \/
    decode RV32IM w = CSRInstruction Uret \/ decode RV32IM w = CSRInstruction Wfi \/
    (exists a b, decode RV32IM w = CSRInstruction (Sfence_vma a b)) \/
    (decode RV32IM w = InvalidInstruction w /\ memop w = true).
  Proof.
    intros HP. destruct (decode_cases w) as [H | [H | [[ci H] | H]]].
    - auto.
    - auto.
    - pose proof (decode_csr_op _ _ H) as Hop.
      cbv [m_isP] in HP. repeat rewrite Bool.orb_false_iff in HP.
      destruct HP as [[[[Hc N0] N1] [N770 N258]] Hill].
      pose proof (bitSlice_range_ex w 12 15 ltac:(split; lia)) as H3.
      change (2 ^ (15 - 12)) with 8 in H3.
      assert (Hf: bitSlice w 12 15 = 0).
      { destruct (Z.eqb_spec (bitSlice w 12 15) 0) as [E0 | N].
        - exact E0.
        - exfalso. destruct (Z.eqb_spec (bitSlice w 12 15) 4) as [E4 | N4].
          + rewrite (decode_f3_4 _ Hop E4) in H. discriminate H.
          + rewrite (m_isCsr_true w Hop N N4) in Hc. discriminate Hc. }
      destruct (decode_csr_nonpriv_aux w ci Hop Hf (isSys_nonP _ _ Hop Hf N0) (isSys_nonP _ _ Hop Hf N1)
                  (isSys_nonP _ _ Hop Hf N770) (isSys_nonP _ _ Hop Hf N258) H) as [E | [E | [a [b E]]]].
      + right; right; left. rewrite H, E. reflexivity.
      + right; right; right; left. rewrite H, E. reflexivity.
      + right; right; right; right; left. exists a, b. rewrite H, E. reflexivity.
    - right; right; right; right; right. split; [exact H |].
      cbv [m_isP] in HP. repeat rewrite Bool.orb_false_iff in HP. destruct HP as [_ Hill].
      destruct (legal_complete _ H) as [Hl | Hm].
      + exfalso. cbv [m_ill] in Hill. rewrite Hl in Hill. discriminate Hill.
      + exact Hm.
  Qed.

  Lemma priv_shape (w: Z) :
    m_isP w = true ->
    (exists ci, decode RV32IM w = CSRInstruction ci) \/ decode RV32IM w = InvalidInstruction w.
  Proof.
    intros HP. cbv [m_isP] in HP. repeat rewrite Bool.orb_true_iff in HP.
    destruct HP as [[[[HP | HP] | HP] | [HP | HP]] | HP].
    - cbv [m_isCsr] in HP. apply Bool.andb_true_iff in HP. destruct HP as [Hop _].
      exact (decode_op115 w (proj1 (Z.eqb_eq _ _) Hop)).
    - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
      exact (decode_op115 w (proj1 (Z.eqb_eq _ _) HP)).
    - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
      exact (decode_op115 w (proj1 (Z.eqb_eq _ _) HP)).
    - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
      exact (decode_op115 w (proj1 (Z.eqb_eq _ _) HP)).
    - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
      exact (decode_op115 w (proj1 (Z.eqb_eq _ _) HP)).
    - right. apply legal_sound. cbv [m_ill] in HP. apply Bool.negb_true_iff in HP. exact HP.
  Qed.

  (** Un mot privilégié n'a pas l'opcode LOAD, STORE ou BRANCH. *)
  Lemma m_isP_op w : m_isP w = true ->
    bitSlice w 0 7 <> 3 /\ bitSlice w 0 7 <> 35 /\ bitSlice w 0 7 <> 99.
  Proof.
    intros H. cbv [m_isP] in H. repeat rewrite Bool.orb_true_iff in H.
    destruct H as [[[[H | H] | H] | [H | H]] | H].
    - cbv [m_isCsr] in H. apply Bool.andb_true_iff in H. destruct H as [H _]. apply Z.eqb_eq in H. rewrite H. lia.
    - cbv [m_isSys] in H. repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
      apply Z.eqb_eq in H. rewrite H. lia.
    - cbv [m_isSys] in H. repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
      apply Z.eqb_eq in H. rewrite H. lia.
    - cbv [m_isSys] in H. repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
      apply Z.eqb_eq in H. rewrite H. lia.
    - cbv [m_isSys] in H. repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
      apply Z.eqb_eq in H. rewrite H. lia.
    - destruct (ill_not_jump _ H) as (_ & _ & H99 & H3 & H35).
      apply Z.eqb_neq in H99, H3, H35. auto.
  Qed.
End HwCsrCase.

(** ** Sauts et branches à cible désalignée (A2.2) : le matériel [rv32Jmis]/[rv32JTarget] face à [jmisb]/[jtgt] *)
  Ltac jp_zcstP x :=
    let x := rdelta x in
    let t := isZcst x in
    constr_eq t true.
  Ltac jp_natcstP x :=
    assert_fails (constr_eq x BitsPerByte);
    let x := rdelta x in
    let t := isnatcst x in
    constr_eq t true.
  Ltac jp_combine :=
    repeat
      match goal with
      | |- context [Z.of_N (wordToN (@Word.combine ?sz1 _ ?sz2 _))] =>
        rewrite @unsigned_combine_shiftl_lor with (sa:= sz1) (sb:= sz2)
      end;
    repeat rewrite ?unsigned_split2_split1_as_bitSlice,
    ?unsigned_split1_as_bitSlice,
    ?unsigned_split2_as_bitSlice;
    repeat match goal with
           | |- context [Z.of_nat ?n] =>
             jp_natcstP n;
             let nn := eval cbv in (Z.of_nat n) in
             change (Z.of_nat n) with nn
           | |- context [Z.add ?z1 ?z2] =>
             jp_zcstP z1; jp_zcstP z2;
             let zz := eval cbv in (Z.add z1 z2) in
             change (Z.add z1 z2) with zz
           | _ => repeat rewrite ?Z.lor_0_r, ?Z.shiftl_lor, ?Z.shiftl_shiftl by lia
           end;
    rewrite ?Z_of_N_wordToN.

Section JP.
  Local Notation nwidth := (Z.to_nat width).
  Local Notation VD := (Var type (SyntaxKind (MemTypes.Data rv32DataBytes))).
  Local Notation VP := (Var type (SyntaxKind (Pc nwidth))).
  Local Notation VI := (Var type (SyntaxKind (MemTypes.Data rv32InstBytes))).
  Definition jimm_of (w: Z) : Z :=
    signExtend 21 (Z.lor (Z.lor (Z.lor (Z.shiftl (bitSlice w 31 32) 20) (Z.shiftl (bitSlice w 21 31) 1))
                          (Z.shiftl (bitSlice w 20 21) 11)) (Z.shiftl (bitSlice w 12 20) 12)).
  Definition oimm_of (w: Z) : Z := signExtend 12 (bitSlice w 20 32).
  Definition sbimm_of (w: Z) : Z :=
    signExtend 13 (Z.lor (Z.lor (Z.lor (Z.shiftl (bitSlice w 31 32) 12) (Z.shiftl (bitSlice w 25 31) 5))
                         (Z.shiftl (bitSlice w 8 12) 1)) (Z.shiftl (bitSlice w 7 8) 11)).

  Lemma k_jal : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_JAL) = 111.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_jalr : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_JALR) = 103.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_brn : Zmod.unsigned (evalConstT (k := Bit 7) $Kami.Ex.IsaRv32.opcode_BRANCH) = 99.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_beq : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_BEQ) = 0.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_bne : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_BNE) = 1.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_blt : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_BLT) = 4.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_bge : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_BGE) = 5.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_bltu : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_BLTU) = 6.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_bgeu : Zmod.unsigned (evalConstT (k := Bit 3) $Kami.Ex.IsaRv32.funct3_BGEU) = 7.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_b2_0 : Zmod.unsigned (evalConstT (k := Bit 2) $0) = 0.
  Proof. vm_compute; reflexivity. Qed.

  Lemma ev_jt_jal (v1 pc inst: Word.word 32) :
    bitSlice (Zmod.unsigned inst) 0 7 = 111 ->
    evalExpr (rv32JTarget nwidth type (VD v1) (VP pc) (VI inst))
    = Zmod.add pc (Zmod.of_Z (2 ^ 32) (jimm_of (Zmod.unsigned inst))).
  Proof.
    intros Hop.
    cbv [rv32JTarget]. cbn [evalExpr evalUniBool evalBinBool evalBinBit evalUniBit].
    rewrite isEq_Bit_eqb, opcode_unsigned, Hop, k_jal. cbn [Z.eqb Pos.eqb]. cbv iota.
    f_equal.
    cbv [getOffsetUJE]. cbn [evalExpr evalUniBit evalBinBit].
    rewrite kami_evalSignExtendTrunc by (cbv; Lia.lia).
    cbv [jimm_of]. repeat f_equal. jp_combine.
    replace (Z.of_nat (10 + 1)) with 11 by reflexivity.
    replace (8 + (11 + 1)) with 20 by reflexivity.
    replace (11 + 1) with 12 by reflexivity.
    apply Z_lor_comm_four_variant_1.
  Qed.

  Lemma ev_jt_jalr (v1 pc inst: Word.word 32) :
    bitSlice (Zmod.unsigned inst) 0 7 = 103 ->
    evalExpr (rv32JTarget nwidth type (VD v1) (VP pc) (VI inst))
    = Zmod.and (Zmod.add v1 (Zmod.of_Z (2 ^ 32) (oimm_of (Zmod.unsigned inst)))) (lnot (Zmod.of_Z (2 ^ 32) 1)).
  Proof.
    intros Hop.
    cbv [rv32JTarget]. cbn [evalExpr evalUniBool evalBinBool evalBinBit evalUniBit].
    rewrite isEq_Bit_eqb, opcode_unsigned, Hop, k_jal. cbn [Z.eqb Pos.eqb]. cbv iota.
    rewrite isEq_Bit_eqb, opcode_unsigned, Hop, k_jalr. cbn [Z.eqb Pos.eqb]. cbv iota.
    rewrite kami_evalSignExtendTrunc_32.
    cbv [getOffsetIE]. cbn [evalExpr evalUniBit].
    rewrite kami_evalSignExtendTrunc by (cbv; Lia.lia).
    cbv [lnot].
    match goal with |- Zmod.and ?a ?b = Zmod.and ?a2 ?b2 =>
      replace b with b2 by (vm_compute; reflexivity);
      replace a with a2; [reflexivity |] end.
    cbv [oimm_of]. jp_combine.
    reflexivity.
  Qed.

  Lemma ev_jt_br (v1 pc inst: Word.word 32) :
    bitSlice (Zmod.unsigned inst) 0 7 = 99 ->
    evalExpr (rv32JTarget nwidth type (VD v1) (VP pc) (VI inst))
    = Zmod.add pc (Zmod.of_Z (2 ^ 32) (sbimm_of (Zmod.unsigned inst))).
  Proof.
    intros Hop.
    cbv [rv32JTarget]. cbn [evalExpr evalUniBool evalBinBool evalBinBit evalUniBit].
    rewrite isEq_Bit_eqb, opcode_unsigned, Hop, k_jal. cbn [Z.eqb Pos.eqb]. cbv iota.
    rewrite isEq_Bit_eqb, opcode_unsigned, Hop, k_jalr. cbn [Z.eqb Pos.eqb]. cbv iota.
    f_equal.
    cbv [getOffsetSBE]. cbn [evalExpr evalUniBit evalBinBit].
    rewrite kami_evalSignExtendTrunc by (cbv; Lia.lia).
    cbv [sbimm_of]. repeat f_equal. jp_combine.
    replace (Z.of_nat (4 + 6)) with 10 by reflexivity.
    replace (1 + (10 + 1)) with 12 by reflexivity.
    replace (10 + 1) with 11 by reflexivity.
    apply Z_lor_comm_four_variant_2.
  Qed.

  Definition br_cond (f3: Z) (a b: Word.word 32) : bool :=
    if f3 =? 0 then Zmod.unsigned a =? Zmod.unsigned b
    else if f3 =? 1 then negb (Zmod.unsigned a =? Zmod.unsigned b)
    else if f3 =? 4 then Zmod.signed a <? Zmod.signed b
    else if f3 =? 5 then negb (Zmod.signed a <? Zmod.signed b)
    else if f3 =? 6 then Zmod.unsigned a <? Zmod.unsigned b
    else if f3 =? 7 then negb (Zmod.unsigned a <? Zmod.unsigned b)
    else false.

  Lemma ev_brtaken (v1 v2 inst: Word.word 32) :
    evalExpr (rv32BrTaken type (VD v1) (VD v2) (VI inst))
    = br_cond (bitSlice (Zmod.unsigned inst) 12 15) v1 v2.
  Proof.
    cbv [rv32BrTaken]. cbn [evalExpr evalUniBool evalBinBool evalBinBit evalBinBitBool evalUniBit].
    rewrite !isEq_Bit_eqb, !funct3_unsigned, ?k_beq, ?k_bne, ?k_blt, ?k_bge, ?k_bltu, ?k_bgeu.
    reflexivity.
  Qed.

  Lemma unsigned_split1_2 (t: Word.word 32) : Zmod.unsigned (split1 2 30 t) = Zmod.unsigned t mod 4.
  Proof.
    pose proof (unsigned_split1_as_bitSlice 2 30 t) as H.
    rewrite !Z_of_N_wordToN in H. cbn in H.
    rewrite H. rewrite bitSlice_alt by Lia.lia.
    cbn. rewrite Z.div_1_r. reflexivity.
  Qed.

Lemma land3_mod4 (x: Z) : Z.land x 3 = x mod 4.  Proof. rewrite <- (Z.land_ones x 2) by Lia.lia. reflexivity. Qed.
  Definition jsel (opc f3: Z) (tk: bool) : bool :=
    orb (orb (opc =? 111) (andb (opc =? 103) (f3 =? 0))) (andb (opc =? 99) tk).

  Lemma ev_jmis_val (v1 v2 pc inst: Word.word 32) :
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst))
    = andb (jsel (bitSlice (Zmod.unsigned inst) 0 7) (bitSlice (Zmod.unsigned inst) 12 15)
                 (br_cond (bitSlice (Zmod.unsigned inst) 12 15) v1 v2))
           (negb (Z.eqb (Zmod.unsigned (evalExpr (rv32JTarget nwidth type (VD v1) (VP pc) (VI inst))) mod 4) 0)).
  Proof.
    cbv [rv32Jmis]. cbn [evalExpr evalUniBool evalBinBool evalBinBit evalBinBitBool evalUniBit].
    rewrite ev_brtaken.
    rewrite !isEq_Bit_eqb, opcode_unsigned, funct3_unsigned, ?k_jal, ?k_jalr, ?k_brn, ?k_f30.
    rewrite kami_evalZeroExtendTrunc_32, Zmod.unsigned_and, k32_3, k32_0, land3_mod4.
    rewrite (Z.mod_small (Zmod.unsigned (evalExpr (rv32JTarget nwidth type (VD v1) (VP pc) (VI inst))) mod 4) (2 ^ Z.of_nat 32)).
    2: { pose proof (Z.mod_pos_bound (Zmod.unsigned (evalExpr (rv32JTarget nwidth type (VD v1) (VP pc) (VI inst)))) 4 ltac:(Lia.lia)) as Hb.
         change (2 ^ Z.of_nat 32) with 4294967296. Lia.lia. }
    reflexivity.
  Qed.
End JP.
Section JI.
  Lemma ite_false_true (a b: bool) : (if a then b else false) = true -> a = true /\ b = true.
  Proof. destruct a, b; simpl; intros; try discriminate; auto. Qed.

  Lemma decode_jump_inv (w: Z) (ins: InstructionI) :
    isjump (IInstruction ins) -> decode RV32IM w = IInstruction ins ->
    bitSlice w 0 7 = 111 \/ (bitSlice w 0 7 = 103 /\ bitSlice w 12 15 = 0) \/
    (bitSlice w 0 7 = 99 /\ (bitSlice w 12 15 = 0 \/ bitSlice w 12 15 = 1 \/ bitSlice w 12 15 = 4 \/
                              bitSlice w 12 15 = 5 \/ bitSlice w 12 15 = 6 \/ bitSlice w 12 15 = 7)).
  Proof.
    intros Hj H. destruct ins; try contradiction Hj;
    cbv -[bitSlice signExtend Z.lor Z.shiftl Z.eqb] in H;
    repeat match type of H with
    | context [if ?c then _ else _] => destruct c eqn:?E; cbv iota in H; try discriminate H
    end;
    try (left; apply Z.eqb_eq; assumption).
    all: match goal with
            | E: (if (bitSlice _ 0 7 =? ?o) then (bitSlice _ 12 15 =? ?f) else false) = true |- _ =>
                destruct (ite_false_true _ _ E) as [Ea Eb];
                apply Z.eqb_eq in Ea; apply Z.eqb_eq in Eb; clear -Ea Eb
            end.

    all: Lia.lia.
  Qed.
End JI.
Section JD.
  Lemma decode_jal (w: Z) :
    bitSlice w 0 7 = 111 ->
    decode RV32IM w = IInstruction (Jal (bitSlice w 7 12) (jimm_of w)).
  Proof.
    intros Hop. cbv beta iota delta [decode].
    rewrite ?Hop. cbv -[bitSlice signExtend Z.lor Z.shiftl]. repeat rewrite ite_same. reflexivity.
  Qed.

  Lemma decode_jalr (w: Z) :
    bitSlice w 0 7 = 103 -> bitSlice w 12 15 = 0 ->
    decode RV32IM w = IInstruction (Jalr (bitSlice w 7 12) (bitSlice w 15 20) (oimm_of w)).
  Proof.
    intros Hop Hf. cbv beta iota delta [decode].
    rewrite ?Hop, ?Hf. cbv -[bitSlice signExtend Z.lor Z.shiftl]. repeat rewrite ite_same. reflexivity.
  Qed.

  Definition mk_br (f3 rs1 rs2 imm: Z) : Instruction :=
    IInstruction (match f3 with
                  | 0 => Beq rs1 rs2 imm | 1 => Bne rs1 rs2 imm | 4 => Blt rs1 rs2 imm
                  | 5 => Bge rs1 rs2 imm | 6 => Bltu rs1 rs2 imm | _ => Bgeu rs1 rs2 imm end).

  Lemma decode_br (w f3: Z) :
    bitSlice w 0 7 = 99 -> bitSlice w 12 15 = f3 ->
    (f3 = 0 \/ f3 = 1 \/ f3 = 4 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7) ->
    decode RV32IM w = mk_br f3 (bitSlice w 15 20) (bitSlice w 20 25) (sbimm_of w).
  Proof.
    intros Hop Hf3 Hf.
    destruct Hf as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      cbv beta iota delta [decode];
      rewrite ?Hop, ?Hf3;
      cbv -[bitSlice signExtend Z.lor Z.shiftl]; repeat rewrite ite_same; reflexivity.
  Qed.
End JD.
Section JL.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)}.
  Local Notation nwidth := (Z.to_nat width).

  Lemma misal_hw (t: Word.word 32) :
    misal t = negb (Z.eqb (Zmod.unsigned t mod 4) 0).
  Proof.
    cbv [misal reg_eqb remu ZToReg MachineWidth_XLEN].
    f_equal. cbv [Zmod.eqb]. rewrite Zmod.unsigned_umod.
    assert (E4: Zmod.unsigned (4 : Zmod (2 ^ Z.of_nat 32)) = 4) by (vm_compute; reflexivity).
    assert (E0: Zmod.unsigned (Zmod.of_Z (2 ^ Z.of_nat 32) 0) = 0) by (vm_compute; reflexivity).
    rewrite E4, E0. reflexivity.
  Qed.

  Lemma jtgt_jal (w: Z) (regs: Registers) (pc: Word.word 32) :
    jtgt (IInstruction (Jal (bitSlice w 7 12) (jimm_of w))) regs pc
    = Zmod.add pc (Zmod.of_Z (2 ^ 32) (jimm_of w)).
  Proof. reflexivity. Qed.

  Lemma jtgt_jalr (w: Z) (regs: Registers) (pc: Word.word 32) :
    jtgt (IInstruction (Jalr (bitSlice w 7 12) (bitSlice w 15 20) (oimm_of w))) regs pc
    = Zmod.and (Zmod.add (getReg regs (bitSlice w 15 20)) (Zmod.of_Z (2 ^ 32) (oimm_of w))) (lnot (Zmod.of_Z (2 ^ 32) 1)).
  Proof. reflexivity. Qed.

  Lemma jtgt_br (w f3: Z) (regs: Registers) (pc: Word.word 32) :
    (f3 = 0 \/ f3 = 1 \/ f3 = 4 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7) ->
    jtgt (mk_br f3 (bitSlice w 15 20) (bitSlice w 20 25) (sbimm_of w)) regs pc
    = Zmod.add pc (Zmod.of_Z (2 ^ 32) (sbimm_of w)).
  Proof. intros [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity. Qed.

  Lemma jcond_br (w f3: Z) (regs: Registers) :
    (f3 = 0 \/ f3 = 1 \/ f3 = 4 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7) ->
    jcond (mk_br f3 (bitSlice w 15 20) (bitSlice w 20 25) (sbimm_of w)) regs
    = br_cond f3 (getReg regs (bitSlice w 15 20)) (getReg regs (bitSlice w 20 25)).
  Proof. intros [-> | [-> | [-> | [-> | [-> | ->]]]]]; reflexivity. Qed.
End JL.
Section JM.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)}.
  Local Notation nwidth := (Z.to_nat width).
  Local Notation VD := (Var type (SyntaxKind (MemTypes.Data rv32DataBytes))).
  Local Notation VP := (Var type (SyntaxKind (Pc nwidth))).
  Local Notation VI := (Var type (SyntaxKind (MemTypes.Data rv32InstBytes))).

  Definition six' (f3: Z) : Prop := f3 = 0 \/ f3 = 1 \/ f3 = 4 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7.

  Lemma br_cond_six f3 a b : br_cond f3 a b = true -> six' f3.
  Proof.
    intros H. unfold br_cond in H.
    repeat match type of H with
    | context [if Z.eqb ?f ?k then _ else _] =>
        let E := fresh "E" in
        destruct (Z.eqb f k) eqn:E; try rewrite E in H; cbv iota in H;
        [ apply Z.eqb_eq in E; clear H; unfold six'; Lia.lia | ]
    end.
    discriminate H.
  Qed.

  Lemma jmis_jump (regs: Registers) (v1 v2 pc inst: Word.word 32) ins :
    v1 = getReg regs (bitSlice (Zmod.unsigned inst) 15 20) ->
    v2 = getReg regs (bitSlice (Zmod.unsigned inst) 20 25) ->
    decode RV32IM (Zmod.unsigned inst) = IInstruction ins -> isjump (IInstruction ins) ->
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst)) = jmisb (IInstruction ins) regs pc /\
    evalExpr (rv32JTarget nwidth type (VD v1) (VP pc) (VI inst)) = jtgt (IInstruction ins) regs pc.
  Proof.
    intros Hv1 Hv2 Hd Hj.
    destruct (decode_jump_inv _ _ Hj Hd) as [Hop | [[Hop Hf] | [Hop Hf]]].
    - rewrite (decode_jal _ Hop) in Hd. injection Hd as <-.
      rewrite ev_jmis_val, (ev_jt_jal v1 pc inst Hop), Hop.
      cbv [jsel jmisb isjumpb jcond]. cbn [andb]. rewrite jtgt_jal, misal_hw.
      split; reflexivity.
    - rewrite (decode_jalr _ Hop Hf) in Hd. injection Hd as <-.
      rewrite ev_jmis_val, (ev_jt_jalr v1 pc inst Hop), Hop, Hf.
      cbv [jsel jmisb isjumpb jcond]. cbn [andb]. rewrite jtgt_jalr, misal_hw, <- Hv1.
      split; reflexivity.
    - rewrite (decode_br _ _ Hop eq_refl Hf) in Hd.
      rewrite ev_jmis_val, (ev_jt_br v1 pc inst Hop), Hop.
      destruct Hf as [Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]; rewrite Hf in Hd |- *; cbv [mk_br] in Hd; injection Hd as <-;
        cbv [jsel jmisb isjumpb jcond jtgt]; cbn [andb orb]; rewrite misal_hw; subst v1 v2.

      all: (split; reflexivity).
  Qed.

  Lemma nonjump_ok ins (regs: Registers) pc : ~ isjump ins -> jump_ok ins regs pc.
  Proof.
    intros H. destruct ins as [i | | | | | | | | | ]; try exact I.
    destruct i; first [exact I | (exfalso; apply H; exact I)].
  Qed.

  Lemma jmis_isjump (v1 v2 pc inst: Word.word 32) :
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst)) = true ->
    isjump (decode RV32IM (Zmod.unsigned inst)).
  Proof.
    intros H. rewrite ev_jmis_val in H. apply Bool.andb_true_iff in H as [Hs _].
    cbv [jsel] in Hs.
    apply Bool.orb_true_iff in Hs as [Hs | Hs]; [apply Bool.orb_true_iff in Hs as [Hs | Hs] | ].
    - apply Z.eqb_eq in Hs. rewrite (decode_jal _ Hs). exact I.
    - apply Bool.andb_true_iff in Hs as [Ha Hb]. apply Z.eqb_eq in Ha, Hb.
      rewrite (decode_jalr _ Ha Hb). exact I.
    - apply Bool.andb_true_iff in Hs as [Ha Hb]. apply Z.eqb_eq in Ha.
      pose proof (br_cond_six _ _ _ Hb) as Hf.
      rewrite (decode_br _ _ Ha eq_refl Hf).
      destruct Hf as [Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]; rewrite Hf; exact I.
  Qed.

  Lemma jmis_nonP (v1 v2 pc inst: Word.word 32) :
    m_isP (Zmod.unsigned inst) = true ->
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst)) = false.
  Proof.
    intros HP. rewrite ev_jmis_val. cbv [jsel].
    assert (Hj: Z.eqb (bitSlice (Zmod.unsigned inst) 0 7) 111 = false /\
                andb (Z.eqb (bitSlice (Zmod.unsigned inst) 0 7) 103) (Z.eqb (bitSlice (Zmod.unsigned inst) 12 15) 0) = false /\
                Z.eqb (bitSlice (Zmod.unsigned inst) 0 7) 99 = false).
    { cbv [m_isP] in HP. repeat rewrite Bool.orb_true_iff in HP.
      destruct HP as [[[[HP | HP] | HP] | [HP | HP]] | HP].
      - cbv [m_isCsr] in HP. apply Bool.andb_true_iff in HP. destruct HP as [H _]. apply Z.eqb_eq in H.
        rewrite H. cbn. auto.
      - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
        apply Z.eqb_eq in HP. rewrite HP. cbn. auto.
      - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
        apply Z.eqb_eq in HP. rewrite HP. cbn. auto.
      - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
        apply Z.eqb_eq in HP. rewrite HP. cbn. auto.
      - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
        apply Z.eqb_eq in HP. rewrite HP. cbn. auto.
      - destruct (ill_not_jump _ HP) as (H1 & H2 & H3 & _). auto. }
    destruct Hj as (H1 & H2 & H3). rewrite H1, H2, H3. reflexivity.
  Qed.

  Lemma jmis_false_ok (regs: Registers) (v1 v2 pc inst: Word.word 32) :
    v1 = getReg regs (bitSlice (Zmod.unsigned inst) 15 20) ->
    v2 = getReg regs (bitSlice (Zmod.unsigned inst) 20 25) ->
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst)) = false ->
    jump_ok (decode RV32IM (Zmod.unsigned inst)) regs pc.
  Proof.
    intros Hv1 Hv2 H.
    destruct (decode RV32IM (Zmod.unsigned inst)) as [i | | | | | | | | c | ] eqn:Hd;
      try exact I.
    destruct i; try exact I;
      (destruct (jmis_jump regs v1 v2 pc inst _ Hv1 Hv2 Hd I) as [HJ _];
       match goal with |- jump_ok ?x _ _ =>
         let Hj := fresh "Hj" in assert (Hj: isjump x) by exact I;
         apply (proj2 (jump_ok_jmisb x regs pc Hj)); rewrite <- HJ; exact H end).
  Qed.
End JM.

Section JW.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)}.
  Local Notation nwidth := (Z.to_nat width).
  Local Notation VD := (Var type (SyntaxKind (MemTypes.Data rv32DataBytes))).
  Local Notation VP := (Var type (SyntaxKind (Pc nwidth))).
  Local Notation VI := (Var type (SyntaxKind (MemTypes.Data rv32InstBytes))).

  Lemma ev_privIsJ x3 v1 v2 pc inst :
    evalExpr (rv32PrivIsJ nwidth type x3 v1 v2 pc inst)
    = orb (m_isP (Zmod.unsigned inst)) (evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst))).
  Proof.
    cbv [rv32PrivIsJ]. cbn [evalExpr evalBinBool].
    change (evalExpr (rv32PrivIs nwidth type x3 v1 v2 pc inst)) with (evalExpr (rv32PrivIs nwidth type x3 v1 v1 pc inst)).
    rewrite ev_privIs. reflexivity.
  Qed.

  Lemma hw_ok_jtrap h md (pc t: Word.word 32) :
    @hw_ok 32 h -> (md = User \/ md = Machine) ->
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) 0 (Zmod.unsigned t)).
  Proof.
    intros (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9) Hmd.
    pose proof (Zmod.unsigned_range pc) as [Hr | [Hr | Hr]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hr.
    pose proof (Zmod.unsigned_range t) as [Ht | [Ht | Ht]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Ht.
    destruct (land_mask_bounds _ Hr) as [Hl1 Hl2].
    cbv [hw_ok trap_hw_i u32]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp].
    change (2 ^ Z.of_nat 32) with 4294967296 in *. change (2 ^ 32) with 4294967296 in *.
    refine (conj O1 (conj O2 (conj Hl1 (conj Hl2 (conj _ (conj _ (conj _ (conj _ _)))))))).
    - lia.
    - lia.
    - left. reflexivity.
    - exact O7.
    - destruct Hmd as [E | E]; subst; cbn [encodePrivMode]; auto.
  Qed.

  Local Notation XS x := (Var type (SyntaxKind rv32PrivK) x).

  Lemma hw_jtrap x3 h md (v1 v2 pc inst rdOld t: Word.word 32) :
    hw_rel x3 h md -> @hw_ok 32 h ->
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst)) = true ->
    evalExpr (rv32JTarget nwidth type (VD v1) (VP pc) (VI inst)) = t ->
    evalExpr (rv32PrivValJ nwidth type x3 v1 v2 rdOld pc inst) = rdOld /\
    evalExpr (rv32PrivNpcJ nwidth type x3 v1 v2 pc inst) = trap_target h /\
    hw_rel (evalExpr (rv32PrivNextJ nwidth type x3 v1 v2 pc inst))
           (trap_hw_i h md (Zmod.unsigned pc) 0 (Zmod.unsigned t)) Machine /\
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) 0 (Zmod.unsigned t)).
  Proof.
    intros Hrel Hok HJ Ht.
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9).
    assert (Hmd: md = User \/ md = Machine) by (rewrite R9; destruct (hf9 x3); auto).
    refine (conj _ (conj _ (conj _ (hw_ok_jtrap h md pc t Hok Hmd)))).
    - cbv [rv32PrivValJ]. cbn [evalExpr]. rewrite HJ. reflexivity.
    - cbv [rv32PrivNpcJ]. cbn [evalExpr evalUniBit evalBinBit]. rewrite HJ.
      change (evalZeroExtendTrunc 32 (Zmod.and (hf2 x3) (Zmod.not K3)) = trap_target h).
      rewrite kami_evalZeroExtendTrunc_32.
      apply Zmod.unsigned_inj. rewrite unsigned_and_mask.
      replace (trap_target h) with (trap_target (mkHW 0 (h_mtvec h) 0 0 0 0 0 0)) by reflexivity.
      rewrite trap_target_unsigned, R2; [reflexivity|].
      pose proof (Zmod.unsigned_range (hf2 x3)) as [Hr | [Hr | Hr]]; [|lia|lia].
      rewrite R2 in Hr. change (2 ^ Z.of_nat 32) with 4294967296 in Hr. change (2 ^ 32) with 4294967296. exact Hr.
    - cbv [rv32PrivNextJ]. cbn [evalExpr]. rewrite HJ. cbv iota.
      cbv [hw_rel]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp trap_hw_i].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      + exact R1.
      + exact R2.
      + change (Zmod.unsigned (Zmod.and (evalZeroExtendTrunc 32 pc) (Zmod.not K3)) = Z.land (Zmod.unsigned pc) (-4)).
        rewrite kami_evalZeroExtendTrunc_32, unsigned_and_mask. reflexivity.
      + exact k32_0.
      + change (Zmod.unsigned (evalZeroExtendTrunc 32 (evalExpr (rv32JTarget nwidth type (VD v1) (VP pc) (VI inst)))) = Zmod.unsigned t).
        rewrite kami_evalZeroExtendTrunc_32, Ht. reflexivity.
      + reflexivity.
      + exact R6.
      + change (encodePrivMode md = (if negb (hf9 x3) then 3 else 0)).
        rewrite R9. destruct (hf9 x3); reflexivity.
      + reflexivity.
  Qed.

  Lemma ev_privValJ_F x3 v1 v2 rdOld pc inst :
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst)) = false ->
    evalExpr (rv32PrivValJ nwidth type x3 v1 v2 rdOld pc inst)
    = evalExpr (rv32PrivVal nwidth type x3 v1 v1 rdOld pc inst).
  Proof. intros HJ. cbv [rv32PrivValJ]. cbn [evalExpr]. rewrite HJ. reflexivity. Qed.

  Lemma ev_privNpcJ_F x3 v1 v2 pc inst :
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst)) = false ->
    evalExpr (rv32PrivNpcJ nwidth type x3 v1 v2 pc inst)
    = evalExpr (rv32PrivNpc nwidth type x3 v1 v1 pc inst).
  Proof. intros HJ. cbv [rv32PrivNpcJ]. cbn [evalExpr]. rewrite HJ. reflexivity. Qed.

  Lemma ev_privNextJ_F x3 v1 v2 pc inst :
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst)) = false ->
    evalExpr (rv32PrivNextJ nwidth type x3 v1 v2 pc inst)
    = evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst).
  Proof. intros HJ. cbv [rv32PrivNextJ]. cbn [evalExpr]. rewrite HJ. reflexivity. Qed.

  Definition hw_postJ x3 (v1 v2 pc inst rdOld: Word.word 32) (regs: Registers) (out: Out) (rd: Z) : Prop :=
    ((o_tr out = true /\ o_regs out = regs)
     \/ o_regs out = setReg rd (evalExpr (rv32PrivValJ nwidth type x3 v1 v2 rdOld pc inst)) regs
     \/ (rd = 0 /\ o_regs out = regs)) /\
    (o_tr out = true -> evalExpr (rv32PrivValJ nwidth type x3 v1 v2 rdOld pc inst) = rdOld) /\
    evalExpr (rv32PrivNpcJ nwidth type x3 v1 v2 pc inst)
    = (match o_npc out with Some p => p | None => pc ^+ $4 end) /\
    hw_rel (evalExpr (rv32PrivNextJ nwidth type x3 v1 v2 pc inst)) (o_h out) (o_md out) /\
    @hw_ok 32 (o_h out).

  Lemma hw_matchesJ x3 h md (v1 v2 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    orb (m_isP (Zmod.unsigned inst)) (evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst))) = true ->
    v1 = getReg regs (bitSlice (Zmod.unsigned inst) 15 20) ->
    v2 = getReg regs (bitSlice (Zmod.unsigned inst) 20 25) ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_postJ x3 v1 v2 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok HPJ Hv1 Hv2 Hout.
    destruct (m_isP (Zmod.unsigned inst)) eqn:HP.
    - assert (HJ: evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst)) = false).
      { apply jmis_nonP. exact HP. }
      pose proof (hw_matches x3 h md v1 pc inst rdOld regs out Hrel Hok HP Hv1 Hout) as Hpost.
      destruct Hpost as (_ & Hregs & Hval & Hnpc & Hnrel & Hnok).
      cbv [hw_postJ]. rewrite ev_privValJ_F, ev_privNpcJ_F, ev_privNextJ_F by exact HJ.
      exact (conj Hregs (conj Hval (conj Hnpc (conj Hnrel Hnok)))).
    - cbn [orb] in HPJ.
      pose proof (jmis_isjump v1 v2 pc inst HPJ) as Hj.
      destruct (decode RV32IM (Zmod.unsigned inst)) as [i | | | | | | | | | ] eqn:Hd; try contradiction Hj.
      destruct (jmis_jump regs v1 v2 pc inst i Hv1 Hv2 Hd Hj) as [HJ' HT].
      rewrite HPJ in HJ'.
      cbn [psem_ins] in Hout. cbv [jump_trap] in Hout. rewrite <- HJ' in Hout.
      injection Hout as <-.
      destruct (hw_jtrap x3 h md v1 v2 pc inst rdOld (jtgt (IInstruction i) regs pc) Hrel Hok HPJ HT)
        as (Hval & Hnpc & Hnrel & Hnok).
      cbv [hw_postJ jtrap trap_out_i o_tr o_regs o_npc o_h o_md].
      refine (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => Hval) (conj Hnpc (conj Hnrel Hnok)))).
  Qed.
End JW.

Section JE.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)}.
  Local Notation nwidth := (Z.to_nat width).
  Local Notation VD := (Var type (SyntaxKind (MemTypes.Data rv32DataBytes))).
  Local Notation VP := (Var type (SyntaxKind (Pc nwidth))).
  Local Notation VI := (Var type (SyntaxKind (MemTypes.Data rv32InstBytes))).

  Lemma isjumpb_isjump ins : isjumpb ins = true -> isjump ins.
  Proof. destruct ins as [i | | | | | | | | | ]; try discriminate; destruct i; first [discriminate | exact (fun _ => I)]. Qed.

  Lemma jmis_eq (regs: Registers) (v1 v2 pc inst: Word.word 32) :
    v1 = getReg regs (bitSlice (Zmod.unsigned inst) 15 20) ->
    v2 = getReg regs (bitSlice (Zmod.unsigned inst) 20 25) ->
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst))
    = jmisb (decode RV32IM (Zmod.unsigned inst)) regs pc.
  Proof.
    intros Hv1 Hv2.
    pose proof (jmis_isjump v1 v2 pc inst) as Hij.
    destruct (decode RV32IM (Zmod.unsigned inst)) as [i | | | | | | | | | ] eqn:Hd;
      try (destruct i); try rewrite Hd in Hij;
      first [ exact (proj1 (jmis_jump regs v1 v2 pc inst _ Hv1 Hv2 Hd I))
            | (cbv [jmisb isjumpb]; cbn [andb];
               destruct (evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst))) eqn:HJ;
               [exfalso; exact (Hij eq_refl) | reflexivity]) ].
  Qed.
End JE.

Section JS.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)}.

  Lemma hshape_j w (regs: Registers) pc :
    jmisb (decode RV32IM w) regs pc = true ->
    match decode RV32IM w with
    | CSRInstruction _ => True
    | InvalidInstruction i => 0 <= i < 2 ^ width
    | IInstruction _ => isjump (decode RV32IM w) /\ ~ jump_ok (decode RV32IM w) regs pc
    | _ => False end.
  Proof.
    intros H. pose proof H as H0.
    destruct (decode RV32IM w) as [i | | | | | | | | c | j] eqn:Hd;
      unfold jmisb in H; apply Bool.andb_true_iff in H; destruct H as [Ej _]; try discriminate Ej.
    pose proof (isjumpb_isjump _ Ej) as Hj.
    split; [exact Hj |].
    intros Hok. apply (jump_ok_jmisb _ _ _ Hj) in Hok.
    rewrite Hok in H0. discriminate H0.
  Qed.
End JS.

Section JF.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)}.
  Local Notation nwidth := (Z.to_nat width).
  Local Notation VD := (Var type (SyntaxKind (MemTypes.Data rv32DataBytes))).
  Local Notation VP := (Var type (SyntaxKind (Pc nwidth))).
  Local Notation VI := (Var type (SyntaxKind (MemTypes.Data rv32InstBytes))).

  Lemma jump_ok_J_false (regs: Registers) (v1 v2 pc inst: Word.word 32) :
    v1 = getReg regs (bitSlice (Zmod.unsigned inst) 15 20) ->
    v2 = getReg regs (bitSlice (Zmod.unsigned inst) 20 25) ->
    jump_ok (decode RV32IM (Zmod.unsigned inst)) regs pc ->
    evalExpr (rv32Jmis nwidth type (VD v1) (VD v2) (VP pc) (VI inst)) = false.
  Proof.
    intros Hv1 Hv2 Hok. rewrite (jmis_eq regs v1 v2 pc inst Hv1 Hv2).
    destruct (jmisb (decode RV32IM (Zmod.unsigned inst)) regs pc) eqn:E; [exfalso | reflexivity].
    assert (Ej: isjumpb (decode RV32IM (Zmod.unsigned inst)) = true).
    { unfold jmisb in E. destruct (isjumpb (decode RV32IM (Zmod.unsigned inst))); [reflexivity | discriminate E]. }
    pose proof (isjumpb_isjump _ Ej) as Hj.
    rewrite (proj1 (jump_ok_jmisb _ _ _ Hj) Hok) in E. discriminate E.
  Qed.

  Lemma guard_nonjump (e: Word.word 32) (regs: Registers) pc (c: Word.word 7) :
    (if weq (evalUniBit (Trunc 7 25) e) c then true else false) = true ->
    Zmod.unsigned c <> 111 -> Zmod.unsigned c <> 103 -> Zmod.unsigned c <> 99 ->
    jump_ok (decode RV32IM (Zmod.unsigned e)) regs pc.
  Proof.
    intros HG N1 N2 N3.
    rewrite isEq_Bit_eqb in HG. apply Z.eqb_eq in HG. rewrite opcode_unsigned in HG.
    apply nonjump_ok. intros Hj.
    destruct (decode RV32IM (Zmod.unsigned e)) as [i | | | | | | | | | ] eqn:Hd; try contradiction Hj.
    destruct (decode_jump_inv _ _ Hj Hd) as [H | [[H _] | [H _]]]; Lia.lia.
  Qed.
End JF.

Section JT.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)}.

  Lemma isjump_isjumpb ins : isjump ins -> isjumpb ins = true.
  Proof. intros H. destruct ins as [i | | | | | | | | | ]; try (exfalso; exact H). destruct i; first [reflexivity | (exfalso; exact H)]. Qed.

  Lemma jmisb_false_ok ins (regs: Registers) pc : jmisb ins regs pc = false -> jump_ok ins regs pc.
  Proof.
    intros H. destruct (isjumpb ins) eqn:Ej.
    - exact (proj2 (jump_ok_jmisb _ _ _ (isjumpb_isjump _ Ej)) H).
    - apply nonjump_ok. intros Hj. rewrite (isjump_isjumpb _ Hj) in Ej. discriminate Ej.
  Qed.

  Lemma psem_jump_regs ins (regs: Registers) h md pc out :
    jmisb ins regs pc = true -> psem_ins ins regs h md pc = Some out ->
    o_regs out = regs /\ o_tr out = true.
  Proof.
    intros Hj Hp.
    destruct ins as [i | | | | | | | | | ]; unfold jmisb in Hj; apply Bool.andb_true_iff in Hj; destruct Hj as [Ej _];
      try discriminate Ej.
    cbn [psem_ins] in Hp. cbv [jump_trap] in Hp.
    destruct (jmisb (IInstruction i) regs pc) eqn:E; [| discriminate Hp].
    injection Hp as <-. cbv [jtrap trap_out_i o_regs o_tr]. split; reflexivity.
  Qed.
End JT.

Section JG.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)}.

  Lemma optype_nonjump {n} (e: Word.word 32) (regs: Registers) pc (opLd opSt opNm c: Word.word n) :
    (if weq opNm c then true else false) = false ->
    (if weq (if (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_LOAD then true else false)
             then opLd
             else if (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_STORE then true else false)
                  then opSt else opNm) c then true else false) = true ->
    jump_ok (decode RV32IM (Zmod.unsigned e)) regs pc.
  Proof.
    intros Hne H.
    destruct (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_LOAD then true else false) eqn:E1.
    - refine (guard_nonjump e regs pc _ E1 _ _ _); vm_compute; discriminate.
    - destruct (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_STORE then true else false) eqn:E2.
      + refine (guard_nonjump e regs pc _ E2 _ _ _); vm_compute; discriminate.
      + rewrite Hne in H. discriminate H.
  Qed.
End JG.

(** ** Des mots non privilégiés : la sûreté privilégiée entraîne la sûreté de base *)
Section PrivToBase.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)} {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (riscv.Platform.MetricRiscvMachine.mkMetricRiscvMachine m mc) cs md).

  Lemma nj_or_j i : nonjump i \/ isjump (IInstruction i).
  Proof. destruct i; first [ (left; exact I) | (right; exact I) ]. Qed.

  Lemma priv_to_base m mc h md z post :
    @hw_ok 32 h ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = false ->
    jump_ok (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)))
            m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc) ->
    mcomp_sat_priv (run1 RV32IM : M unit) (sP m mc (of_hw h) md) (fun _ => post) post ->
    free.interp interp_action (run1 RV32IM : M unit) (riscv.Platform.MetricRiscvMachine.mkMetricRiscvMachine m mc)
                (fun r b' => post (mkMPrivMachine b' (of_hw h) md)).
  Proof.
    intros Hok Hl Hnp Hjok H.
    pose proof (run1_isXAddr4 RV32IM _ _ _ _ _ _ H) as Hx.
    destruct (nonpriv_cases _ Hnp) as [[i Hd] | [[mm Hd] | [Hd | [Hd | [[a [b Hd]] | [Hd Hw0]]]]]].
    - destruct (nj_or_j i) as [Hnj | Hj].
      + exact (run1_transfer RV32IM m mc _ md z _ _ _ (NAP_tail_I i Hnj) Hl Hd H).
      + rewrite Hd in Hjok.
        refine (run1_transfer_safe RV32IM m mc _ md z _ _ _ _ Hl Hd H).
        assert (Hj2: jump_ok (IInstruction i)
                  (RiscvMachine.getRegs (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr (RiscvMachine.getPc m))) m))
                  (RiscvMachine.getPc (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr (RiscvMachine.getPc m))) m))).
        { clear -Hjok. destruct m as [regs pc npc mem xa log tr]. cbn in Hjok |- *. exact Hjok. }
        exact (Safe_tail_jump _ (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr (RiscvMachine.getPc m))) m) (MetricLogging.addMetricLoads 1 mc) Hj Hj2).
    - exact (run1_transfer RV32IM m mc _ md z _ _ _ (NAP_tail_M mm) Hl Hd H).
    - exact (run1_transfer RV32IM m mc _ md z _ _ _ NAP_tail_uret Hl Hd H).
    - exfalso.
      destruct (run1_priv (Hw := eq_refl) RV32IM m mc h md z (CSRInstruction Wfi) post Hok I Hx Hl Hd H) as (out & le & Hp & _).
      cbn [psem_ins psem_ci] in Hp. discriminate Hp.
    - exfalso.
      destruct (run1_priv (Hw := eq_refl) RV32IM m mc h md z (CSRInstruction (Sfence_vma a b)) post Hok I Hx Hl Hd H) as (out & le & Hp & _).
      cbn [psem_ins psem_ci] in Hp. discriminate Hp.
    - exfalso.
      assert (Hr: 0 <= Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) < 2 ^ width).
      { pose proof (Zmod.unsigned_range (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) as [R | [R | R]]; [| lia | lia].
        change (2 ^ width) with 4294967296. change (2 ^ (8 * Z.of_nat 4)) with 4294967296 in R. exact R. }
      destruct (run1_priv (Hw := eq_refl) RV32IM m mc h md z (InvalidInstruction (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) post Hok Hr Hx Hl Hd H) as (out & le & Hp & _).
      cbn [psem_ins] in Hp.
      rewrite Hw0 in Hp. discriminate Hp.
  Qed.
End PrivToBase.

(** ** Compléments sur les résultats privilégiés *)
Section OutFacts.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)} {mmio_spec: MMIOSpec}.

  (** La machine finale de [apply_out], champ par champ. *)
  Lemma apply_out_fields (o: Out) (m: RiscvMachine.RiscvMachine) (mc: MetricLogging.MetricLog) :
    exists regs' pc' npc' mem' xa' log' trace' mt',
      apply_out o m mc =
      mkMPrivMachine (riscv.Platform.MetricRiscvMachine.mkMetricRiscvMachine
                        (RiscvMachine.mkRiscvMachine regs' pc' npc' mem' xa' log' trace') mt')
                     (of_hw (o_h o)) (o_md o) /\
      regs' = o_regs o /\ mem' = m.(RiscvMachine.getMem) /\ xa' = m.(RiscvMachine.getXAddrs) /\
      log' = m.(RiscvMachine.getLog) /\
      pc' = (match o_npc o with Some p => p | None => m.(RiscvMachine.getNextPc) end) /\
      npc' = Zmod.add pc' 4.
  Proof.
    destruct m as [regs pc npc mem xa log trace].
    cbv [apply_out]. destruct (o_npc o) as [p |]; cbn;
      do 8 eexists; (split; [reflexivity |]); repeat split; reflexivity.
  Qed.

  Lemma setReg_put r (v: bits 32) (regs: Registers) : 0 < r < 32 -> setReg r v regs = map.put regs r v.
  Proof.
    intros [H1 H2]. unfold setReg.
    replace (((0 <? r) && (r <? 32))%bool) with true by (symmetry; apply Bool.andb_true_iff; split; apply Z.ltb_lt; lia).
    reflexivity.
  Qed.

  Definition ok_out (out: Out (Registers := Registers)) : Prop :=
    match o_npc out with Some p => regToZ_unsigned p mod 4 = 0 | None => True end.

  Lemma csr_out_ok ci regs h md pc out :
    ok_out (trap_out h md pc 2 regs) -> csr_out ci regs h md pc = Some out -> ok_out out.
  Proof.
    intros Ht H. cbv [csr_out] in H.
    destruct (perm_trap md (csr_isw ci) (csr_addr_of ci)); [injection H as <-; exact Ht |].
    destruct (ccls_of (riscv.Spec.CSR.lookupCSR (csr_addr_of ci)));
      first [discriminate H | (injection H as <-; first [exact Ht | exact I])].
  Qed.

  (** Les cibles de saut sont alignées. *)
  Lemma out_aligned ins regs h md pc out :
    @hw_ok 32 h ->
    psem_ins ins regs h md pc = Some out -> ok_out out.
  Proof.
    intros Hok H.
    destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9).
    cbv [u32] in O2, O3. change (2 ^ width) with 4294967296 in O2, O3. change (2 ^ 32) with 4294967296 in O2, O3.
    assert (Ht2: forall md' pc' cause info regs', ok_out (trap_out_i h md' pc' cause info regs')).
    { intros. cbv [ok_out trap_out_i o_npc trap_target].
      rewrite (regToZ_ZToReg_small).
      - apply Z.mod_mul. lia.
      - change (2 ^ width) with 4294967296.
        rewrite Z.shiftl_div_pow2 by lia. change (2 ^ - -2) with 4.
        pose proof (Z.mul_div_le (h_mtvec h) 4 ltac:(lia)).
        pose proof (Z.div_pos (h_mtvec h) 4 ltac:(lia) ltac:(lia)).
        lia. }
    assert (Ht: forall md' pc' cause regs', ok_out (trap_out h md' pc' cause regs'))
      by (intros; exact (Ht2 md' pc' cause 0 regs')).
    assert (Hm: regToZ_unsigned (ZToReg (h_mepc h) : word) mod 4 = 0).
    { rewrite (regToZ_ZToReg_small) by (match goal with |- context [2 ^ ?w] => replace (2 ^ w) with 4294967296 by reflexivity end; lia).
      pose proof (Z.land_ones (h_mepc h) 2 ltac:(lia)). change (Z.ones 2) with 3 in H0. change (2 ^ 2) with 4 in H0.
      rewrite <- H0. exact O4. }
    cbv [psem_ins] in H.
    destruct ins as [i0 | m0 | a0 | f0 | i64 | m64 | a64 | f64 | c | j]; try discriminate H.
    - cbv [jump_trap] in H. destruct (jmisb _ _ _); [| discriminate H].
      injection H as <-. cbv [jtrap]. apply Ht2.
    - destruct c; cbn [psem_ci] in H;
        first [ exact (csr_out_ok _ _ _ _ _ _ (Ht md pc 2 regs) H)
              | (injection H as <-; exact I)
              | (destruct md; try discriminate H; injection H as <-; apply Ht)
              | (injection H as <-; apply Ht)
              | idtac ].
      destruct (PrivMode_ltb md Machine); [injection H as <-; apply Ht |].
      injection H as <-. exact Hm.
    - destruct (memop j); [discriminate H |]. injection H as <-. apply Ht2.
  Qed.
End OutFacts.

(** ** Les mots privilégiés échouent sur la plateforme de base *)
Section BasePriv.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)} {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).
  Local Notation mkM := riscv.Platform.MetricRiscvMachine.mkMetricRiscvMachine.

  (** Programmes dont toute exécution rencontre une primitive que la plateforme de base refuse
      ([getPrivMode], [getCSRField]), éventuellement après des primitives ordinaires. *)
  Inductive FP : forall {A: Type}, M A -> Prop :=
  | FP_mode A (k: PrivMode -> M A) : FP (Bind getPrivMode k)
  | FP_csrf A f (k: Z -> M A) : FP (Bind (getCSRField f) k)
  | FP_pc A (k: word -> M A) : (forall pc, FP (k pc)) -> FP (Bind getPC k)
  | FP_leak A e (k: unit -> M A) : FP (k tt) -> FP (Bind (leakEvent e) k)
  | FP_bind A B (m: M A) (k: A -> M B) : FP m -> FP (Bind m k).

  Lemma FP_false {A} (m: M A) : FP m ->
    forall b post, free.interp interp_action m b post -> False.
  Proof.
    intros Hm. induction Hm as [A k | A f k | A k Hk IH | A e k Hk IH | A B m k Hm IH]; intros b post Hi.
    - rewrite base_bind in Hi. exact Hi.
    - rewrite base_bind in Hi. exact Hi.
    - rewrite base_bind in Hi. destruct b as [m0 mc0]. destruct m0. exact (IH _ _ _ Hi).
    - rewrite base_bind in Hi. destruct b as [m0 mc0]. destruct m0. exact (IH _ _ Hi).
    - rewrite base_bind in Hi. exact (IH _ _ Hi).
  Qed.

  Lemma tail_of_csr c :
    tail_of (CSRInstruction c) =
    Bind (leakEvent None) (fun _ => Bind (Execute.execute (CSRInstruction c)) (fun _ => endCycleNormal)).
  Proof. reflexivity. Qed.

  Lemma tail_of_invalid i :
    tail_of (InvalidInstruction i) =
    Bind (leakEvent None) (fun _ => Bind (Execute.execute (InvalidInstruction i)) (fun _ => endCycleNormal)).
  Proof. reflexivity. Qed.

  Definition PrivIns (ins: Instruction) : Prop :=
    match ins with
    | CSRInstruction (Csrrw _ _ _) | CSRInstruction (Csrrs _ _ _) | CSRInstruction (Csrrc _ _ _)
    | CSRInstruction (Csrrwi _ _ _) | CSRInstruction (Csrrsi _ _ _) | CSRInstruction (Csrrci _ _ _)
    | CSRInstruction Ecall | CSRInstruction Ebreak | CSRInstruction Mret | CSRInstruction Sret
    | InvalidInstruction _ => True
    | _ => False
    end.

  Lemma FP_raise (info: word) : FP (raiseExceptionWithInfo (ZToReg 0) (ZToReg 0) info : M unit).
  Proof.
    cbv [raiseExceptionWithInfo]. apply FP_pc. intros pc. apply FP_csrf.
  Qed.

  Ltac fp :=
    first [ apply FP_mode | apply FP_csrf
          | (apply FP_pc; intro; fp)
          | (apply FP_leak; fp)
          | (apply FP_bind; fp) ].

  Lemma FP_tail ins : PrivIns ins -> FP (tail_of ins).
  Proof.
    intros H. destruct ins as [i0 | m0 | a0 | f0 | i64 | m64 | a64 | f64 | c | j]; try contradiction H.
    - rewrite tail_of_csr. apply FP_leak. apply FP_bind.
      destruct c; try contradiction H;
        cbv [Execute.execute ExecuteCSR.execute ExecuteCSR.checkPermissions Machine.raiseException raiseExceptionWithInfo]; fp.
    - rewrite tail_of_invalid. apply FP_leak. apply FP_bind.
      cbv [Execute.execute raiseExceptionWithInfo]; fp.
  Qed.

  Lemma base_getPC_e m mc (post: word -> MetricRiscvMachine -> Prop) :
    free.interp interp_action (getPC : M word) (mkM m mc) post -> post m.(RiscvMachine.getPc) (mkM m mc).
  Proof. destruct m; intros H; exact H. Qed.

  Lemma base_leak_e e m mc post :
    free.interp interp_action (leakEvent e : M unit) (mkM m mc) post ->
    post tt (mkM (RiscvMachine.withLeakageEvent e m) mc).
  Proof. destruct m; intros H; exact H. Qed.

  Lemma base_loadWord_fetch_e a z m mc post :
    Memory.load_Z m.(RiscvMachine.getMem) a 4 = Some z ->
    free.interp interp_action (Machine.loadWord Fetch a : M _) (mkM m mc) post ->
    post (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) (mkM m (MetricLogging.addMetricLoads 1 mc)).
  Proof.
    intros Hl H. destruct m. cbn [RiscvMachine.getMem] in Hl.
    cbv [free.interp] in H. cbn [free.interp_fix free.interp_body] in H.
    cbv [interp_action MinimalMMIO.interpret_action] in H. cbn in H.
    destruct H as [_ H]. cbn in H. rewrite Hl in H. exact H.
  Qed.

  Lemma base_priv_false m mc z post ins :
    PrivIns ins ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = ins ->
    free.interp interp_action (run1 RV32IM : M unit) (mkM m mc) post -> False.
  Proof.
    intros HP Hl Hd H. destruct m as [regs pc npc mem xaddrs log trace].
    cbv [run1] in H.
    rewrite base_bind in H. apply base_getPC_e in H. cbn beta in H.
    rewrite base_bind in H. apply base_leak_e in H. cbn beta in H.
    rewrite base_bind in H. apply (base_loadWord_fetch_e _ z _ _ _) in H; [| exact Hl]. cbn beta in H.
    rewrite Hd in H.
    exact (FP_false _ (FP_tail ins HP) _ _ H).
  Qed.
End BasePriv.

Section PrivInsOk.
  Lemma priv_ins_ok (w: Z) :
    0 <= w < 4294967296 -> m_isP w = true -> PrivIns (decode RV32IM w).
  Proof.
    intros Hw HP. cbv [m_isP] in HP. repeat rewrite Bool.orb_true_iff in HP.
    destruct HP as [[[[HP | HP] | HP] | [HP | HP]] | HP].
    - (* Zicsr *)
      cbv [m_isCsr] in HP. apply Bool.andb_true_iff in HP. destruct HP as [Hop HP].
      apply Bool.andb_true_iff in HP. destruct HP as [HP0 HP4].
      apply Z.eqb_eq in Hop. apply Bool.negb_true_iff, Z.eqb_neq in HP0, HP4.
      pose proof (bitSlice_range_ex w 12 15 ltac:(split; lia)) as H3.
      change (2 ^ (15 - 12)) with 8 in H3.
      assert (Hf: six (bitSlice w 12 15)) by (cbv [six]; lia).
      rewrite (decode_csr _ _ Hop eq_refl Hf).
      destruct Hf as [E | [E | [E | [E | [E | E]]]]]; rewrite E; exact I.
    - pose proof (isSys_word _ _ Hw HP) as E. rewrite Z.mul_0_l, Z.add_0_r in E. rewrite E. vm_compute. exact I.
    - pose proof (isSys_word _ _ Hw HP) as E. change (115 + 1 * 1048576) with 1048691 in E. rewrite E. vm_compute. exact I.
    - pose proof (isSys_word _ _ Hw HP) as E. change (115 + 770 * 1048576) with 807403635 in E. rewrite E. vm_compute. exact I.
    - pose proof (isSys_word _ _ Hw HP) as E. change (115 + 258 * 1048576) with 270532723 in E. rewrite E. vm_compute. exact I.
    - cbv [m_ill] in HP. apply Bool.negb_true_iff in HP.
      rewrite (legal_sound _ HP). exact I.
  Qed.
End PrivInsOk.

Section BasePrivWord.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)} {mmio_spec: MMIOSpec}.

  (** Si le mot lu est privilégié pour le matériel, [run1] n'est pas sûr sur la plateforme de base. *)
  Lemma base_word_priv_false m mc z post :
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = true ->
    free.interp interp_action (run1 RV32IM : free action result unit)
                (riscv.Platform.MetricRiscvMachine.mkMetricRiscvMachine m mc) post -> False.
  Proof.
    intros Hl HP H.
    pose proof (Zmod.unsigned_range (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) as [R | [R | R]]; [| lia | lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in R.
    exact (base_priv_false m mc z post _ (priv_ins_ok _ R HP) Hl eq_refl H).
  Qed.

  (** Version sur la queue de [run1], telle que les preuves de Kami la voient. *)
  Lemma base_tail_priv_false (inst: Word.word 32) b post :
    m_isP (Zmod.unsigned inst) = true ->
    free.interp interp_action (tail_of (decode RV32IM (Zmod.unsigned inst)) : free action result unit) b post -> False.
  Proof.
    intros HP H.
    pose proof (Zmod.unsigned_range inst) as [R | [R | R]]; [| lia | lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in R.
    exact (FP_false _ (FP_tail _ (priv_ins_ok _ R HP)) _ _ H).
  Qed.
End BasePrivWord.

Section JB.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)} {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).
  Local Notation mkM := riscv.Platform.MetricRiscvMachine.mkMetricRiscvMachine.

  Lemma bf_assoc {A B C} (m: M A) (f: A -> M B) (g: B -> M C) b post :
    free.interp interp_action (Bind (Bind m f) g) b post ->
    free.interp interp_action (Bind m (fun x => Bind (f x) g)) b post.
  Proof. intros H. replace (Bind m (fun x => Bind (f x) g)) with (Bind (Bind m f) g) by exact (free.bind_assoc m f g). exact H. Qed.
  Lemma bf_ret {A B} (x: A) (k: A -> M B) b post :
    free.interp interp_action (Bind (Monads.Return x) k) b post -> free.interp interp_action (k x) b post.
  Proof. intros H. exact H. Qed.
  Lemma bf_getPC {A} (k: word -> M A) m mc post :
    free.interp interp_action (Bind getPC k) (mkM m mc) post ->
    free.interp interp_action (k m.(RiscvMachine.getPc)) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bf_getRegister {A} x (k: word -> M A) m mc post :
    free.interp interp_action (Bind (getRegister x) k) (mkM m mc) post ->
    free.interp interp_action (k (getReg m.(RiscvMachine.getRegs) x)) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bf_leak {A} e (k: unit -> M A) m mc post :
    free.interp interp_action (Bind (leakEvent e) k) (mkM m mc) post ->
    free.interp interp_action (k tt) (mkM (RiscvMachine.withLeakageEvent e m) mc) post.
  Proof. destruct m; intros H; exact H. Qed.

  Ltac bf1 H :=
    lazymatch type of H with
    | free.interp _ (Bind (Bind _ _) _) _ _ => apply bf_assoc in H
    | free.interp _ (Bind (Monads.Return _) _) _ _ => apply bf_ret in H
    | free.interp _ (Bind getPC _) _ _ => apply bf_getPC in H
    | free.interp _ (Bind (getRegister _) _) _ _ => apply bf_getRegister in H
    | free.interp _ (Bind (leakEvent _) _) _ _ => apply bf_leak in H
    end.

  Ltac closeJ H Hok :=
    lazymatch type of H with
    | free.interp _ (Bind (if ?c then _ else _) _) _ _ =>
        let E := fresh "E" in destruct c eqn:E; cbv iota in H; closeJ H Hok
    | free.interp _ (Bind (raiseExceptionWithInfo _ _ _) _) _ _ =>
        exact (FP_false _ (FP_bind _ _ _ _ (FP_raise _)) _ _ H)
    | _ => exfalso; apply Hok; congruence
    end.

  Lemma base_tail_jump_false m mc ins post :
    isjump ins -> ~ jump_ok ins m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc) ->
    free.interp interp_action (tail_of ins : M unit) (mkM m mc) post -> False.
  Proof.
    destruct m as [regs pc npc mem xa log trace]. cbn [RiscvMachine.getRegs RiscvMachine.getPc].
    intros Hj Hok H. unfold tail_of in H.
    destruct ins as [i | | | | | | | | | ]; try contradiction Hj. destruct i; try contradiction Hj;
      cbv [jump_ok] in Hok; unfold misal in Hok;
      cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I Execute.execute ExecuteI.execute when] in H.
    all: repeat (bf1 H; cbn [RiscvMachine.getPc RiscvMachine.getRegs RiscvMachine.withLeakageEvent] in H).
    all: closeJ H Hok.
  Qed.
End JB.

Section JB2.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)} {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).
  Local Notation mkM := riscv.Platform.MetricRiscvMachine.mkMetricRiscvMachine.

  Lemma base_tail_jmis_false (inst: Word.word 32) m mc post :
    jmisb (decode RV32IM (Zmod.unsigned inst)) m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc) = true ->
    free.interp interp_action (tail_of (decode RV32IM (Zmod.unsigned inst)) : M unit) (mkM m mc) post -> False.
  Proof.
    intros Hj H. pose proof Hj as Hj0.
    destruct (decode RV32IM (Zmod.unsigned inst)) as [i | | | | | | | | c | j] eqn:Hd;
      unfold jmisb in Hj; apply Bool.andb_true_iff in Hj; destruct Hj as [Ej _]; try discriminate Ej.
    pose proof (isjumpb_isjump _ Ej) as Hjp.
    refine (base_tail_jump_false m mc _ post Hjp _ H).
    intros Hok. apply (jump_ok_jmisb _ _ _ Hjp) in Hok. rewrite Hok in Hj0. discriminate Hj0.
  Qed.
End JB2.
