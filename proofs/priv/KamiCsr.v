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
    (c = Sfence_vma rs1 rs2 /\ andb (Z.eqb rd 0) (Z.eqb f7 funct7_SFENCE_VMA) = true) \/
    (c = Ecall /\ rd = 0 /\ rs1 = 0 /\ f12 = 0) \/
    (c = Ebreak /\ rd = 0 /\ rs1 = 0 /\ f12 = 1) \/ (c = Uret /\ rd = 0 /\ rs1 = 0 /\ f12 = 2) \/
    (c = Sret /\ rd = 0 /\ rs1 = 0 /\ f12 = 258) \/ (c = Mret /\ rd = 0 /\ rs1 = 0 /\ f12 = 770) \/
    (c = Wfi /\ rd = 0 /\ rs1 = 0 /\ f12 = 261) \/ c = InvalidCSR.
  Proof.
    unfold sysD. intros <-.
    destruct (andb (Z.eqb rd 0) (Z.eqb f7 funct7_SFENCE_VMA)) eqn:E1; [left; exact (conj eq_refl eq_refl) |].
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_ECALL))) eqn:E2.
    { right; left. exact (conj eq_refl (ex3 _ _ _ _ E2)). }
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_EBREAK))) eqn:E3.
    { right; right; left. exact (conj eq_refl (ex3 _ _ _ _ E3)). }
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_URET))) eqn:E4.
    { right; right; right; left. exact (conj eq_refl (ex3 _ _ _ _ E4)). }
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_SRET))) eqn:E5.
    { right; right; right; right; left. exact (conj eq_refl (ex3 _ _ _ _ E5)). }
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_MRET))) eqn:E6.
    { right; right; right; right; right; left. exact (conj eq_refl (ex3 _ _ _ _ E6)). }
    destruct (andb (Z.eqb rd 0) (andb (Z.eqb rs1 0) (Z.eqb f12 funct12_WFI))) eqn:E7.
    { right; right; right; right; right; right; left. exact (conj eq_refl (ex3 _ _ _ _ E7)). }
    right; right; right; right; right; right; right. reflexivity.
  Qed.

  (** Aucun mot SYSTEM que le matériel ne juge pas privilégié ne se décode en instruction CSR (A3.0 : [wfi] et
      [sfence.vma] sont privilégiés ; isa-conf2 : [uret] aussi). *)
  Lemma decode_csr_nonpriv_aux (w: Z) ci :
    bitSlice w 0 7 = 115 -> bitSlice w 12 15 = 0 ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) 0)) = false ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) 1)) = false ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) 770)) = false ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) 258)) = false ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) 261)) = false ->
    andb (Z.eqb (bitSlice w 7 12) 0) (Z.eqb (bitSlice w 25 32) 9) = false ->
    andb (Z.eqb (bitSlice w 7 12) 0) (andb (Z.eqb (bitSlice w 15 20) 0) (Z.eqb (bitSlice w 20 32) 2)) = false ->
    decode RV32IM w = CSRInstruction ci ->
    False.
  Proof.
    intros Hop Hf3 N0 N1 N770 N258 N261 NSF N2 Hd.
    rewrite (decode_sys0 w Hop Hf3) in Hd. cbv zeta in Hd.
    destruct (isValidCSR (sysD _ _ _ _ _)) eqn:Hv; [| discriminate Hd].
    injection Hd as Hd.
    destruct (sysD_cases _ _ _ _ _ _ Hd) as [E | [E | [E | [E | [E | [E | [E | E]]]]]]].
    - destruct E as [E1 E2]. exfalso.
      assert (E2': andb (Z.eqb (bitSlice w 7 12) 0) (Z.eqb (bitSlice w 25 32) 9) = true) by exact E2.
      rewrite NSF in E2'. discriminate E2'.
    - destruct E as [E1 [E2 [E3 E4]]]. exfalso. rewrite E2, E3, E4 in N0. cbn in N0. discriminate N0.
    - destruct E as [E1 [E2 [E3 E4]]]. exfalso. rewrite E2, E3, E4 in N1. cbn in N1. discriminate N1.
    - destruct E as [E1 [E2 [E3 E4]]]. rewrite E2, E3, E4 in N2. cbn in N2. discriminate N2.
    - destruct E as [E1 [E2 [E3 E4]]]. exfalso. rewrite E2, E3, E4 in N258. cbn in N258. discriminate N258.
    - destruct E as [E1 [E2 [E3 E4]]]. exfalso. rewrite E2, E3, E4 in N770. cbn in N770. discriminate N770.
    - destruct E as [E1 [E2 [E3 E4]]]. exfalso. rewrite E2, E3, E4 in N261. cbn in N261. discriminate N261.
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

  (** isa-conf : tranches de l'adresse CSR (12 bits) lues par [rv32CsrExists]. *)
  Local Notation VA := (Var type (SyntaxKind (Bit 12))).
  Lemma ex_hi7 (a: Word.word 12) : Zmod.unsigned (evalUniBit (ConstExtract 5 7 0) a) = bitSlice (Zmod.unsigned a) 5 12.
  Proof. change (evalUniBit (ConstExtract 5 7 0) a) with (evalExpr (UniBit (ConstExtract 5 7 0) (VA a))). field_tac. Qed.
  Lemma ex_lo5 (a: Word.word 12) : Zmod.unsigned (evalUniBit (ConstExtract 0 5 7) a) = bitSlice (Zmod.unsigned a) 0 5.
  Proof. change (evalUniBit (ConstExtract 0 5 7) a) with (evalExpr (UniBit (ConstExtract 0 5 7) (VA a))). field_tac. Qed.
  Lemma ex_hi9 (a: Word.word 12) : Zmod.unsigned (evalUniBit (ConstExtract 3 9 0) a) = bitSlice (Zmod.unsigned a) 3 12.
  Proof. change (evalUniBit (ConstExtract 3 9 0) a) with (evalExpr (UniBit (ConstExtract 3 9 0) (VA a))). field_tac. Qed.
  Lemma ex_lo3 (a: Word.word 12) : Zmod.unsigned (evalUniBit (ConstExtract 0 3 9) a) = bitSlice (Zmod.unsigned a) 0 3.
  Proof. change (evalUniBit (ConstExtract 0 3 9) a) with (evalExpr (UniBit (ConstExtract 0 3 9) (VA a))). field_tac. Qed.
  Lemma ex_hi10 (a: Word.word 12) : Zmod.unsigned (evalUniBit (ConstExtract 2 10 0) a) = bitSlice (Zmod.unsigned a) 2 12.
  Proof. change (evalUniBit (ConstExtract 2 10 0) a) with (evalExpr (UniBit (ConstExtract 2 10 0) (VA a))). field_tac. Qed.
  Lemma ex_hi8 (a: Word.word 12) : Zmod.unsigned (evalUniBit (ConstExtract 4 8 0) a) = bitSlice (Zmod.unsigned a) 4 12.
  Proof. change (evalUniBit (ConstExtract 4 8 0) a) with (evalExpr (UniBit (ConstExtract 4 8 0) (VA a))). field_tac. Qed.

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

  (** Champs de la valeur écrite dans mstatus, mie, mip (A3.0). *)
  Lemma b3_unsigned (e: Expr type (SyntaxKind (Bit 32))) :
    Zmod.unsigned (evalExpr (UniBit (ConstExtract 3 1 28) e)) = bitSlice (Zmod.unsigned (evalExpr e)) 3 4.
  Proof. field_tac. Qed.
  Lemma b7_unsigned (e: Expr type (SyntaxKind (Bit 32))) :
    Zmod.unsigned (evalExpr (UniBit (ConstExtract 7 1 24) e)) = bitSlice (Zmod.unsigned (evalExpr e)) 7 8.
  Proof. field_tac. Qed.
  Lemma b11_unsigned (e: Expr type (SyntaxKind (Bit 32))) :
    Zmod.unsigned (evalExpr (UniBit (ConstExtract 11 1 20) e)) = bitSlice (Zmod.unsigned (evalExpr e)) 11 12.
  Proof. field_tac. Qed.
  Lemma b21_unsigned (e: Expr type (SyntaxKind (Bit 32))) :
    Zmod.unsigned (evalExpr (UniBit (ConstExtract 21 1 10) e)) = bitSlice (Zmod.unsigned (evalExpr e)) 21 22.
  Proof. field_tac. Qed.
  Lemma b17_unsigned (e: Expr type (SyntaxKind (Bit 32))) :
    Zmod.unsigned (evalExpr (UniBit (ConstExtract 17 1 14) e)) = bitSlice (Zmod.unsigned (evalExpr e)) 17 18.
  Proof. field_tac. Qed.
  Lemma mpp_unsigned (e: Expr type (SyntaxKind (Bit 32))) :
    Zmod.unsigned (evalExpr (UniBit (ConstExtract 11 2 19) e)) = bitSlice (Zmod.unsigned (evalExpr e)) 11 13.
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
  Definition hf10 (x: fullType type (SyntaxKind rv32PrivK)) : bool :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1))))))))).
  Definition hf11 (x: fullType type (SyntaxKind rv32PrivK)) : bool :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))))))))).
  Definition hf12 (x: fullType type (SyntaxKind rv32PrivK)) : bool :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1))))))))))).
  Definition hf13 (x: fullType type (SyntaxKind rv32PrivK)) : bool :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))))))))))).

  Definition hf14 (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1))))))))))))).
  Definition hf15 (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))))))))))))).
  Definition hf16 (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1))))))))))))))).
  Definition hf17 (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))))))))))))))).
  Definition hf18 (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1))))))))))))))))).

  (** isa-conf2 : [tw] et [mprv], ajoutés à la fin de la structure. *)
  Definition hf19 (x: fullType type (SyntaxKind rv32PrivK)) : bool :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1)))))))))))))))))).
  Definition hf20 (x: fullType type (SyntaxKind rv32PrivK)) : bool :=
    x (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS (Fin.FS Fin.F1))))))))))))))))))).

  Definition hw_rel (x: fullType type (SyntaxKind rv32PrivK)) (h: HW) (md: PrivMode) : Prop :=
    Zmod.unsigned (hf1 x) = h_mscratch h /\ Zmod.unsigned (hf2 x) = h_mtvec h /\
    Zmod.unsigned (hf3 x) = h_mepc h /\ Zmod.unsigned (hf4 x) = h_mcause h /\
    Zmod.unsigned (hf5 x) = h_mtval h /\
    h_mie h = (if hf6 x then 1 else 0) /\ h_mpie h = (if hf7 x then 1 else 0) /\
    h_mpp h = (if hf8 x then 3 else 0) /\ md = (if hf9 x then User else Machine) /\
    h_mtie h = (if hf10 x then 1 else 0) /\ h_msie h = (if hf11 x then 1 else 0) /\
    h_meie h = (if hf12 x then 1 else 0) /\ h_msip h = (if hf13 x then 1 else 0) /\
    Zmod.unsigned (hf14 x) = h_pmpcfg0 h /\ Zmod.unsigned (hf15 x) = h_pmpaddr0 h /\
    Zmod.unsigned (hf16 x) = h_pmpaddr1 h /\ Zmod.unsigned (hf17 x) = h_pmpaddr2 h /\
    Zmod.unsigned (hf18 x) = h_pmpaddr3 h /\
    h_tw h = (if hf19 x then 1 else 0) /\ h_mprv h = (if hf20 x then 1 else 0).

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

  (** Constantes de A3.0 : adresses de mstatus, mie, mip, sstatus, sie, sip ; mots de bits. *)
  Lemma k_c12_768 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MSTATUS) = 768.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_772 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MIE) = 772.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_836 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_MIP) = 836.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_256 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_SSTATUS) = 256.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_260 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_SIE) = 260.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_324 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_SIP) = 324.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_928 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_PMPCFG0) = 928.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_944 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_PMPADDR0) = 944.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_945 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_PMPADDR1) = 945.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_946 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_PMPADDR2) = 946.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_c12_947 : Zmod.unsigned (evalConstT (k := Bit 12) $kcsr_PMPADDR3) = 947.
  Proof. vm_compute; reflexivity. Qed.
  Lemma k_b2_0z : Zmod.unsigned (evalConstT (k := Bit 2) $0) = 0.
  Proof. vm_compute; reflexivity. Qed.
  Definition K8 : Word.word 32 := evalConstT (k := Bit 32) $8.
  Definition K128 : Word.word 32 := evalConstT (k := Bit 32) $128.
  Definition K2048 : Word.word 32 := evalConstT (k := Bit 32) $2048.
  Definition K6144 : Word.word 32 := evalConstT (k := Bit 32) $kmask_MPP.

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
  (** [sfence.vma] : opcode SYSTEM, funct3 = 0, rd = 0, funct7 = 9 (rs1, rs2 quelconques). *)
  Definition m_isSfence (w: Z) : bool :=
    andb (andb (andb (Z.eqb (bitSlice w 0 7) 115) (Z.eqb (bitSlice w 12 15) 0)) (Z.eqb (bitSlice w 7 12) 0))
         (Z.eqb (bitSlice w 25 32) 9).
  (** Un mot est privilégié pour le matériel : Zicsr, ecall, ebreak, mret, sret, ou illégal
      ([m_ill] de DecodeValid.v : ni valide ni d'opcode LOAD, STORE ou BRANCH), ou (A3.0) [wfi], que la
      plateforme privilégiée exécute comme un NOP et que la plateforme de base refuse (il lit le mode et [TW]),
      ou [sfence.vma] et (isa-conf2) [uret], qui lèvent l'instruction illégale. *)
  Definition m_isP (w: Z) : bool :=
    orb (orb (orb (orb (orb (m_isCsr w) (m_isSys w 0)) (m_isSys w 1)) (orb (m_isSys w 770) (m_isSys w 258)))
             (m_ill w))
        (orb (m_isSys w 261) (orb (m_isSfence w) (m_isSys w 2))).
  Definition m_wen (w: Z) : bool :=
    orb (orb (Z.eqb (bitSlice w 12 15) 1) (Z.eqb (bitSlice w 12 15) 5)) (negb (Z.eqb (bitSlice w 15 20) 0)).
  (** isa-conf : trap d'accès CSR si privilège insuffisant, écriture d'une CSR en lecture seule, ou CSR inexistante
      ([ExecuteCSR.csr_exists], patches/riscv-coq/0004 ; le matériel en a une copie, [rv32CsrExists]). *)
  Definition m_csrTrap (um: bool) (w: Z) : bool :=
    andb (m_isCsr w)
         (orb (orb (andb um (Z.eqb (bitSlice w 28 29) 1))
                   (andb (Z.eqb (bitSlice w 30 32) 3) (m_wen w)))
              (negb (ExecuteCSR.csr_exists (bitSlice w 20 32)))).
  (** isa-conf2 : [uret] et [sfence.vma] lèvent l'instruction illégale ([rv32TrapNow]). *)
  Definition m_trap (um: bool) (w: Z) : bool :=
    orb (orb (orb (orb (orb (orb (orb (m_csrTrap um w) (m_isSys w 0)) (m_isSys w 1)) (m_isSys w 258))
             (m_ill w)) (andb (m_isSys w 770) um)) (m_isSys w 2)) (m_isSfence w).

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
    cbv [rv32IsEcall rv32IsEbreak rv32IsMret rv32IsSret rv32IsWfi rv32IsSys m_isSys];
    cbn [evalExpr evalUniBool evalBinBool evalBinBit evalUniBit];
    rewrite !isEq_Bit_eqb, opcode_unsigned, funct3_unsigned, rd_unsigned, rs1_unsigned, csr12_unsigned;
    rewrite k_sys, k_f30, k_r50;
    first [rewrite k_c12_0 | rewrite k_c12_1 | rewrite k_c12_770 | rewrite k_c12_258 | rewrite k_c12_261
          | rewrite k_c12_2];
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
  Lemma ev_wfi (inst: Word.word 32) :
    evalExpr (rv32IsWfi type (VI inst)) = m_isSys (Zmod.unsigned inst) 261.
  Proof. ev_sys. Qed.
  Lemma ev_uret (inst: Word.word 32) :
    evalExpr (rv32IsSys type (VI inst) 2) = m_isSys (Zmod.unsigned inst) 2.
  Proof. ev_sys. Qed.
  Lemma ev_sfence (inst: Word.word 32) :
    evalExpr (rv32IsSfence type (VI inst)) = m_isSfence (Zmod.unsigned inst).
  Proof.
    cbv [rv32IsSfence m_isSfence]. cbn [evalExpr evalUniBool evalBinBool evalBinBit evalUniBit].
    rewrite !isEq_Bit_eqb, opcode_unsigned, funct3_unsigned, rd_unsigned, funct7_unsigned.
    rewrite k_sys, k_f30, k_r50, k_f79. reflexivity.
  Qed.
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
    rewrite ev_isCsr, ev_ecall, ev_ebreak, ev_mret, ev_sret, ev_ill, ev_wfi, ev_sfence, ev_uret. reflexivity.
  Qed.

  Lemma ev_privIs_false x3 v1 pc inst :
    m_isP (Zmod.unsigned inst) = false ->
    evalExpr (rv32PrivIs nwidth type x3 v1 v1 pc inst) = false.
  Proof. intros H. rewrite ev_privIs. exact H. Qed.

  (** isa-conf : la carte des CSR existantes du matériel est celle de la spécification. *)
  Lemma ev_exists (inst: Word.word 32) :
    evalExpr (rv32CsrExists type (getOffsetIE (VI inst))) = ExecuteCSR.csr_exists (bitSlice (Zmod.unsigned inst) 20 32).
  Proof.
    cbv [rv32CsrExists ExecuteCSR.csr_exists]. cbv zeta. cbn [evalExpr evalUniBool evalBinBool].
    rewrite !isEq_Bit_eqb.
    rewrite ?ex_hi7, ?ex_lo5, ?ex_hi9, ?ex_lo3, ?ex_hi10, ?ex_hi8.
    rewrite !csr12_unsigned.
    reflexivity.
  Qed.

  Lemma ev_csrTrap x3 inst :
    evalExpr (rv32CsrTrap type (Var type (SyntaxKind rv32PrivK) x3) (VI inst))
    = m_csrTrap (hf9 x3) (Zmod.unsigned inst).
  Proof.
    cbv [rv32CsrTrap m_csrTrap]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite ev_isCsr, ev_wen, ev_exists.
    rewrite !isEq_Bit_eqb, bit28_unsigned, hi2_unsigned.
    rewrite k_b1, k_b2_3.
    reflexivity.
  Qed.

  Lemma ev_trap x3 inst :
    evalExpr (rv32TrapNow type (Var type (SyntaxKind rv32PrivK) x3) (VI inst))
    = m_trap (hf9 x3) (Zmod.unsigned inst).
  Proof.
    cbv [rv32TrapNow m_trap]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite ev_csrTrap, ev_ecall, ev_ebreak, ev_sret, ev_ill, ev_mret, ev_uret, ev_sfence.
    reflexivity.
  Qed.

  (** [mstatus], [mie] et [mip] côté matériel, comme mots de 32 bits. *)
  Definition KTW : Word.word 32 := evalExpr (rv32TwBit type).   (* isa-conf2 : bit 21 de mstatus *)
  Definition KMPRV : Word.word 32 := evalExpr (rv32MprvBit type).   (* isa-conf2 lot C : bit 17 de mstatus *)
  Definition m_mstatusW (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    Zmod.or (Zmod.or (Zmod.or (Zmod.or (if hf6 x then K8 else Zmod.zero) (if hf7 x then K128 else Zmod.zero))
                              (if hf8 x then K6144 else Zmod.zero))
                     (if hf19 x then KTW else Zmod.zero))
            (if hf20 x then KMPRV else Zmod.zero).
  Definition m_mieW (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    Zmod.or (Zmod.or (if hf11 x then K8 else Zmod.zero) (if hf10 x then K128 else Zmod.zero))
            (if hf12 x then K2048 else Zmod.zero).
  Definition m_mipW (x: fullType type (SyntaxKind rv32PrivK)) : Word.word 32 :=
    if hf13 x then K8 else Zmod.zero.

  Definition m_read3 (x: fullType type (SyntaxKind rv32PrivK)) (a: Z) : Word.word 32 :=
    if Z.eqb a 832 then hf1 x else if Z.eqb a 773 then hf2 x else if Z.eqb a 833 then hf3 x
    else if Z.eqb a 834 then hf4 x else if Z.eqb a 835 then hf5 x
    else if Z.eqb a 768 then m_mstatusW x else if Z.eqb a 772 then m_mieW x
    else if Z.eqb a 836 then m_mipW x
    else if Z.eqb a 928 then hf14 x else if Z.eqb a 944 then hf15 x else if Z.eqb a 945 then hf16 x
    else if Z.eqb a 946 then hf17 x else if Z.eqb a 947 then hf18 x
    else if Z.eqb a 769 then evalExpr (rv32MisaVal type)
    else Zmod.zero.

  Lemma ev_read x inst :
    evalExpr (rv32CsrRead type (Var type (SyntaxKind rv32PrivK) x) (getOffsetIE (VI inst)))
    = m_read3 x (bitSlice (Zmod.unsigned inst) 20 32).
  Proof.
    cbv [rv32CsrRead m_read3 rv32MstatusWord rv32MieWord rv32MipWord m_mstatusW m_mieW m_mipW K8 K128 K2048 K6144 KTW KMPRV].
    cbn [evalExpr evalUniBool evalBinBool evalUniBit evalBinBit].
    rewrite !isEq_Bit_eqb, csr12_unsigned.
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
    hf6 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) = evalExpr (rv32NxMie type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx7 x3 v1 pc inst :
    hf7 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) = evalExpr (rv32NxMpie type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx8 x3 v1 pc inst :
    hf8 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) = evalExpr (rv32NxMppm type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx9 x3 v1 pc inst :
    hf9 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) = evalExpr (rv32NxUmode type (XS x3) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx10 x3 v1 pc inst :
    hf10 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxMtie type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx11 x3 v1 pc inst :
    hf11 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxMsie type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx12 x3 v1 pc inst :
    hf12 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxMeie type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx13 x3 v1 pc inst :
    hf13 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxMsip type (XS x3) (VI inst)).   (* isa-conf : MSIP ne dépend plus de la valeur écrite *)
  Proof. reflexivity. Qed.

  Lemma nx14 x3 v1 pc inst :
    hf14 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxPmpcfg0 type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx15 x3 v1 pc inst :
    hf15 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxPmpaddr0 type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx16 x3 v1 pc inst :
    hf16 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxPmpaddr1 type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx17 x3 v1 pc inst :
    hf17 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxPmpaddr2 type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx18 x3 v1 pc inst :
    hf18 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxPmpaddr3 type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx19 x3 v1 pc inst :
    hf19 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxTw type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
  Proof. reflexivity. Qed.
  Lemma nx20 x3 v1 pc inst :
    hf20 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = evalExpr (rv32NxMprv type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst)).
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

  Definition K3 : Word.word 32 := evalConstT (k := Bit 32) $3.

  (** isa-conf : la légalisation de [pmpcfg0] calculée par le matériel ([rv32PmpLegal]), comme fonction d'un mot. *)
  Definition m_pmpl (v: Word.word 32) : Word.word 32 :=
    evalExpr (rv32PmpLegal type (Var type (SyntaxKind (Bit 32)) v)).
  Lemma ev_pmpl_expr (e: Expr type (SyntaxKind (Bit 32))) : evalExpr (rv32PmpLegal type e) = m_pmpl (evalExpr e).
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

  (** isa-conf : [mtvec] reçoit la valeur écrite alignée sur 4 (mode direct seul). *)
  Lemma ev_nx2 x3 v1 pc inst :
    hf2 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = m_fld x3 (Zmod.unsigned inst) 773 (hf2 x3) (Zmod.and (m_nw x3 v1 (Zmod.unsigned inst)) (Zmod.not K3)).
  Proof.
    rewrite nx2. cbv [rv32NxMtvec m_fld rv32Mask]. cbn [evalExpr evalUniBit evalBinBit].
    rewrite ev_trap, ev_mret.
    rewrite (field_eval _ _ 773 _ _ _ k_c12_773). cbn [evalExpr evalUniBit evalBinBit].
    rewrite ev_nw, ev_wen, csr12_unsigned.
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
      then (if m_ill (Zmod.unsigned inst) then evalExpr (rv32IllTval type (VI inst)) else evalConstT (k := Bit 32) $0)
      else if m_isSys (Zmod.unsigned inst) 770 then hf5 x3
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 835)
           then m_nw x3 v1 (Zmod.unsigned inst) else hf5 x3.
  Proof.
    rewrite nx5. cbv [rv32NxMtval]. cbn [evalExpr].
    rewrite ev_trap, ev_mret, ev_ill.
    rewrite (field_eval _ _ 835 _ _ _ k_c12_835), ev_nw, ev_wen, csr12_unsigned.
    reflexivity.
  Qed.

  (** A3.0 : écriture à l'adresse k, bits de la valeur écrite, filtre WARL de MPP. *)
  Lemma ev_wrat k kz inst :
    Zmod.unsigned (evalConstT (k := Bit 12) $k) = kz ->
    evalExpr (rv32WrAt type (VI inst) k)
    = andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) kz).
  Proof.
    intros K. cbv [rv32WrAt]. cbn [evalExpr evalBinBool].
    rewrite ev_wen, isEq_Bit_eqb, csr12_unsigned, K. reflexivity.
  Qed.

  Definition bit_of (w: Word.word 32) (k: Z) : bool := Z.eqb (bitSlice (Zmod.unsigned w) k (k + 1)) 1.
  Definition mppw (cur: bool) (w: Word.word 32) : bool :=
    if Z.eqb (bitSlice (Zmod.unsigned w) 11 13) 3 then true
    else if Z.eqb (bitSlice (Zmod.unsigned w) 11 13) 0 then false else cur.

  Lemma ev_nwB3 x3 v1 inst :
    evalExpr (rv32NwB3 type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst))
    = bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 3.
  Proof.
    cbv [rv32NwB3 bit_of]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite isEq_Bit_eqb, b3_unsigned, ev_nw, k_b1. reflexivity.
  Qed.
  Lemma ev_nwB7 x3 v1 inst :
    evalExpr (rv32NwB7 type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst))
    = bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 7.
  Proof.
    cbv [rv32NwB7 bit_of]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite isEq_Bit_eqb, b7_unsigned, ev_nw, k_b1. reflexivity.
  Qed.
  Lemma ev_nwB11 x3 v1 inst :
    evalExpr (rv32NwB11 type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst))
    = bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 11.
  Proof.
    cbv [rv32NwB11 bit_of]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite isEq_Bit_eqb, b11_unsigned, ev_nw, k_b1. reflexivity.
  Qed.
  Lemma ev_nwB21 x3 v1 inst :
    evalExpr (rv32NwB21 type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst))
    = bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 21.
  Proof.
    cbv [rv32NwB21 bit_of]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite isEq_Bit_eqb, b21_unsigned, ev_nw, k_b1. reflexivity.
  Qed.
  Lemma ev_nwB17 x3 v1 inst :
    evalExpr (rv32NwB17 type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst))
    = bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 17.
  Proof.
    cbv [rv32NwB17 bit_of]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite isEq_Bit_eqb, b17_unsigned, ev_nw, k_b1. reflexivity.
  Qed.
  Lemma ev_nwMppm x3 v1 inst :
    evalExpr (rv32NwMppm type (XS x3) (Var type (SyntaxKind (Data rv32DataBytes)) v1) (VI inst))
    = mppw (hf8 x3) (m_nw x3 v1 (Zmod.unsigned inst)).
  Proof.
    cbv [rv32NwMppm mppw]. cbn [evalExpr evalUniBool evalBinBool].
    rewrite !isEq_Bit_eqb, !mpp_unsigned, ev_nw, k_b2_3, k_b2_0z. reflexivity.
  Qed.

  Lemma ev_nx6 x3 v1 pc inst :
    hf6 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then false
      else if m_isSys (Zmod.unsigned inst) 770 then hf7 x3
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 768)
           then bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 3 else hf6 x3.
  Proof.
    rewrite nx6. cbv [rv32NxMie]. cbn [evalExpr].
    rewrite ev_trap, ev_mret, (ev_wrat _ _ _ k_c12_768), ev_nwB3. reflexivity.
  Qed.
  Lemma ev_nx7 x3 v1 pc inst :
    hf7 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then hf6 x3
      else if m_isSys (Zmod.unsigned inst) 770 then true
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 768)
           then bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 7 else hf7 x3.
  Proof.
    rewrite nx7. cbv [rv32NxMpie]. cbn [evalExpr].
    rewrite ev_trap, ev_mret, (ev_wrat _ _ _ k_c12_768), ev_nwB7. reflexivity.
  Qed.
  Lemma ev_nx8 x3 v1 pc inst :
    hf8 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then negb (hf9 x3)
      else if m_isSys (Zmod.unsigned inst) 770 then false
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 768)
           then mppw (hf8 x3) (m_nw x3 v1 (Zmod.unsigned inst)) else hf8 x3.
  Proof.
    rewrite nx8. cbv [rv32NxMppm]. cbn [evalExpr evalUniBool].
    rewrite ev_trap, ev_mret, (ev_wrat _ _ _ k_c12_768), ev_nwMppm. reflexivity.
  Qed.
  Lemma ev_nx9 x3 v1 pc inst :
    hf9 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then false
      else if m_isSys (Zmod.unsigned inst) 770 then negb (hf8 x3) else hf9 x3.
  Proof.
    rewrite nx9. cbv [rv32NxUmode]. cbn [evalExpr evalUniBool]. rewrite ev_trap, ev_mret. reflexivity.
  Qed.
  Lemma ev_nx10 x3 v1 pc inst :
    hf10 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then hf10 x3
      else if m_isSys (Zmod.unsigned inst) 770 then hf10 x3
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 772)
           then bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 7 else hf10 x3.
  Proof.
    rewrite nx10. cbv [rv32NxMtie]. cbn [evalExpr].
    rewrite ev_trap, ev_mret, (ev_wrat _ _ _ k_c12_772), ev_nwB7. reflexivity.
  Qed.
  Lemma ev_nx11 x3 v1 pc inst :
    hf11 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then hf11 x3
      else if m_isSys (Zmod.unsigned inst) 770 then hf11 x3
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 772)
           then bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 3 else hf11 x3.
  Proof.
    rewrite nx11. cbv [rv32NxMsie]. cbn [evalExpr].
    rewrite ev_trap, ev_mret, (ev_wrat _ _ _ k_c12_772), ev_nwB3. reflexivity.
  Qed.
  Lemma ev_nx12 x3 v1 pc inst :
    hf12 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then hf12 x3
      else if m_isSys (Zmod.unsigned inst) 770 then hf12 x3
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 772)
           then bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 11 else hf12 x3.
  Proof.
    rewrite nx12. cbv [rv32NxMeie]. cbn [evalExpr].
    rewrite ev_trap, ev_mret, (ev_wrat _ _ _ k_c12_772), ev_nwB11. reflexivity.
  Qed.
  (** isa-conf : MSIP en lecture seule, aucune instruction ne le change. *)
  Lemma ev_nx13 x3 v1 pc inst :
    hf13 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) = hf13 x3.
  Proof.
    rewrite nx13. cbv [rv32NxMsip]. cbn [evalExpr].
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
  Qed.

  (** isa-conf : [pmpcfg0] reçoit la valeur écrite légalisée ([m_pmpl]). *)
  Lemma ev_nx14 x3 v1 pc inst :
    hf14 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = m_fld x3 (Zmod.unsigned inst) 928 (hf14 x3) (m_pmpl (m_nw x3 v1 (Zmod.unsigned inst))).
  Proof.
    rewrite nx14. cbv [rv32NxPmpcfg0 m_fld]. cbn [evalExpr].
    rewrite ev_trap, ev_mret.
    rewrite (field_eval _ _ 928 _ _ _ k_c12_928).
    rewrite ev_pmpl_expr, ev_nw, ev_wen, csr12_unsigned.
    reflexivity.
  Qed.
  Lemma ev_nx15 x3 v1 pc inst :
    hf15 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = m_fld x3 (Zmod.unsigned inst) 944 (hf15 x3) (m_nw x3 v1 (Zmod.unsigned inst)).
  Proof.
    rewrite nx15. cbv [rv32NxPmpaddr0 m_fld]. cbn [evalExpr].
    rewrite ev_trap, ev_mret.
    rewrite (field_eval _ _ 944 _ _ _ k_c12_944), ev_nw, ev_wen, csr12_unsigned.
    reflexivity.
  Qed.
  Lemma ev_nx16 x3 v1 pc inst :
    hf16 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = m_fld x3 (Zmod.unsigned inst) 945 (hf16 x3) (m_nw x3 v1 (Zmod.unsigned inst)).
  Proof.
    rewrite nx16. cbv [rv32NxPmpaddr1 m_fld]. cbn [evalExpr].
    rewrite ev_trap, ev_mret.
    rewrite (field_eval _ _ 945 _ _ _ k_c12_945), ev_nw, ev_wen, csr12_unsigned.
    reflexivity.
  Qed.
  Lemma ev_nx17 x3 v1 pc inst :
    hf17 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = m_fld x3 (Zmod.unsigned inst) 946 (hf17 x3) (m_nw x3 v1 (Zmod.unsigned inst)).
  Proof.
    rewrite nx17. cbv [rv32NxPmpaddr2 m_fld]. cbn [evalExpr].
    rewrite ev_trap, ev_mret.
    rewrite (field_eval _ _ 946 _ _ _ k_c12_946), ev_nw, ev_wen, csr12_unsigned.
    reflexivity.
  Qed.
  Lemma ev_nx18 x3 v1 pc inst :
    hf18 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = m_fld x3 (Zmod.unsigned inst) 947 (hf18 x3) (m_nw x3 v1 (Zmod.unsigned inst)).
  Proof.
    rewrite nx18. cbv [rv32NxPmpaddr3 m_fld]. cbn [evalExpr].
    rewrite ev_trap, ev_mret.
    rewrite (field_eval _ _ 947 _ _ _ k_c12_947), ev_nw, ev_wen, csr12_unsigned.
    reflexivity.
  Qed.
  (** isa-conf2 : TW, bit 21 de mstatus, écrivable ; lot C : MPRV, bit 17, écrivable, remis à 0 par [mret] vers U. *)
  Lemma ev_nx19 x3 v1 pc inst :
    hf19 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then hf19 x3
      else if m_isSys (Zmod.unsigned inst) 770 then hf19 x3
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 768)
           then bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 21 else hf19 x3.
  Proof.
    rewrite nx19. cbv [rv32NxTw]. cbn [evalExpr].
    rewrite ev_trap, ev_mret, (ev_wrat _ _ _ k_c12_768), ev_nwB21. reflexivity.
  Qed.
  Lemma ev_nx20 x3 v1 pc inst :
    hf20 (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst))
    = if m_trap (hf9 x3) (Zmod.unsigned inst) then hf20 x3
      else if m_isSys (Zmod.unsigned inst) 770 then (if hf8 x3 then hf20 x3 else false)
      else if andb (m_wen (Zmod.unsigned inst)) (Z.eqb (bitSlice (Zmod.unsigned inst) 20 32) 768)
           then bit_of (m_nw x3 v1 (Zmod.unsigned inst)) 17 else hf20 x3.
  Proof.
    rewrite nx20. cbv [rv32NxMprv]. cbn [evalExpr].
    rewrite ev_trap, ev_mret, (ev_wrat _ _ _ k_c12_768), ev_nwB17. reflexivity.
  Qed.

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

  Definition five_addr8 (a: Z) : bool :=
    orb (orb (orb (orb (orb (orb (orb (Z.eqb a 773) (Z.eqb a 832)) (Z.eqb a 833)) (Z.eqb a 834)) (Z.eqb a 835))
                  (Z.eqb a 768)) (Z.eqb a 772)) (Z.eqb a 836).
  Definition pmp_addr (a: Z) : bool :=
    orb (orb (orb (orb (Z.eqb a 928) (Z.eqb a 944)) (Z.eqb a 945)) (Z.eqb a 946)) (Z.eqb a 947).
  Definition five_addr (a: Z) : bool := orb (five_addr8 a) (pmp_addr a).

  (** Ce que le matériel suppose de la table de la spécification : les CSR du cœur aux treize adresses de
      [five_addr], [misa] (classe [COnes], 0x40101100) à l'adresse 769 ; isa-conf : les classes [CTrap] et [CFree]
      seulement à des adresses inexistantes, qui trappent avant toute lecture ([perm_trap]) ; toute autre adresse est
      de classe [CZero], lue 0 comme par le matériel. *)
  Definition class_ok (a: Z) : bool :=
    let t := ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a)) in
    andb (andb (Bool.eqb (Z.eqb t 0) (five_addr a)) (Bool.eqb (Z.eqb t 3) (Z.eqb a 769)))
         (andb (implb (orb (Z.eqb t 1) (Z.eqb t 4)) (negb (ExecuteCSR.csr_exists a)))
               (implb (Z.eqb a 769) (Z.eqb (ones_val (riscv.Spec.CSR.lookupCSR a)) 1074794752))).

  Lemma class_table : forall a, 0 <= a < 4096 -> class_ok a = true.
  Proof.
    assert (H: forallb class_ok (map Z.of_nat (seq 0 4096)) = true) by (vm_compute; reflexivity).
    intros a Ha. rewrite forallb_forall in H. apply H.
    apply in_map_iff. exists (Z.to_nat a). split; [lia|]. apply in_seq. lia.
  Qed.

  Lemma class_five a : 0 <= a < 4096 -> five_addr a = true -> ccls_of (riscv.Spec.CSR.lookupCSR a) = CFive.
  Proof.
    intros Ha H. pose proof (class_table a Ha) as T. cbv [class_ok] in T.
    apply andb_prop in T as [T _]. apply andb_prop in T as [T _]. rewrite H in T.
    destruct (ccls_of (riscv.Spec.CSR.lookupCSR a)); cbn in T; try discriminate; reflexivity.
  Qed.

  (** isa-conf : une adresse de classe [CTrap] ou [CFree] n'existe pas. *)
  Lemma class_trap_free a : 0 <= a < 4096 ->
    orb (Z.eqb (ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a))) 1)
        (Z.eqb (ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a))) 4) = true ->
    ExecuteCSR.csr_exists a = false.
  Proof.
    intros Ha H. pose proof (class_table a Ha) as T. cbv [class_ok] in T.
    apply andb_prop in T as [_ T]. apply andb_prop in T as [T _]. rewrite H in T. cbv [implb] in T.
    apply Bool.negb_true_iff in T. exact T.
  Qed.
End ClassTable.

(** * Faits arithmétiques sur les mots et les tranches de bits *)
Section HwArith.
  Local Notation W := (Z.of_nat (Z.to_nat width)).
  Local Notation VI := (Var type (SyntaxKind (MemTypes.Data rv32InstBytes))).

  Lemma bitSlice_bitSlice w a b i j :
    0 <= a -> 0 <= i <= j -> j <= b - a ->
    bitSlice (bitSlice w a b) i j = bitSlice w (a + i) (a + j).
  Proof.
    intros Ha Hij Hjb. unfold bitSlice. Z.bitblast.
  Qed.

  Lemma K3_unsigned : Zmod.unsigned K3 = 3.
  Proof. vm_compute. reflexivity. Qed.

  (** [mtval] d'une instruction illégale (isa-conf) : [rv32IllTval] calcule [ill_tval]. *)
  Lemma mask16_unsigned : Zmod.unsigned (evalExpr (rv32Mask16 type)) = 65535.
  Proof. vm_compute. reflexivity. Qed.

  Lemma ev_illtval (inst: Word.word 32) :
    Zmod.unsigned (evalExpr (rv32IllTval type (VI inst))) = ill_tval (Zmod.unsigned inst).
  Proof.
    cbv [rv32IllTval ill_tval]. cbn [evalExpr evalBinBit].
    rewrite isEq_Bit_eqb.
    change (evalConstT (k := Bit 32) $3) with K3.
    rewrite bits.unsigned_and, K3_unsigned.
    (* les deux conditions ne diffèrent que par le module implicite de Zmod.unsigned : les unifier d'abord *)
    match goal with |- Zmod.unsigned (if ?c then _ else _) = _ =>
      change c with (Z.eqb (Z.land (Zmod.unsigned inst) 3) 3) end.
    destruct (Z.eqb (Z.land (Zmod.unsigned inst) 3) 3); [reflexivity |].
    rewrite bits.unsigned_and, mask16_unsigned. reflexivity.
  Qed.

  Lemma ill_tval_bound (u: Z) : 0 <= u < 4294967296 -> 0 <= ill_tval u < 4294967296.
  Proof.
    intros H. pose proof (ill_tval_range u 32 ltac:(lia)) as B.
    change (2 ^ 32) with 4294967296 in B. exact (B H).
  Qed.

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
    = orb (orb (andb um (Z.eqb (bitSlice w 28 29) 1)) (andb (Z.eqb (bitSlice w 30 32) 3) isW))
          (negb (ExecuteCSR.csr_exists (bitSlice w 20 32))).
  Proof.
    cbv [perm_trap]. f_equal.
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
    m_isSys w c = true -> (c = 0 \/ c = 1 \/ c = 258 \/ c = 770 \/ c = 261) -> m_ill w = false.
  Proof.
    intros Hs Hc. cbv [m_isSys] in Hs.
    repeat (apply Bool.andb_true_iff in Hs; destruct Hs as [Hs ?]).
    repeat match goal with H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end.
    unfold m_ill, m_legal, m_sys, m_sysf0, m_opimm, m_op, m_misc. cbv zeta.
    match goal with H1: bitSlice w 0 7 = 115, H2: bitSlice w 12 15 = 0, H3: bitSlice w 7 12 = 0,
                    H4: bitSlice w 15 20 = 0, H5: bitSlice w 20 32 = c |- _ =>
      rewrite H1, H2, H3, H4, H5 end.
    destruct (Z.eqb (bitSlice w 25 32) 9) eqn:E9; destruct Hc as [-> | [-> | [-> | [-> | ->]]]]; reflexivity.
  Qed.

  (** [sfence.vma] est légal (valide), et son champ d'immédiat vaut 0x120 + rs2 : de 288 à 319. *)
  Lemma sfence_fields (w: Z) : m_isSfence w = true ->
    bitSlice w 0 7 = 115 /\ bitSlice w 12 15 = 0 /\ bitSlice w 7 12 = 0 /\ bitSlice w 25 32 = 9.
  Proof.
    intros H. cbv [m_isSfence] in H.
    repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
    repeat match goal with H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end.
    auto.
  Qed.

  Lemma ill_sfence_false (w: Z) : m_isSfence w = true -> m_ill w = false.
  Proof.
    intros H. destruct (sfence_fields w H) as (H1 & H2 & H3 & H4).
    unfold m_ill, m_legal, m_sys, m_sysf0, m_opimm, m_op, m_misc. cbv zeta.
    rewrite H1, H2, H3, H4. reflexivity.
  Qed.

  Lemma sfence_addr (w: Z) : 0 <= w < 4294967296 -> m_isSfence w = true -> 288 <= bitSlice w 20 32 < 320.
  Proof.
    intros Hw H. destruct (sfence_fields w H) as (_ & _ & _ & H4).
    pose proof (bitSlice_range_ex w 20 32 ltac:(split; lia)) as H12. change (2 ^ (32 - 20)) with 4096 in H12.
    pose proof (bitSlice_bitSlice w 20 32 5 12 ltac:(lia) ltac:(lia) ltac:(lia)) as E.
    change (20 + 5) with 25 in E. change (20 + 12) with 32 in E.
    rewrite H4 in E. rewrite bitSlice_alt in E by lia.
    change (2 ^ 5) with 32 in E. change (2 ^ (12 - 5)) with 128 in E.
    lia.
  Qed.

  (** Un mot qui est [m_isSys w c] ne l'est pour aucun autre [c']. *)
  Lemma isSys_other (w c c': Z) : m_isSys w c = true -> c <> c' -> m_isSys w c' = false.
  Proof.
    intros Hs N. pose proof Hs as Hs0. cbv [m_isSys] in Hs.
    repeat (apply Bool.andb_true_iff in Hs; destruct Hs as [Hs ?]).
    repeat match goal with H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end.
    cbv [m_isSys].
    match goal with H1: bitSlice w 0 7 = 115, H2: bitSlice w 12 15 = 0, H3: bitSlice w 7 12 = 0,
                    H4: bitSlice w 15 20 = 0, H5: bitSlice w 20 32 = c |- _ =>
      rewrite H1, H2, H3, H4, H5 end.
    destruct (Z.eqb_spec c c') as [E | _]; [contradiction | reflexivity].
  Qed.

  (** Les huit adresses d'écriture du cœur sont toutes au-dessus de 319. *)
  Definition nop_word (w: Z) : Prop := m_isSys w 261 = true.   (* isa-conf2 : sfence.vma n'en est plus un *)

  Lemma nop_fields (w: Z) : 0 <= w < 4294967296 -> nop_word w ->
    bitSlice w 12 15 = 0 /\ bitSlice w 7 12 = 0 /\ m_ill w = false /\
    m_isSys w 0 = false /\ m_isSys w 1 = false /\ m_isSys w 258 = false /\ m_isSys w 770 = false /\
    m_isSys w 2 = false /\ m_isSfence w = false /\
    (forall k, 320 <= k -> andb (m_wen w) (Z.eqb (bitSlice w 20 32) k) = false).
  Proof.
    intros Hw H.
    - cbv [m_isSys] in H.
      repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
      repeat match goal with H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end.
      assert (E1: bitSlice w 0 7 = 115) by assumption.
      assert (E2: bitSlice w 12 15 = 0) by assumption.
      assert (E3: bitSlice w 7 12 = 0) by assumption.
      assert (E4: bitSlice w 15 20 = 0) by assumption.
      assert (E5: bitSlice w 20 32 = 261) by assumption.
      (* imm[11:5] de wfi (0x105) : 8, pas 9 (sfence.vma) *)
      pose proof (bitSlice_bitSlice w 20 32 5 12 ltac:(lia) ltac:(lia) ltac:(lia)) as E6.
      change (20 + 5) with 25 in E6. change (20 + 12) with 32 in E6.
      rewrite E5 in E6. change (bitSlice 261 5 12) with 8 in E6.
      assert (E7: bitSlice w 25 32 = 8) by lia.
      refine (conj E2 (conj E3 (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
      + apply (ill_sys_false w 261); [| auto]. cbv [m_isSys]. rewrite E1, E2, E3, E4, E5. reflexivity.
      + cbv [m_isSys]. rewrite E1, E2, E3, E4, E5. reflexivity.
      + cbv [m_isSys]. rewrite E1, E2, E3, E4, E5. reflexivity.
      + cbv [m_isSys]. rewrite E1, E2, E3, E4, E5. reflexivity.
      + cbv [m_isSys]. rewrite E1, E2, E3, E4, E5. reflexivity.
      + cbv [m_isSys]. rewrite E1, E2, E3, E4, E5. reflexivity.
      + cbv [m_isSfence]. rewrite E1, E2, E3, E7. reflexivity.
      + intros k Hk. cbv [m_wen]. rewrite E2, E4. cbn [Z.eqb Pos.eqb orb negb andb]. reflexivity.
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
    (* isa-conf : la classe [CTrap] ne se rencontre qu'à une adresse inexistante, qui trappe déjà *)
    assert (Hx: Z.eqb (ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice w 20 32)))) 1 = true ->
                ExecuteCSR.csr_exists (bitSlice w 20 32) = false).
    { intros Ht. apply class_trap_free; [lia | rewrite Ht; reflexivity]. }
    assert (Hill: m_ill w = false) by exact (ill_csr_false w Hop Hf).
    destruct (Z.eqb (ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR (bitSlice w 20 32)))) 1) eqn:Et.
    all: cbv [m_trap m_csrTrap m_isCsr m_isSys m_isSfence m_wen csr_wen].
    1: rewrite (Hx eq_refl).
    all: rewrite Hop; destruct Hf as [E | [E | [E | [E | [E | E]]]]]; rewrite E;
      cbn [Z.eqb Pos.eqb orb andb negb]; rewrite Hill; btauto.
  Qed.

  Lemma ZToReg_eq z : (ZToReg z : bits 32) = Zmod.of_Z (2 ^ 32) z.
  Proof. reflexivity. Qed.

  Lemma hw_word_eq (x: Word.word 32) z : Zmod.unsigned x = z -> x = ZToReg z.
  Proof. intros <-. rewrite ZToReg_eq. symmetry. apply Zmod.of_Z_unsigned. Qed.

  Lemma five_addr_spec a : five_addr a = true ->
    a = 773 \/ a = 832 \/ a = 833 \/ a = 834 \/ a = 835 \/ a = 768 \/ a = 772 \/ a = 836 \/
    a = 928 \/ a = 944 \/ a = 945 \/ a = 946 \/ a = 947.
  Proof. intros H. cbv [five_addr five_addr8 pmp_addr] in H. rewrite !Bool.orb_true_iff, !Z.eqb_eq in H. tauto. Qed.

  (** [mstatus], [mie], [mip] du matériel valent ceux de la spécification (A3.0). *)
  Lemma mstatusW_unsigned x h md : hw_rel x h md -> Zmod.unsigned (m_mstatusW x) = mstatus_word h.
  Proof.
    intros (_ & _ & _ & _ & _ & R6 & R7 & R8 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R19 & R20).
    cbv [m_mstatusW mstatus_word KTW KMPRV].
    rewrite R6, R7, R8, R19, R20. destruct (hf6 x), (hf7 x), (hf8 x), (hf19 x), (hf20 x); vm_compute; reflexivity.
  Qed.
  Lemma mieW_unsigned x h md : hw_rel x h md -> Zmod.unsigned (m_mieW x) = mie_word h.
  Proof.
    intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & R10 & R11 & R12 & _). cbv [m_mieW mie_word].
    rewrite R10, R11, R12. destruct (hf10 x), (hf11 x), (hf12 x); vm_compute; reflexivity.
  Qed.
  Lemma mipW_unsigned x h md : hw_rel x h md -> Zmod.unsigned (m_mipW x) = mip_word h.
  Proof.
    intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R13 & _ & _ & _ & _ & _). cbv [m_mipW mip_word].
    rewrite R13. destruct (hf13 x); vm_compute; reflexivity.
  Qed.

  Lemma read_model x3 h md a :
    hw_rel x3 h md -> 0 <= a < 4096 ->
    (ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a)) = 0 \/ ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a)) = 2
     \/ ccls_tag (ccls_of (riscv.Spec.CSR.lookupCSR a)) = 3) ->
    m_read3 x3 a = cread (ccls_of (riscv.Spec.CSR.lookupCSR a)) h (riscv.Spec.CSR.lookupCSR a).
  Proof.
    intros Hrel Ha Ht. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & _ & _ & _ & _ & _ & _ & _ & _ & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    pose proof (class_table a Ha) as T. cbv [class_ok] in T.
    apply andb_prop in T as [T _]. apply andb_prop in T as [T0 T3].
    apply Bool.eqb_prop in T0. apply Bool.eqb_prop in T3.
    cbv [m_read3].
    destruct Ht as [Ht | [Ht | Ht]].
    - (* classe CFive *)
      rewrite Ht in T0. cbn in T0. symmetry in T0.
      apply five_addr_spec in T0.
      destruct T0 as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]; cbv [riscv.Spec.CSR.lookupCSR];
        cbn [Z.eqb Pos.eqb ccls_of cread csr_get]; cbn [Z.eqb Pos.eqb].
      1-5: apply hw_word_eq; assumption.
      4-8: apply hw_word_eq; assumption.
      + apply hw_word_eq. exact (mstatusW_unsigned x3 h md Hrel).
      + apply hw_word_eq. exact (mieW_unsigned x3 h md Hrel).
      + apply hw_word_eq. exact (mipW_unsigned x3 h md Hrel).
    - (* classe CZero : ni une CSR du cœur, ni misa ; lue 0 des deux côtés (isa-conf) *)
      rewrite Ht in T0, T3. cbn in T0, T3. symmetry in T0, T3.
      cbv [five_addr five_addr8 pmp_addr] in T0. rewrite !Bool.orb_false_iff in T0.
      destruct T0 as [[[[[[[[L2 L1] L3] L4] L5] L6] L7] L8] [[[[P1 P2] P3] P4] P5]].
      rewrite L1, L2, L3, L4, L5, L6, L7, L8, P1, P2, P3, P4, P5, T3.
      cbv [cread]. destruct (ccls_of (riscv.Spec.CSR.lookupCSR a)) eqn:Ec; cbn [ccls_tag] in Ht; try discriminate.
      rewrite ZToReg_eq. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_of_Z. vm_compute. reflexivity.
    - (* classe COnes : misa, 0x40101100 *)
      rewrite Ht in T3. cbn in T3. symmetry in T3. apply Z.eqb_eq in T3. subst a.
      cbv [riscv.Spec.CSR.lookupCSR]. cbn [Z.eqb Pos.eqb ccls_of cread ones_val].
      rewrite ZToReg_eq. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_of_Z. vm_compute. reflexivity.
  Qed.
  Lemma testbit3 l : 0 <= l -> Z.testbit 3 l = Z.ltb l 2.
  Proof. intros Hl. change 3 with (Z.ones 2). rewrite Z.testbit_ones_nonneg by lia. reflexivity. Qed.

  Lemma trap_target_unsigned (m: Z) : 0 <= m < 2 ^ 32 ->
    Zmod.unsigned (trap_target (mkHW 0 m 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) = Z.land m (-4).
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
    intros (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 & O19 & O20) Hmd Hc Hinfo.
    pose proof (Zmod.unsigned_range pc) as [Hr | [Hr | Hr]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hr.
    destruct (land_mask_bounds _ Hr) as [Hl1 Hl2].
    cbv [hw_ok trap_hw_i u32]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
    change (2 ^ Z.of_nat 32) with 4294967296 in *. change (2 ^ 32) with 4294967296 in *.
    refine (conj O1 (conj O2 (conj Hl1 (conj Hl2 (conj _ (conj _ (conj _ (conj _ (conj _ (conj O10 (conj O11 (conj O12 (conj O13 (conj O14 (conj O15 (conj O16 (conj O17 (conj O18 (conj O19 O20))))))))))))))))))).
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
      du trap est [ill_tval] du mot quand il est illégal — le mot, ou ses 16 bits bas s'il code une instruction de
      16 bits, isa-conf —, 0 sinon). *)
  Lemma hw_trap_common_i x3 h md (v1 pc inst rdOld: Word.word 32) (cause info: Z) :
    hw_rel x3 h md -> @hw_ok 32 h ->
    m_trap (hf9 x3) (Zmod.unsigned inst) = true ->
    (if m_isSys (Zmod.unsigned inst) 0 then (if hf9 x3 then 8 else 11)
     else if m_isSys (Zmod.unsigned inst) 1 then 3 else 2) = cause ->
    (cause = 2 \/ cause = 3 \/ cause = 8 \/ cause = 11) ->
    (if m_ill (Zmod.unsigned inst) then ill_tval (Zmod.unsigned inst) else 0) = info ->
    evalExpr (rv32PrivVal nwidth type x3 v1 v1 rdOld pc inst) = rdOld /\
    evalExpr (rv32PrivNpc nwidth type x3 v1 v1 pc inst) = trap_target h /\
    hw_rel (evalExpr (rv32PrivNext nwidth type x3 v1 v1 pc inst)) (trap_hw_i h md (Zmod.unsigned pc) cause info) Machine /\
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) cause info).
  Proof.
    intros Hrel Hok Ht Hcause Hc Hinfo.
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    assert (Hmd: md = User \/ md = Machine) by (rewrite R9; destruct (hf9 x3); auto).
    assert (Hib: 0 <= info < 4294967296).
    { rewrite <- Hinfo. pose proof (Zmod.unsigned_range inst) as [Hr | [Hr | Hr]]; [|lia|lia].
      change (2 ^ Z.of_nat 32) with 4294967296 in Hr. destruct (m_ill (Zmod.unsigned inst)); cbn iota; [exact (ill_tval_bound _ Hr) | lia]. }
    refine (conj _ (conj _ (conj _ (hw_ok_trap_i h md pc cause info Hok Hmd Hc Hib)))).
    - rewrite ev_privVal, Ht. reflexivity.
    - rewrite ev_privNpc, Ht.
      apply Zmod.unsigned_inj. rewrite unsigned_and_mask.
      replace (trap_target h) with (trap_target (mkHW 0 (h_mtvec h) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) by reflexivity.
      rewrite trap_target_unsigned, R2; [reflexivity|].
      pose proof (Zmod.unsigned_range (hf2 x3)) as [Hr | [Hr | Hr]]; [|lia|lia].
      rewrite R2 in Hr. change (2 ^ Z.of_nat 32) with 4294967296 in Hr. change (2 ^ 32) with 4294967296. exact Hr.
    - cbv [hw_rel]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3 trap_hw trap_hw_i].
      rewrite ev_nx1, ev_nx2, ev_nx3, ev_nx4, ev_nx5, ev_nx6, ev_nx7, ev_nx8, ev_nx9, ev_nx10, ev_nx11, ev_nx12, ev_nx13, ev_nx14, ev_nx15, ev_nx16, ev_nx17, ev_nx18, ev_nx19, ev_nx20, Ht.
      cbv [m_fld]. rewrite Ht.
      refine (conj R1 (conj R2 (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj R10 (conj R11 (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 R20))))))))))))))))))).
      + rewrite unsigned_and_mask. reflexivity.
      + rewrite unsigned_cause_expr. exact Hcause.
      + cbn iota. rewrite <- Hinfo.
        destruct (m_ill (Zmod.unsigned inst)) eqn:Hi; rewrite ?Hi; cbn iota;
          [exact (ev_illtval inst) | vm_compute; reflexivity].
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

  (** Les mots de [m_fld] : sans écriture ou hors des huit adresses, le champ ne change pas. *)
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

  (** Faits sur les bits d'écriture (A3.0). *)
  Lemma bs1_01 v i : 0 <= i -> bitSlice v i (i + 1) = 0 \/ bitSlice v i (i + 1) = 1.
  Proof.
    intros Hi. pose proof (bitSlice_range_ex v i (i + 1) ltac:(split; lia)) as H.
    replace (i + 1 - i) with 1 in H by lia. change (2 ^ 1) with 2 in H. lia.
  Qed.

  Lemma bit_of_b2z (w: Word.word 32) k : 0 <= k -> (if bit_of w k then 1 else 0) = bitSlice (Zmod.unsigned w) k (k + 1).
  Proof.
    intros Hk. cbv [bit_of]. destruct (bs1_01 (Zmod.unsigned w) k Hk) as [E | E]; rewrite E; reflexivity.
  Qed.

  Lemma mpp_filter_ok hp p : (hp = 0 \/ hp = 3) -> (mpp_filter hp p = 0 \/ mpp_filter hp p = 3).
  Proof.
    intros H. cbv [mpp_filter].
    destruct (Z.eqb_spec p 0) as [E0 | N0]; cbn [orb]; [left; exact E0 |].
    destruct (Z.eqb_spec p 3) as [E3 | N3]; [right; exact E3 | exact H].
  Qed.

  Lemma mppw_ok (cur: bool) hp (NW: Word.word 32) :
    hp = (if cur then 3 else 0) ->
    mpp_filter hp (bitSlice (Zmod.unsigned NW) 11 13) = (if mppw cur NW then 3 else 0).
  Proof.
    intros Hp. cbv [mpp_filter mppw].
    destruct (Z.eqb_spec (bitSlice (Zmod.unsigned NW) 11 13) 3) as [E3 | N3].
    - rewrite E3. reflexivity.
    - destruct (Z.eqb_spec (bitSlice (Zmod.unsigned NW) 11 13) 0) as [E0 | N0].
      + rewrite E0. reflexivity.
      + cbn [orb]. rewrite Hp. reflexivity.
  Qed.

  Lemma pmp_mask_unsigned : Zmod.unsigned (evalExpr (rv32PmpMask type)) = 252645135.
  Proof. vm_compute. reflexivity. Qed.
  Lemma pmp_one_unsigned : Zmod.unsigned (evalExpr (rv32PmpOne type)) = 33686018.
  Proof. vm_compute. reflexivity. Qed.

  (** isa-conf : la légalisation de [pmpcfg0] du matériel est [pmp_legal] (PmpSpec).  Forme abstraite d'abord (les
      constantes et le décalage généralisés : les réécritures restent rapides), puis l'instance. *)
  Lemma pmpl_abs (x M O: Word.word 32) (n: Z) :
    Zmod.unsigned M = 252645135 -> Zmod.unsigned O = 33686018 -> n = 1 ->
    Zmod.unsigned
      (Zmod.and (Zmod.and x M)
         (Zmod.not (Zmod.or (Zmod.or (Zmod.and (Zmod.and x O) (Zmod.not (Zmod.slu x n)))
                                     (Zmod.sru (Zmod.and (Zmod.and x O) (Zmod.not (Zmod.slu x n))) n))
                            (Zmod.slu (Zmod.and (Zmod.and x O) (Zmod.not (Zmod.slu x n))) n))))
    = pmp_legal (Zmod.unsigned x).
  Proof.
    intros HM HO ->.
    repeat first [ rewrite bits.unsigned_and | rewrite bits.unsigned_not | rewrite bits.unsigned_or
                 | rewrite bits.unsigned_slu | rewrite Zmod.unsigned_sru by lia ].
    rewrite HM, HO. change (Z.of_nat 32) with 32.
    (* borne de x sans [change ... in] sur un [Zmod.unsigned] (module implicite) *)
    assert (Hx: 0 <= Zmod.unsigned x < 4294967296).
    { destruct (Zmod.unsigned_range x) as [H | [H | H]].
      - split; [apply H |]. apply (Z.lt_le_trans _ _ _ (proj2 H)). vm_compute. discriminate.
      - vm_compute in H. discriminate H.
      - exfalso. assert (P: 0 < 2 ^ Z.of_nat 32) by (vm_compute; reflexivity). lia. }
    assert (Hhi: forall i, 32 <= i -> Z.testbit (Zmod.unsigned x) i = false).
    { intros i Hi.
      destruct (Z.eq_dec (Zmod.unsigned x) 0) as [E | E]; [rewrite E; apply Z.testbit_0_l |].
      apply Z.bits_above_log2; [lia |]. apply Z.log2_lt_pow2; [lia |].
      eapply Z.lt_le_trans; [exact (proj2 Hx) |]. change 4294967296 with (2 ^ 32). apply Z.pow_le_mono_r; lia. }
    unfold pmp_legal. Z.bitblast.
    all: repeat match goal with
         | H: ?l < 0 |- context [Z.testbit ?a ?l] => rewrite (Z.testbit_neg_r a l H)
         | H: 32 <= ?l |- context [Z.testbit _ ?l] => rewrite (Hhi l H)
         end.
    all: try btauto.
    all: repeat match goal with
         | |- context [Z.testbit (Z.land ?a ?b) ?l] => rewrite (Z.land_spec a b l)
         | |- context [Z.testbit (Z.lnot ?a) ?l] => rewrite (Z.lnot_spec a l) by lia
         | |- context [Z.testbit (Z.shiftl ?a 1) ?l] => rewrite (Z.shiftl_spec a 1 l) by lia
         end.
    all: subst; btauto.
  Qed.

  Lemma ev_pmpl (a: Word.word 32) : Zmod.unsigned (m_pmpl a) = pmp_legal (Zmod.unsigned a).
  Proof.
    cbv [m_pmpl rv32PmpLegal]. cbn [evalExpr evalBinBit evalUniBit].
    apply pmpl_abs; [exact pmp_mask_unsigned | exact pmp_one_unsigned | vm_compute; reflexivity].
  Qed.

  Ltac nfw_close :=
    repeat split;
    first [ assumption
          | reflexivity
          | (rewrite unsigned_and_mask; reflexivity)
          | (rewrite ev_pmpl; reflexivity)
          | (symmetry; apply bit_of_b2z; lia)
          | (apply mppw_ok; assumption) ].

  Lemma next_fields_write x3 h md (w c12: Z) (NW: Word.word 32) :
    hw_rel x3 h md -> bitSlice w 20 32 = c12 -> 0 <= c12 < 4096 ->
    m_trap (hf9 x3) w = false -> m_isSys w 770 = false -> m_wen w = true ->
    let hn := cwrite (ccls_of (riscv.Spec.CSR.lookupCSR c12)) h (riscv.Spec.CSR.lookupCSR c12) (Zmod.unsigned NW) in
    Zmod.unsigned (m_fld x3 w 832 (hf1 x3) NW) = h_mscratch hn /\
    Zmod.unsigned (m_fld x3 w 773 (hf2 x3) (Zmod.and NW (Zmod.not K3))) = h_mtvec hn /\
    Zmod.unsigned (if andb (m_wen w) (Z.eqb (bitSlice w 20 32) 833) then Zmod.and NW (Zmod.not K3) else hf3 x3)
    = h_mepc hn /\
    Zmod.unsigned (if andb (m_wen w) (Z.eqb (bitSlice w 20 32) 834) then NW else hf4 x3) = h_mcause hn /\
    Zmod.unsigned (if andb (m_wen w) (Z.eqb (bitSlice w 20 32) 835) then NW else hf5 x3) = h_mtval hn /\
    h_mie hn = (if (if Z.eqb c12 768 then bit_of NW 3 else hf6 x3) then 1 else 0) /\
    h_mpie hn = (if (if Z.eqb c12 768 then bit_of NW 7 else hf7 x3) then 1 else 0) /\
    h_mpp hn = (if (if Z.eqb c12 768 then mppw (hf8 x3) NW else hf8 x3) then 3 else 0) /\
    h_mtie hn = (if (if Z.eqb c12 772 then bit_of NW 7 else hf10 x3) then 1 else 0) /\
    h_msie hn = (if (if Z.eqb c12 772 then bit_of NW 3 else hf11 x3) then 1 else 0) /\
    h_meie hn = (if (if Z.eqb c12 772 then bit_of NW 11 else hf12 x3) then 1 else 0) /\
    h_msip hn = (if hf13 x3 then 1 else 0) /\
    Zmod.unsigned (m_fld x3 w 928 (hf14 x3) (m_pmpl NW)) = h_pmpcfg0 hn /\
    Zmod.unsigned (m_fld x3 w 944 (hf15 x3) NW) = h_pmpaddr0 hn /\
    Zmod.unsigned (m_fld x3 w 945 (hf16 x3) NW) = h_pmpaddr1 hn /\
    Zmod.unsigned (m_fld x3 w 946 (hf17 x3) NW) = h_pmpaddr2 hn /\
    Zmod.unsigned (m_fld x3 w 947 (hf18 x3) NW) = h_pmpaddr3 hn /\
    h_tw hn = (if (if Z.eqb c12 768 then bit_of NW 21 else hf19 x3) then 1 else 0) /\
    h_mprv hn = (if (if Z.eqb c12 768 then bit_of NW 17 else hf20 x3) then 1 else 0).
  Proof.
    intros Hrel Hc Hr Hnt S770 Hm hn.
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    cbv [m_fld]. rewrite Hnt, S770, Hm, Hc. cbn [orb andb].
    cbv [hn].
    destruct (five_addr c12) eqn:F5.
    - destruct (five_addr_spec c12 F5) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]];
        cbv [riscv.Spec.CSR.lookupCSR];
        cbn [Z.eqb Pos.eqb ccls_of cwrite csr_set hs_mscratch hs_mtvec hs_mepc hs_mcause hs_mtval hs_mie hs_mpie
             hs_mpp hs_mtie hs_msie hs_meie hs_msip hs_pmpcfg0 hs_pmpaddr0 hs_pmpaddr1 hs_pmpaddr2 hs_pmpaddr3 hs_tw hs_mprv
             h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3
             h_tw h_mprv];
        cbn [Z.eqb Pos.eqb];
        nfw_close.
    - cbv [five_addr five_addr8 pmp_addr] in F5. rewrite !Bool.orb_false_iff in F5.
      destruct F5 as [[[[[[[[E773 E832] E833] E834] E835] E768] E772] E836] [[[[E928 E944] E945] E946] E947]].
      assert (F5': five_addr c12 = false) by (cbv [five_addr five_addr8 pmp_addr]; rewrite E773, E832, E833, E834, E835, E768, E772, E836, E928, E944, E945, E946, E947; reflexivity).
      pose proof (class_table c12 Hr) as T. cbv [class_ok] in T.
      apply andb_prop in T; destruct T as [T _]; apply andb_prop in T; destruct T as [T0 _].
      apply Bool.eqb_prop in T0.
      assert (Hcl: ccls_of (riscv.Spec.CSR.lookupCSR c12) <> CFive).
      { intro E. rewrite E in T0. cbn in T0. rewrite F5' in T0. discriminate. }
      rewrite (cwrite_other c12 h _ Hr F5' Hcl).
      rewrite E773, E832, E833, E834, E835, E768, E772, E928, E944, E945, E946, E947. cbn [andb].
      nfw_close.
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
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    rewrite (csr_nontrap_unified _ _ _ _ _ _ _ Hf). cbn [snd].
    pose proof (m_isSys_false_f3 (Zmod.unsigned inst) 770 Hf) as S770.
    cbv [hw_rel].
    rewrite ev_nx1, ev_nx2, ev_nx3, ev_nx4, ev_nx5, ev_nx6, ev_nx7, ev_nx8, ev_nx9,
      ev_nx10, ev_nx11, ev_nx12, ev_nx13, ev_nx14, ev_nx15, ev_nx16, ev_nx17, ev_nx18, ev_nx19, ev_nx20, Hnt, S770.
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
      destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19 & F20).
      cbv [m_fld]. rewrite Hnt, S770, Hm. cbn [orb andb].
      rewrite HNW.
      cbv [m_fld] in F1, F2. rewrite Hnt, S770, Hm in F1, F2. cbn [orb andb] in F1, F2.
      rewrite Hm in F3, F4, F5. cbn [andb] in F3, F4, F5.
      cbv [m_fld] in F14, F15, F16, F17, F18. rewrite Hnt, S770, Hm in F14, F15, F16, F17, F18. cbn [orb andb] in F14, F15, F16, F17, F18.
      refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj F6 (conj F7 (conj F8 (conj R9 (conj F10 (conj F11 (conj F12 (conj F13 (conj F14 (conj F15 (conj F16 (conj F17 (conj F18 (conj F19 F20))))))))))))))))))).
    - assert (Hnw: m_wen (Zmod.unsigned inst) = false) by (exact Ew).
      cbv [m_fld]. rewrite Hnt, S770, Hnw. cbn [andb orb].
      cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
      repeat split; assumption.
  Qed.

  (** isa-conf2 lot C : [mstatus] et [pmpcfg0] par des termes explicites (les [try exact] essayés sur tous les buts
      faisaient exploser le [Qed] de [hw_ok_cwrite] au-delà de 9 Go). *)
  Lemma hw_ok_mstatus32 h v : 0 <= v -> @hw_ok 32 h -> @hw_ok 32 (csr_set h riscv.Spec.CSR.MStatus v).
  Proof.
    intros _ (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    change (csr_set h riscv.Spec.CSR.MStatus v) with
      (mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) (bitSlice v 3 4) (bitSlice v 7 8)
            (mpp_filter h.(h_mpp) (bitSlice v 11 13)) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
            h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) (bitSlice v 21 22) (bitSlice v 17 18)).
    exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj (bs1_01 v 3 ltac:(lia))
          (conj (bs1_01 v 7 ltac:(lia)) (conj (mpp_filter_ok _ _ A9) (conj A10 (conj A11
          (conj A12 (conj A13 (conj A14 (conj A15 (conj A16 (conj A17 (conj A18
          (conj (bs1_01 v 21 ltac:(lia)) (bs1_01 v 17 ltac:(lia))))))))))))))))))))).
  Qed.
  Lemma hw_ok_pmpcfg0_32 h v : @hw_ok 32 h -> @hw_ok 32 (csr_set h riscv.Spec.CSR.PMPCfg0 v).
  Proof.
    intros (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    change (csr_set h riscv.Spec.CSR.PMPCfg0 v) with
      (mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp)
            h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
            (pmp_legal v) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv)).
    assert (P: @u32 32 (pmp_legal v)).
    { cbv [u32]. try change (2 ^ Z.of_nat 32) with 4294967296. try change (2 ^ 32) with 4294967296. exact (pmp_legal_range v). }
    exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (conj A9 (conj A10 (conj A11
          (conj A12 (conj A13 (conj P (conj A15 (conj A16 (conj A17 (conj A18 (conj A19 A20))))))))))))))))))).
  Qed.

  Lemma hw_ok_cwrite cl h c v :
    @hw_ok 32 h -> 0 <= v < 4294967296 -> (cl = CFive -> five c) ->
    @hw_ok 32 (cwrite cl h c v).
  Proof.
    intros Hok Hv Hf. destruct cl; try exact Hok.
    cbv [cwrite]. destruct (Hf eq_refl) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]];
      lazymatch goal with
      | |- @hw_ok _ (csr_set _ riscv.Spec.CSR.MStatus _) => exact (hw_ok_mstatus32 h v ltac:(lia) Hok)
      | |- @hw_ok _ (csr_set _ riscv.Spec.CSR.PMPCfg0 _) => exact (hw_ok_pmpcfg0_32 h v Hok)
      | |- _ => idtac
      end;
      cbv [csr_set]; destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 & O19 & O20);
      cbv [hw_ok u32 hs_mscratch hs_mtvec hs_mepc hs_mcause hs_mtval hs_mie hs_mpie hs_mpp hs_mtie hs_msie hs_meie hs_msip hs_pmpcfg0 hs_pmpaddr0 hs_pmpaddr1 hs_pmpaddr2 hs_pmpaddr3 hs_tw hs_mprv] in *;
      cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3 h_tw h_mprv] in *;
      change (2 ^ Z.of_nat 32) with 4294967296 in *; change (2 ^ 32) with 4294967296 in *.
    all: (destruct (land_mask_bounds v ltac:(lia)) as [B1 B2]; destruct (pmp_legal_range v) as [B3 B4]; repeat split; try assumption; try lia;
          try (exact (bs1_01 v 3 ltac:(lia))); try (exact (bs1_01 v 7 ltac:(lia))); try (exact (bs1_01 v 11 ltac:(lia)));
          try (apply mpp_filter_ok; assumption)).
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
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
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
    intros Hrel Hok Hw Hout. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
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
    intros Hrel Hok Hw Hout. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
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
    intros Hrel Hok Hw Hout. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    rewrite Hw in Hout. rewrite decode_sret in Hout. cbn [psem_ins psem_ci] in Hout.
    assert (Htr: m_trap (hf9 x3) (Zmod.unsigned inst) = true) by (rewrite Hw; destruct (hf9 x3); vm_compute; reflexivity).
    destruct (hw_trap_common x3 h md v1 pc inst rdOld 2 Hrel Hok Htr
                ltac:(rewrite Hw; destruct (hf9 x3); vm_compute; reflexivity) ltac:(auto)
                ltac:(rewrite Hw; vm_compute; reflexivity))
      as (T1 & T2 & T3 & T4).
    injection Hout as <-.   (* isa-conf2 : sret lève l'instruction illégale dans les deux modes *)
    cbv [hw_post trap_out o_tr o_regs o_npc o_h o_md].
    refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4))))).
  Qed.

  (** Un mot illégal : trap de cause 2, [mtval] = [ill_tval] du mot (isa-conf). *)
  Lemma hw_ill x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    m_ill (Zmod.unsigned inst) = true ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok Hill Hout. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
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
    destruct (hw_trap_common_i x3 h md v1 pc inst rdOld 2 (ill_tval (Zmod.unsigned inst)) Hrel Hok Htr Hcz ltac:(auto)
                ltac:(rewrite Hill; reflexivity))
      as (T1 & T2 & T3 & T4).
    cbv [hw_post trap_out_i o_tr o_regs o_npc o_h o_md].
    refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4))))).
  Qed.

  (** isa-conf2 lot C : [mret] remet MPRV à 0 sauf retour en mode M. *)
  Lemma mret_mprv_rel h (b8 b20: bool) : h_mpp h = (if b8 then 3 else 0) -> h_mprv h = (if b20 then 1 else 0) ->
    mret_mprv h = (if (if b8 then b20 else false) then 1 else 0).
  Proof. intros E8 E20. cbv [mret_mprv]. rewrite E8, E20. destruct b8, b20; reflexivity. Qed.
  Lemma mret_mprv_01 h : h_mprv h = 0 \/ h_mprv h = 1 -> mret_mprv h = 0 \/ mret_mprv h = 1.
  Proof. intros H. cbv [mret_mprv]. destruct (Z.eqb (h_mpp h) 3); [exact H | left; reflexivity]. Qed.

  Lemma hw_mret x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    Zmod.unsigned inst = 807403635 ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok Hw Hout. pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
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
      + cbv [hw_rel]. cbn [mret_hw h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
        rewrite ev_nx1, ev_nx2, ev_nx3, ev_nx4, ev_nx5, ev_nx6, ev_nx7, ev_nx8, ev_nx9,
          ev_nx10, ev_nx11, ev_nx12, ev_nx13, ev_nx14, ev_nx15, ev_nx16, ev_nx17, ev_nx18, ev_nx19, ev_nx20, Hnt, S770.
        cbv [m_fld]. rewrite Hnt, S770. cbn iota.
        refine (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj _ (conj _ (conj _ (conj _ (conj R10 (conj R11 (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 _))))))))))))))))))).
        * exact R7.
        * reflexivity.
        * reflexivity.
        * rewrite R8. destruct (hf8 x3); reflexivity.
        * (* isa-conf2 lot C : MPRV remis à 0 par un retour en mode U *)
          cbn [h_mprv]. exact (mret_mprv_rel h _ _ R8 R20).
      + cbv [hw_ok mret_hw u32] in *. destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 & O19 & O20).
        cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
        refine (conj O1 (conj O2 (conj O3 (conj O4 (conj O5 (conj O6 (conj O8 (conj _ (conj _ (conj O10 (conj O11 (conj O12 (conj O13 (conj O14 (conj O15 (conj O16 (conj O17 (conj O18 (conj O19 _)))))))))))))))))));
          [auto .. | exact (mret_mprv_01 h O20)].
  Qed.

  (** [wfi] et [sfence.vma] : le matériel ne change aucun champ (A3.0). *)
  Lemma decode_wfi : decode RV32IM 273678451 = CSRInstruction Wfi.
  Proof. vm_compute. reflexivity. Qed.

  Lemma decode_sfence (w: Z) :
    m_isSfence w = true ->
    decode RV32IM w = CSRInstruction (Sfence_vma (bitSlice w 15 20) (bitSlice w 20 25)).
  Proof.
    intros H. destruct (sfence_fields w H) as (Hop & Hf3 & Hrd & Hf7).
    pose proof (decode_sys0 w Hop Hf3) as D. cbv zeta in D.
    assert (Hs: sysD (bitSlice w 7 12) (bitSlice w 15 20) (bitSlice w 20 25) (bitSlice w 25 32) (bitSlice w 20 32)
                = Sfence_vma (bitSlice w 15 20) (bitSlice w 20 25)).
    { cbv [sysD]. rewrite Hrd, Hf7. reflexivity. }
    rewrite Hs in D. exact D.
  Qed.

  Lemma decode_uret : decode RV32IM 2097267 = CSRInstruction Uret.
  Proof. vm_compute. reflexivity. Qed.

  (** isa-conf2 : [uret] (extension N retirée) et [sfence.vma] (pas de mode S) prennent le trap de l'instruction
      illégale, [mtval] 0, comme [sret]. *)
  Lemma hw_uret x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    Zmod.unsigned inst = 2097267 ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok Hw Hout.
    rewrite Hw in Hout. rewrite decode_uret in Hout. cbn [psem_ins psem_ci] in Hout.
    injection Hout as <-.
    assert (Htr: m_trap (hf9 x3) (Zmod.unsigned inst) = true) by (rewrite Hw; destruct (hf9 x3); vm_compute; reflexivity).
    destruct (hw_trap_common x3 h md v1 pc inst rdOld 2 Hrel Hok Htr
                ltac:(rewrite Hw; destruct (hf9 x3); vm_compute; reflexivity) ltac:(auto)
                ltac:(rewrite Hw; vm_compute; reflexivity))
      as (T1 & T2 & T3 & T4).
    cbv [hw_post trap_out o_tr o_regs o_npc o_h o_md].
    refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4))))).
  Qed.

  Lemma hw_sfence x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    m_isSfence (Zmod.unsigned inst) = true ->
    psem_ins (decode RV32IM (Zmod.unsigned inst)) regs h md pc = Some out ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok HS Hout.
    pose proof (Zmod.unsigned_range inst) as [Hw0 | [Hw0 | Hw0]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hw0.
    rewrite (decode_sfence _ HS) in Hout. cbn [psem_ins psem_ci] in Hout. injection Hout as <-.
    (* le terme explicite garde le module implicite du but (le [change] de Hw0 l'a changé, lia perdrait l'atome) *)
    pose proof (sfence_addr (Zmod.unsigned inst) Hw0 HS) as Ha.
    assert (S0: m_isSys (Zmod.unsigned inst) 0 = false).
    { cbv [m_isSys]. apply Bool.andb_false_intro2. apply Z.eqb_neq. lia. }
    assert (S1: m_isSys (Zmod.unsigned inst) 1 = false).
    { cbv [m_isSys]. apply Bool.andb_false_intro2. apply Z.eqb_neq. lia. }
    assert (Htr: m_trap (hf9 x3) (Zmod.unsigned inst) = true).
    { cbv [m_trap]. rewrite HS, Bool.orb_true_r. reflexivity. }
    destruct (hw_trap_common x3 h md v1 pc inst rdOld 2 Hrel Hok Htr
                ltac:(rewrite S0, S1; reflexivity) ltac:(auto) (ill_sfence_false _ HS))
      as (T1 & T2 & T3 & T4).
    cbv [hw_post trap_out o_tr o_regs o_npc o_h o_md].
    refine (conj Htr (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => T1) (conj T2 (conj T3 T4))))).
  Qed.

  Lemma hw_nop x3 h md (v1 pc inst rdOld: Word.word 32) (regs: Registers) out :
    hw_rel x3 h md -> @hw_ok 32 h ->
    nop_word (Zmod.unsigned inst) ->
    out = mkOut regs h md None false ->
    hw_post x3 v1 pc inst rdOld regs out (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok HN ->.
    pose proof (Zmod.unsigned_range inst) as [Hw0 | [Hw0 | Hw0]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hw0.
    destruct (nop_fields _ Hw0 HN) as (Hf3 & Hrd & Hill & S0 & S1 & S258 & S770 & S2 & Ssf & Hnw).
    assert (Hc: m_isCsr (Zmod.unsigned inst) = false).
    { cbv [m_isCsr]. rewrite Hf3. cbn [Z.eqb Pos.eqb negb andb].
      destruct (Z.eqb (bitSlice (Zmod.unsigned inst) 0 7) 115); reflexivity. }
    assert (Hnt: m_trap (hf9 x3) (Zmod.unsigned inst) = false).
    { cbv [m_trap m_csrTrap]. rewrite Hc, S0, S1, S258, Hill, S770, S2, Ssf. reflexivity. }
    cbv [hw_post o_tr o_regs o_npc o_h o_md].
    refine (conj Hnt (conj (or_intror (or_intror (conj Hrd eq_refl)))
                         (conj (fun H => False_ind _ (Bool.diff_false_true H)) (conj _ (conj _ Hok))))).
    - rewrite ev_privNpc, Hnt, S770. reflexivity.
    - cbv [hw_rel].
      rewrite ev_nx1, ev_nx2, ev_nx3, ev_nx4, ev_nx5, ev_nx6, ev_nx7, ev_nx8, ev_nx9,
        ev_nx10, ev_nx11, ev_nx12, ev_nx13, ev_nx14, ev_nx15, ev_nx16, ev_nx17, ev_nx18, ev_nx19, ev_nx20, Hnt, S770.
      cbv [m_fld]. rewrite Hnt, S770.
      rewrite (Hnw 832 ltac:(lia)), (Hnw 773 ltac:(lia)), (Hnw 833 ltac:(lia)), (Hnw 834 ltac:(lia)),
        (Hnw 835 ltac:(lia)), (Hnw 768 ltac:(lia)), (Hnw 772 ltac:(lia)),
        (Hnw 928 ltac:(lia)), (Hnw 944 ltac:(lia)), (Hnw 945 ltac:(lia)), (Hnw 946 ltac:(lia)), (Hnw 947 ltac:(lia)).
      cbn iota. exact Hrel.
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
      destruct HP as [[[[HP | HP] | HP] | [HP | HP]] | [HP | [HP | HP]]].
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
      + (* wfi : sans effet *)
        pose proof (isSys_word _ _ Hw0 HP) as Hw. change (115 + 261 * 1048576) with 273678451 in Hw.
        rewrite Hw in Hout. rewrite decode_wfi in Hout. cbn [psem_ins psem_ci] in Hout.
        (* isa-conf2 : le trap de wfi n'existe qu'en mode S, que le cœur n'a pas *)
        assert (Hms: PrivMode_eqb md Supervisor = false).
        { destruct Hrel as (_ & _ & _ & _ & _ & _ & _ & _ & R9 & _). rewrite R9. destruct (hf9 x3); reflexivity. }
        rewrite Hms in Hout. cbn [andb] in Hout. injection Hout as <-.
        exact (hw_nop x3 h md v1 pc inst rdOld regs _ Hrel Hok HP eq_refl).
      + (* sfence.vma : instruction illégale (isa-conf2) *)
        exact (hw_sfence x3 h md v1 pc inst rdOld regs out Hrel Hok HP Hout).
      + (* uret : instruction illégale (isa-conf2) *)
        pose proof (isSys_word _ _ Hw0 HP) as Hw. change (115 + 2 * 1048576) with 2097267 in Hw.
        exact (hw_uret x3 h md v1 pc inst rdOld regs out Hrel Hok Hw Hout).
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

  (** Un mot non privilégié se décode en une instruction I ou M, ou en une instruction invalide d'opcode LOAD,
      STORE ou BRANCH (le matériel les exécute comme [lw], [sw], branche non prise ; la plateforme privilégiée
      refuse leur trap : [memop]).  [wfi] et [sfence.vma] sont privilégiés depuis A3.0, [uret] depuis isa-conf2. *)
  Lemma nonpriv_cases (w: Z) :
    m_isP w = false ->
    (exists i, decode RV32IM w = IInstruction i) \/ (exists m, decode RV32IM w = MInstruction m) \/
    (decode RV32IM w = InvalidInstruction w /\ memop w = true).
  Proof.
    intros HP. destruct (decode_cases w) as [H | [H | [[ci H] | H]]].
    - auto.
    - auto.
    - pose proof (decode_csr_op _ _ H) as Hop.
      cbv [m_isP] in HP. repeat rewrite Bool.orb_false_iff in HP.
      destruct HP as [[[[[Hc N0] N1] [N770 N258]] Hill] [N261 [NSF N2]]].
      pose proof (bitSlice_range_ex w 12 15 ltac:(split; lia)) as H3.
      change (2 ^ (15 - 12)) with 8 in H3.
      assert (Hf: bitSlice w 12 15 = 0).
      { destruct (Z.eqb_spec (bitSlice w 12 15) 0) as [E0 | N].
        - exact E0.
        - exfalso. destruct (Z.eqb_spec (bitSlice w 12 15) 4) as [E4 | N4].
          + rewrite (decode_f3_4 _ Hop E4) in H. discriminate H.
          + rewrite (m_isCsr_true w Hop N N4) in Hc. discriminate Hc. }
      assert (NSF': andb (Z.eqb (bitSlice w 7 12) 0) (Z.eqb (bitSlice w 25 32) 9) = false).
      { cbv [m_isSfence] in NSF. rewrite Hop, Hf in NSF. cbn [Z.eqb Pos.eqb andb] in NSF. exact NSF. }
      exfalso.
      exact (decode_csr_nonpriv_aux w ci Hop Hf (isSys_nonP _ _ Hop Hf N0) (isSys_nonP _ _ Hop Hf N1)
               (isSys_nonP _ _ Hop Hf N770) (isSys_nonP _ _ Hop Hf N258) (isSys_nonP _ _ Hop Hf N261) NSF'
               (isSys_nonP _ _ Hop Hf N2) H).
    - right; right. split; [exact H |].
      cbv [m_isP] in HP. repeat rewrite Bool.orb_false_iff in HP. destruct HP as [[_ Hill] _].
      destruct (legal_complete _ H) as [Hl | Hm].
      + exfalso. cbv [m_ill] in Hill. rewrite Hl in Hill. discriminate Hill.
      + exact Hm.
  Qed.

  Lemma priv_shape (w: Z) :
    m_isP w = true ->
    (exists ci, decode RV32IM w = CSRInstruction ci) \/ decode RV32IM w = InvalidInstruction w.
  Proof.
    intros HP. cbv [m_isP] in HP. repeat rewrite Bool.orb_true_iff in HP.
    destruct HP as [[[[[HP | HP] | HP] | [HP | HP]] | HP] | [HP | [HP | HP]]].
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
    - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
      exact (decode_op115 w (proj1 (Z.eqb_eq _ _) HP)).
    - cbv [m_isSfence] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
      exact (decode_op115 w (proj1 (Z.eqb_eq _ _) HP)).
    - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
      exact (decode_op115 w (proj1 (Z.eqb_eq _ _) HP)).
  Qed.

  (** Un mot privilégié n'a pas l'opcode LOAD, STORE ou BRANCH. *)
  Lemma m_isP_op w : m_isP w = true ->
    bitSlice w 0 7 <> 3 /\ bitSlice w 0 7 <> 35 /\ bitSlice w 0 7 <> 99.
  Proof.
    intros H. cbv [m_isP] in H. repeat rewrite Bool.orb_true_iff in H.
    destruct H as [[[[[H | H] | H] | [H | H]] | H] | [H | [H | H]]].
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
    - cbv [m_isSys] in H. repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
      apply Z.eqb_eq in H. rewrite H. lia.
    - cbv [m_isSfence] in H. repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
      apply Z.eqb_eq in H. rewrite H. lia.
    - cbv [m_isSys] in H. repeat (apply Bool.andb_true_iff in H; destruct H as [H ?]).
      apply Z.eqb_eq in H. rewrite H. lia.
  Qed.

  (** isa-conf : un mot privilégié d'opcode MISC-MEM (15) est une instruction illégale, il prend un trap (le
      matériel lui donne x0 pour destination, [rv32GetDst]). *)
  Lemma m_isP_misc_trap um w : m_isP w = true -> bitSlice w 0 7 = 15 -> m_trap um w = true.
  Proof.
    intros H E. cbv [m_isP m_isCsr m_isSys m_isSfence] in H. rewrite E in H.
    cbn [Z.eqb Pos.eqb andb orb] in H. rewrite Bool.orb_false_r in H.
    cbv [m_trap]. rewrite H, Bool.orb_true_r. reflexivity.
  Qed.

  (** Un trap de la spécification privilégiée ne change aucun registre. *)
  Lemma psem_trap_regs ins (regs: Registers) h md pc out :
    psem_ins ins regs h md pc = Some out -> o_tr out = true -> o_regs out = regs.
  Proof.
    intros H Ht. destruct ins as [i|i|i|i|i|i|i|i|ci|i]; cbn [psem_ins] in H; try discriminate H.
    - cbv [jump_trap] in H. destruct (jmisb _ _ _); [| discriminate H]. injection H as <-. reflexivity.
    - destruct ci; cbv [psem_ci] in H;
        try (cbv [csr_out] in H; destruct (perm_trap _ _ _); [injection H as <-; reflexivity |];
             destruct (ccls_of _); try discriminate H; injection H as <-;
             first [reflexivity | (cbn in Ht; discriminate Ht)]);
        destruct md; cbn in H; try discriminate H;
        (* isa-conf2 : wfi en mode S dépend de TW *)
        repeat match type of H with context [if ?b then _ else _] => destruct b end;
        injection H as <-;
        first [reflexivity | (cbn in Ht; discriminate Ht)].
    - destruct (memop i); [discriminate H |]. injection H as <-. reflexivity.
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

  (** A4.2 : un chargement ou un rangement décodé a l'opcode LOAD (3) ou STORE (35). *)
  Lemma decode_mem_inv (w: Z) (ins: InstructionI) :
    ~ nonmem ins -> decode RV32IM w = IInstruction ins ->
    bitSlice w 0 7 = 3 \/ bitSlice w 0 7 = 35.
  Proof.
    intros Hm H. destruct ins; try (exfalso; exact (Hm I));
    cbv -[bitSlice signExtend Z.lor Z.shiftl Z.eqb] in H;
    repeat match type of H with
    | context [if ?c then _ else _] => destruct c eqn:?E; cbv iota in H; try discriminate H
    end.
    all: match goal with
         | E: (if (bitSlice _ 0 7 =? ?o) then (bitSlice _ 12 15 =? ?f) else false) = true |- _ =>
             destruct (ite_false_true _ _ E) as [Ea Eb]; apply Z.eqb_eq in Ea; clear -Ea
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
      destruct HP as [[[[[HP | HP] | HP] | [HP | HP]] | HP] | [HP | [HP | HP]]].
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
      - destruct (ill_not_jump _ HP) as (H1 & H2 & H3 & _). auto.
      - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
        apply Z.eqb_eq in HP. rewrite HP. cbn. auto.
      - cbv [m_isSfence] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
        apply Z.eqb_eq in HP. rewrite HP. cbn. auto.
      - cbv [m_isSys] in HP. repeat (apply Bool.andb_true_iff in HP; destruct HP as [HP ?]).
        apply Z.eqb_eq in HP. rewrite HP. cbn. auto. }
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
    intros (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 & O19 & O20) Hmd.
    pose proof (Zmod.unsigned_range pc) as [Hr | [Hr | Hr]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hr.
    pose proof (Zmod.unsigned_range t) as [Ht | [Ht | Ht]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Ht.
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
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    assert (Hmd: md = User \/ md = Machine) by (rewrite R9; destruct (hf9 x3); auto).
    refine (conj _ (conj _ (conj _ (hw_ok_jtrap h md pc t Hok Hmd)))).
    - cbv [rv32PrivValJ]. cbn [evalExpr]. rewrite HJ. reflexivity.
    - cbv [rv32PrivNpcJ]. cbn [evalExpr evalUniBit evalBinBit]. rewrite HJ.
      change (evalZeroExtendTrunc 32 (Zmod.and (hf2 x3) (Zmod.not K3)) = trap_target h).
      rewrite kami_evalZeroExtendTrunc_32.
      apply Zmod.unsigned_inj. rewrite unsigned_and_mask.
      replace (trap_target h) with (trap_target (mkHW 0 (h_mtvec h) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) by reflexivity.
      rewrite trap_target_unsigned, R2; [reflexivity|].
      pose proof (Zmod.unsigned_range (hf2 x3)) as [Hr | [Hr | Hr]]; [|lia|lia].
      rewrite R2 in Hr. change (2 ^ Z.of_nat 32) with 4294967296 in Hr. change (2 ^ 32) with 4294967296. exact Hr.
    - cbv [rv32PrivNextJ]. cbn [evalExpr]. rewrite HJ. cbv iota.
      cbv [hw_rel]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3 trap_hw_i].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj R10 (conj R11 (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 R20))))))))))))))))))).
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

(** * Interruptions (A3.1) : les enveloppes [rv32Priv*I] valent l'entrée d'interruption de la
    spécification quand [irqNow] est vrai, et les enveloppes [J] sinon. *)
Section IR.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)}.
  Local Notation nwidth := (Z.to_nat width).
  Local Notation VD := (Var type (SyntaxKind (MemTypes.Data rv32DataBytes))).
  Local Notation VP := (Var type (SyntaxKind (Pc nwidth))).
  Local Notation VI := (Var type (SyntaxKind (MemTypes.Data rv32InstBytes))).

  (** [irqNow] côté matériel : (MSIE et MSIP) ou (MTIE et le fil [b]), et (mode U ou MIE). *)
  Definition m_irq (x: fullType type (SyntaxKind rv32PrivK)) (b: bool) : bool :=
    andb (orb (andb (hf11 x) (hf13 x)) (andb (hf10 x) b)) (orb (hf9 x) (hf6 x)).

  Lemma ev_irqNow x b :
    evalExpr (rv32IrqNow type (Var type (SyntaxKind rv32PrivK) x) (Var type (SyntaxKind Bool) b)) = m_irq x b.
  Proof. reflexivity. Qed.

  (** Valeur du champ [mcause] d'une interruption : 2^31 + 3 (MSI) ou 2^31 + 7 (MTI). *)
  Lemma ev_irqCause x :
    Zmod.unsigned (evalExpr (rv32IrqCause type (Var type (SyntaxKind rv32PrivK) x)))
    = 2 ^ 31 + (if andb (hf11 x) (hf13 x) then 3 else 7).
  Proof.
    cbv [rv32IrqCause]. cbn [evalExpr evalBinBit evalUniBit].
    match goal with |- context [if ?c then _ else _] => destruct c eqn:E end.
    - change (andb (hf11 x) (hf13 x) = true) in E. rewrite E. vm_compute. reflexivity.
    - change (andb (hf11 x) (hf13 x) = false) in E. rewrite E. vm_compute. reflexivity.
  Qed.

  Lemma m_irq_iff x b h md : hw_rel x h md -> (m_irq x b = true <-> irq_takenR (of_hw h) md b).
  Proof.
    intros (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    cbv [irq_takenR irq_pend of_hw m_irq]. cbn [r_msie r_msip r_mie r_mtie].
    rewrite R6, R9, R10, R11, R13.
    destruct (hf6 x), (hf9 x), (hf10 x), (hf11 x), (hf13 x), b; cbn; split; intro H;
      first [ discriminate H | reflexivity | (destruct H as [H1 H2]; first [discriminate H1 | (destruct H2 as [H2 | [H2 H3]]; discriminate)]) | idtac ].
    all: try (destruct H as [H1 H2]; cbn in H1; discriminate H1).
    all: try (split; [reflexivity | first [left; reflexivity | right; split; reflexivity]]).
  Qed.

  Lemma hw_ok_irq h md (pc: Word.word 32) :
    @hw_ok 32 h -> (md = User \/ md = Machine) ->
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) (irq_mcause (of_hw h)) 0).
  Proof.
    intros (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 & O19 & O20) Hmd.
    pose proof (Zmod.unsigned_range pc) as [Hr | [Hr | Hr]]; [|lia|lia].
    change (2 ^ Z.of_nat 32) with 4294967296 in Hr.
    destruct (land_mask_bounds _ Hr) as [Hl1 Hl2].
    cbv [hw_ok trap_hw_i u32]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
    change (2 ^ Z.of_nat 32) with 4294967296 in *. change (2 ^ 32) with 4294967296 in *.
    refine (conj O1 (conj O2 (conj Hl1 (conj Hl2 (conj _ (conj _ (conj _ (conj _ (conj _ (conj O10 (conj O11 (conj O12 (conj O13 (conj O14 (conj O15 (conj O16 (conj O17 (conj O18 (conj O19 O20))))))))))))))))))).
    - exact (irq_mcause_bounds (width := 32) (of_hw h)).
    - lia.
    - left. reflexivity.
    - exact O7.
    - destruct Hmd as [E | E]; subst; cbn [encodePrivMode]; auto.
  Qed.

  Local Notation XS x := (Var type (SyntaxKind rv32PrivK) x).

  Lemma ev_privIsI x3 b v1 v2 pc inst :
    evalExpr (rv32PrivIsI nwidth type x3 b v1 v2 pc inst)
    = orb (evalExpr (rv32PrivIsJ nwidth type x3 v1 v2 pc inst)) (m_irq x3 b).
  Proof. cbv [rv32PrivIsI]. cbn [evalExpr evalBinBool]. rewrite ev_irqNow. reflexivity. Qed.

  Lemma ev_privIsI_T x3 b v1 v2 pc inst :
    m_irq x3 b = true ->
    evalExpr (rv32PrivIsI nwidth type x3 b v1 v2 pc inst) = true.
  Proof. intros H. rewrite ev_privIsI, H. apply Bool.orb_true_r. Qed.

  Lemma ev_privIsI_F x3 b v1 v2 pc inst :
    m_irq x3 b = false ->
    evalExpr (rv32PrivIsI nwidth type x3 b v1 v2 pc inst) = evalExpr (rv32PrivIsJ nwidth type x3 v1 v2 pc inst).
  Proof. intros H. rewrite ev_privIsI, H. apply Bool.orb_false_r. Qed.

  Lemma ev_privValI_F x3 b v1 v2 rdOld pc inst :
    m_irq x3 b = false ->
    evalExpr (rv32PrivValI nwidth type x3 b v1 v2 rdOld pc inst)
    = evalExpr (rv32PrivValJ nwidth type x3 v1 v2 rdOld pc inst).
  Proof. intros H. cbv [rv32PrivValI]. cbn [evalExpr]. rewrite ev_irqNow, H. reflexivity. Qed.

  Lemma ev_privNpcI_F x3 b v1 v2 pc inst :
    m_irq x3 b = false ->
    evalExpr (rv32PrivNpcI nwidth type x3 b v1 v2 pc inst) = evalExpr (rv32PrivNpcJ nwidth type x3 v1 v2 pc inst).
  Proof. intros H. cbv [rv32PrivNpcI]. cbn [evalExpr]. rewrite ev_irqNow, H. reflexivity. Qed.

  Lemma ev_privNextI_F x3 b v1 v2 pc inst :
    m_irq x3 b = false ->
    evalExpr (rv32PrivNextI nwidth type x3 b v1 v2 pc inst) = evalExpr (rv32PrivNextJ nwidth type x3 v1 v2 pc inst).
  Proof. intros H. cbv [rv32PrivNextI]. cbn [evalExpr]. rewrite ev_irqNow, H. reflexivity. Qed.

  Lemma hw_irq x3 b h md (v1 v2 pc inst rdOld: Word.word 32) :
    hw_rel x3 h md -> @hw_ok 32 h -> m_irq x3 b = true ->
    evalExpr (rv32PrivValI nwidth type x3 b v1 v2 rdOld pc inst) = rdOld /\
    evalExpr (rv32PrivNpcI nwidth type x3 b v1 v2 pc inst) = trap_target h /\
    hw_rel (evalExpr (rv32PrivNextI nwidth type x3 b v1 v2 pc inst))
           (trap_hw_i h md (Zmod.unsigned pc) (irq_mcause (of_hw h)) 0) Machine /\
    @hw_ok 32 (trap_hw_i h md (Zmod.unsigned pc) (irq_mcause (of_hw h)) 0).
  Proof.
    intros Hrel Hok HI.
    pose proof Hrel as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19 & R20).
    assert (Hmd: md = User \/ md = Machine) by (rewrite R9; destruct (hf9 x3); auto).
    refine (conj _ (conj _ (conj _ (hw_ok_irq h md pc Hok Hmd)))).
    - cbv [rv32PrivValI]. cbn [evalExpr]. rewrite ev_irqNow, HI. reflexivity.
    - cbv [rv32PrivNpcI]. cbn [evalExpr evalUniBit evalBinBit]. rewrite ev_irqNow, HI.
      change (evalZeroExtendTrunc 32 (Zmod.and (hf2 x3) (Zmod.not K3)) = trap_target h).
      rewrite kami_evalZeroExtendTrunc_32.
      apply Zmod.unsigned_inj. rewrite unsigned_and_mask.
      replace (trap_target h) with (trap_target (mkHW 0 (h_mtvec h) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) by reflexivity.
      rewrite trap_target_unsigned, R2; [reflexivity|].
      pose proof (Zmod.unsigned_range (hf2 x3)) as [Hr | [Hr | Hr]]; [|lia|lia].
      rewrite R2 in Hr. change (2 ^ Z.of_nat 32) with 4294967296 in Hr. change (2 ^ 32) with 4294967296. exact Hr.
    - cbv [rv32PrivNextI]. cbn [evalExpr]. rewrite ev_irqNow, HI. cbv iota.
      cbv [hw_rel]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3 trap_hw_i].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj R10 (conj R11 (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 R20))))))))))))))))))).
      + exact R1.
      + exact R2.
      + change (Zmod.unsigned (Zmod.and (evalZeroExtendTrunc 32 pc) (Zmod.not K3)) = Z.land (Zmod.unsigned pc) (-4)).
        rewrite kami_evalZeroExtendTrunc_32, unsigned_and_mask. reflexivity.
      + (* mcause : MSI (3) l'emporte sur MTI (7) *)
        match goal with |- Zmod.unsigned (hf4 ?st) = _ =>
          replace (hf4 st) with (evalExpr (rv32IrqCause type (Var type (SyntaxKind rv32PrivK) x3))) by reflexivity end.
        rewrite ev_irqCause.
        cbv [irq_mcause irq_code]. cbn [of_hw r_msie r_msip]. rewrite R11, R13.
        destruct (hf11 x3), (hf13 x3); reflexivity.
      + exact k32_0.
      + reflexivity.
      + exact R6.
      + change (encodePrivMode md = (if negb (hf9 x3) then 3 else 0)).
        rewrite R9. destruct (hf9 x3); reflexivity.
      + reflexivity.
  Qed.

  Definition hw_postI x3 b (v1 v2 pc inst rdOld: Word.word 32) (regs: Registers) (out: Out) (rd: Z) : Prop :=
    ((o_tr out = true /\ o_regs out = regs)
     \/ o_regs out = setReg rd (evalExpr (rv32PrivValI nwidth type x3 b v1 v2 rdOld pc inst)) regs
     \/ (rd = 0 /\ o_regs out = regs)) /\
    (o_tr out = true -> evalExpr (rv32PrivValI nwidth type x3 b v1 v2 rdOld pc inst) = rdOld) /\
    evalExpr (rv32PrivNpcI nwidth type x3 b v1 v2 pc inst)
    = (match o_npc out with Some p => p | None => pc ^+ $4 end) /\
    hw_rel (evalExpr (rv32PrivNextI nwidth type x3 b v1 v2 pc inst)) (o_h out) (o_md out) /\
    @hw_ok 32 (o_h out).

  Lemma hw_matchesI x3 b h md (v1 v2 pc inst rdOld: Word.word 32) (regs: Registers) :
    hw_rel x3 h md -> @hw_ok 32 h -> m_irq x3 b = true ->
    hw_postI x3 b v1 v2 pc inst rdOld regs (irq_out h md pc regs) (bitSlice (Zmod.unsigned inst) 7 12).
  Proof.
    intros Hrel Hok HI.
    destruct (hw_irq x3 b h md v1 v2 pc inst rdOld Hrel Hok HI) as (Hval & Hnpc & Hnrel & Hnok).
    cbv [hw_postI irq_out trap_out_i o_tr o_regs o_npc o_h o_md].
    refine (conj (or_introl (conj eq_refl eq_refl)) (conj (fun _ => Hval) (conj Hnpc (conj Hnrel Hnok)))).
  Qed.

  (** Les registres privilégiés « sans interruption possible » : l'invariant de T-user (décision D5).
      Il est établi par l'état initial (rien n'est activé) et conservé par tout pas d'un mot non
      privilégié, qui ne touche pas au registre privilégié. *)
  (** A4.2 : PMP éteinte et mode M ([pmpcfg0] = 0, valeur de remise à zéro) : aucun accès mémoire
      n'est refusé ([memFault_off]). *)
  Definition pmp_off (x: fullType type (SyntaxKind rv32PrivK)) : Prop :=
    orb (hf9 x) (andb (hf20 x) (negb (hf8 x))) = false /\ Zmod.unsigned (hf14 x) = 0.   (* lot C : données en mode M *)

  Local Notation RFp nm x := (Kami.Lib.VectorFacts.Vector_nth_map (Struct.attrType (A:=Kind)) type rv32PrivStr x
                               (Kami.Lib.VectorFacts.Vector_find (Kami.Notations.fieldAccessor nm) rv32PrivStr)).

  Lemma memFaultD_off x (a i: Word.word 32) : pmp_off x -> evalExpr (rv32MemFaultD nwidth type x a i) = false.
  Proof.
    intros [H9 H14].
    assert (E14: hf14 x = Zmod.zero) by (apply Zmod.unsigned_inj; rewrite H14; reflexivity).
    cbv [rv32MemFaultD rv32PmpOk rv32PmpEntry rv32PmpUm fst snd].
    cbn [evalExpr evalUniBool evalBinBool evalUniBit evalBinBit].
    change (RFp "pmpcfg0" x) with (hf14 x). change (RFp "umode" x) with (hf9 x).
    change (RFp "mprv" x) with (hf20 x). change (RFp "mppm" x) with (hf8 x).
    rewrite E14, H9. vm_compute. reflexivity.
  Qed.

  (** C4b : PMP éteinte en mode M, le fetch n'est jamais refusé. *)
  Lemma fetchBad_off x (pc: Word.word 32) : pmp_off x -> evalExpr (rv32FetchBad nwidth type x pc) = false.
  Proof.
    intros [H9 H14]. apply Bool.orb_false_iff in H9 as [H9 _].
    assert (E14: hf14 x = Zmod.zero) by (apply Zmod.unsigned_inj; rewrite H14; reflexivity).
    cbv [rv32FetchBad rv32FPmpOk rv32FPmpEntry fst snd].
    cbn [evalExpr evalUniBool evalBinBool evalUniBit evalBinBit].
    change (RFp "pmpcfg0" x) with (hf14 x). change (RFp "umode" x) with (hf9 x).
    rewrite E14, H9. vm_compute. reflexivity.
  Qed.

  Lemma fb_pc_conv x (kpc rpc: Word.word 32) :
    kpc = rpc -> evalExpr (rv32FetchBad nwidth type x rpc) = false -> evalExpr (rv32FetchBad nwidth type x kpc) = false.
  Proof. intros -> H. exact H. Qed.

  Lemma memFault_off x (pc a i: Word.word 32) : pmp_off x -> evalExpr (rv32MemFault nwidth type x pc a i) = false.
  Proof.
    intros H. cbv [rv32MemFault]. cbn [evalExpr evalBinBool].
    rewrite (fetchBad_off x pc H), (memFaultD_off x a i H). reflexivity.
  Qed.

  (** ** A4.2 : la vérification PMP du matériel ([rv32MemFault]) est la règle [pmp_ok] de la spécification. *)
  Lemma pmp_split (n1 n2 n3: nat) (w: Word.word (n1 + n2 + n3)) :
    Zmod.unsigned (split2 n1 n2 (split1 (n1 + n2) n3 w)) = bitSlice (Zmod.unsigned w) (Z.of_nat n1) (Z.of_nat n1 + Z.of_nat n2).
  Proof. rewrite <- Z_of_N_wordToN. exact (unsigned_split2_split1_as_bitSlice' n1 n2 n3 w). Qed.

  Lemma bitSlice1_testbit u k : 0 <= k -> bitSlice u k (k + 1) = Z.b2z (Z.testbit u k).
  Proof. intros Hk. rewrite bitSlice_alt by lia. replace (k + 1 - k) with 1 by lia. rewrite Z.pow_1_r. rewrite Z.testbit_spec' by lia. reflexivity. Qed.

  Lemma pmp_cfgbit (n1 n3: nat) (w: Word.word (n1 + 1 + n3)) :
    (if isEq (Bit 1) (split2 n1 1 (split1 (n1 + 1) n3 w)) (evalConstT $1) then true else false)
    = Z.testbit (Zmod.unsigned w) (Z.of_nat n1).
  Proof.
    rewrite isEq_Bit_eqb, pmp_split. change (Z.of_nat 1) with 1. rewrite bitSlice1_testbit by lia.
    assert (E1: Zmod.unsigned (evalConstT (k := Bit 1) $1) = 1) by (vm_compute; reflexivity). rewrite E1.
    destruct (Z.testbit _ _); reflexivity.
  Qed.

  Lemma pmp_ltb n (a b: Word.word n) : evalBinBitBool (Lt n) a b = Z.ltb (Zmod.unsigned a) (Zmod.unsigned b).
  Proof. reflexivity. Qed.


  Lemma pmp_w1 (a: Word.word 32) (c: Word.word 34) : Zmod.unsigned c <= 3 ->
    Zmod.unsigned (split2 2 32 (split1 (2 + 32) 0 (evalZeroExtendTrunc 34 a + c)%Zmod)) = (Zmod.unsigned a + Zmod.unsigned c) / 4.
  Proof.
    intros Hc. rewrite pmp_split. rewrite Zmod.unsigned_add.
    rewrite kami_evalZeroExtendTrunc by lia. rewrite Zmod.unsigned_of_Z, Z_of_N_wordToN.
    pose proof (Zmod.unsigned_range a) as [Ha | [Ha | Ha]]; [|lia|lia].
    pose proof (Zmod.unsigned_range c) as [Hc0 | [Hc0 | Hc0]]; [|lia|lia].
    set (ua := Zmod.unsigned a) in *. set (uc := Zmod.unsigned c) in *.
    assert (P32: 2 ^ Z.of_nat 32 = 4294967296) by reflexivity.
    assert (P34: 2 ^ Z.of_nat 34 = 17179869184) by reflexivity.
    rewrite P34. rewrite P32 in Ha.
    rewrite bitSlice_alt by lia. change (Z.of_nat 2) with 2. change (Z.of_nat 32) with 32.
    change (2 ^ (2 + 32 - 2)) with 4294967296. change (2 ^ 2) with 4.
    rewrite (Z.mod_small ua 17179869184) by lia.
    rewrite (Z.mod_small (ua + uc) 17179869184) by lia.
    apply Z.mod_small. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
  Qed.

  Lemma pmp_w0 (a: Word.word 32) :
    Zmod.unsigned (split2 2 32 (split1 (2 + 32) 0 (evalZeroExtendTrunc 34 a))) = Zmod.unsigned a / 4.
  Proof.
    rewrite pmp_split. rewrite kami_evalZeroExtendTrunc by lia. rewrite Zmod.unsigned_of_Z, Z_of_N_wordToN.
    pose proof (Zmod.unsigned_range a) as [Ha | [Ha | Ha]]; [|lia|lia].
    set (ua := Zmod.unsigned a) in *.
    assert (P32: 2 ^ Z.of_nat 32 = 4294967296) by reflexivity.
    assert (P34: 2 ^ Z.of_nat 34 = 17179869184) by reflexivity.
    rewrite P34. rewrite P32 in Ha.
    rewrite bitSlice_alt by lia. change (Z.of_nat 2) with 2. change (Z.of_nat 32) with 32.
    change (2 ^ (2 + 32 - 2)) with 4294967296. change (2 ^ 2) with 4.
    rewrite (Z.mod_small ua 17179869184) by lia.
    apply Z.mod_small. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
  Qed.

  Definition m_pmp_at (w: Z) : AccessType := if Z.eqb (bitSlice w 0 7) 35 then Store else Load.
  Definition m_pmp_szm1 (w: Z) : Z := if Z.eqb (bitSlice w 12 14) 0 then 0 else if Z.eqb (bitSlice w 12 14) 1 then 1 else 3.

  Lemma pmp_cfg_testbit c s k : 0 <= s -> 0 <= k < 8 -> Z.testbit (Z.land (Z.shiftr c s) 255) k = Z.testbit c (s + k).
  Proof.
    intros Hs Hk. change 255 with (Z.ones 8). rewrite Z.land_spec, Z.ones_spec_low by lia.
    rewrite Bool.andb_true_r, Z.shiftr_spec by lia. f_equal; lia.
  Qed.


  Lemma ev_memFaultD x (a i: Word.word 32) :
    evalExpr (rv32MemFaultD nwidth type x a i) =
    negb (pmp_ok (Zmod.unsigned (hf14 x)) (Zmod.unsigned (hf15 x)) (Zmod.unsigned (hf16 x))
                 (Zmod.unsigned (hf17 x)) (Zmod.unsigned (hf18 x))
                 (if orb (hf9 x) (andb (hf20 x) (negb (hf8 x))) then User else Machine) (m_pmp_at (Zmod.unsigned i))
                 (Zmod.unsigned a) (m_pmp_szm1 (Zmod.unsigned i) + 1)).
  Proof.
    cbv [rv32MemFaultD rv32PmpOk rv32PmpEntry rv32PmpUm fst snd rv32PmpW0 rv32PmpW1 rv32PmpA34 rv32PmpSzM1 rv32PmpIsSt].
    cbn [evalExpr evalUniBool evalBinBool evalUniBit evalBinBit].
    change (RFp "pmpcfg0" x) with (hf14 x). change (RFp "umode" x) with (hf9 x).
    change (RFp "mprv" x) with (hf20 x). change (RFp "mppm" x) with (hf8 x).
    change (RFp "pmpaddr0" x) with (hf15 x). change (RFp "pmpaddr1" x) with (hf16 x).
    change (RFp "pmpaddr2" x) with (hf17 x). change (RFp "pmpaddr3" x) with (hf18 x).
    simpl evalExpr.
    rewrite (pmp_cfgbit 3 (31 - 3) (hf14 x)), (pmp_cfgbit 0 (31 - 0) (hf14 x)), (pmp_cfgbit 1 (31 - 1) (hf14 x)), (pmp_cfgbit 11 (31 - 11) (hf14 x)), (pmp_cfgbit 8 (31 - 8) (hf14 x)), (pmp_cfgbit 9 (31 - 9) (hf14 x)), (pmp_cfgbit 19 (31 - 19) (hf14 x)), (pmp_cfgbit 16 (31 - 16) (hf14 x)), (pmp_cfgbit 17 (31 - 17) (hf14 x)), (pmp_cfgbit 27 (31 - 27) (hf14 x)), (pmp_cfgbit 24 (31 - 24) (hf14 x)), (pmp_cfgbit 25 (31 - 25) (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (3 + 1 + (31 - 3))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (0 + 1 + (31 - 0))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (1 + 1 + (31 - 1))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (11 + 1 + (31 - 11))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (8 + 1 + (31 - 8))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (9 + 1 + (31 - 9))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (19 + 1 + (31 - 19))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (16 + 1 + (31 - 16))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (17 + 1 + (31 - 17))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (27 + 1 + (31 - 27))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (24 + 1 + (31 - 24))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (25 + 1 + (31 - 25))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    cbn [evalBinBitBool].
    rewrite (pmp_w0 a).
    set (f := split2 12 2 (split1 (12 + 2) 18 i)).
    assert (Hf: Zmod.unsigned f = bitSlice (Zmod.unsigned i) 12 14) by (subst f; rewrite pmp_split; reflexivity).
    assert (HS3: forall (S: Word.word 34),
                 S = (if (if isEq (Bit 2) f (evalConstT $0) then true else false) then evalConstT $0
                      else if (if isEq (Bit 2) f (evalConstT $1) then true else false) then evalConstT $1 else evalConstT $3) ->
                 Zmod.unsigned S = m_pmp_szm1 (Zmod.unsigned i)).
    { intros S ->. rewrite !isEq_Bit_eqb. cbv [m_pmp_szm1]. rewrite <- Hf.
      assert (E0: Zmod.unsigned (evalConstT (k := Bit 2) $0) = 0) by (vm_compute; reflexivity).
      assert (E1: Zmod.unsigned (evalConstT (k := Bit 2) $1) = 1) by (vm_compute; reflexivity).
      rewrite E0, E1.
      destruct (Zmod.unsigned f =? 0); [vm_compute; reflexivity|].
      destruct (Zmod.unsigned f =? 1); vm_compute; reflexivity. }
    match goal with |- context [(evalZeroExtendTrunc 34 a + ?c)%Zmod] => set (S := c) end.
    pose proof (HS3 S eq_refl) as HS.
    rewrite (pmp_w1 a S) by (rewrite HS; cbv [m_pmp_szm1]; repeat (destruct (_ =? _)); lia).
    rewrite HS.
    assert (Hs1: Zmod.unsigned (split1 7 25 i) = bitSlice (Zmod.unsigned i) 0 7)
      by (rewrite <- !Z_of_N_wordToN; exact (unsigned_split1_as_bitSlice 7 25 i)).
    assert (Hst: Zmod.unsigned (evalConstT (k := Bit 7) $IsaRv32.opcode_STORE) = 35) by (vm_compute; reflexivity).
    rewrite !isEq_Bit_eqb, Hs1, Hst.
    assert (Z0: Zmod.unsigned (evalConstT (k := Bit 32) $0) = 0) by (vm_compute; reflexivity).
    rewrite ?Z0.
    cbv [pmp_ok entry_match entry_ok region overlaps contains perm cfg_r cfg_w no_match_ok pmp_cfg pmp_addr m_pmp_at].
    cbv [PmpSpec.pmp_addr].
    rewrite !pmp_cfg_testbit by lia.
    replace (Zmod.unsigned a + (m_pmp_szm1 (Zmod.unsigned i) + 1) - 1) with (Zmod.unsigned a + m_pmp_szm1 (Zmod.unsigned i)) by lia.
    try change (8 * Z.of_nat 0 + 0) with 0. try change (8 * Z.of_nat 0 + 1) with 1. try change (8 * Z.of_nat 0 + 3) with 3. try change (8 * Z.of_nat 1 + 0) with 8. try change (8 * Z.of_nat 1 + 1) with 9. try change (8 * Z.of_nat 1 + 3) with 11. try change (8 * Z.of_nat 2 + 0) with 16. try change (8 * Z.of_nat 2 + 1) with 17. try change (8 * Z.of_nat 2 + 3) with 19. try change (8 * Z.of_nat 3 + 0) with 24. try change (8 * Z.of_nat 3 + 1) with 25. try change (8 * Z.of_nat 3 + 3) with 27.
    try change (Z.of_nat 3) with 3. try change (Z.of_nat 0) with 0. try change (Z.of_nat 1) with 1. try change (Z.of_nat 11) with 11. try change (Z.of_nat 8) with 8. try change (Z.of_nat 9) with 9. try change (Z.of_nat 19) with 19. try change (Z.of_nat 16) with 16. try change (Z.of_nat 17) with 17. try change (Z.of_nat 27) with 27. try change (Z.of_nat 24) with 24. try change (Z.of_nat 25) with 25.
    set (u := Zmod.unsigned (hf14 x)).
    destruct (Z.testbit u 3), (Z.testbit u 11), (Z.testbit u 19), (Z.testbit u 27),
             (orb (hf9 x) (andb (hf20 x) (negb (hf8 x)))), (bitSlice (Zmod.unsigned i) 0 7 =? 35);
      cbv beta iota; cbn [andb orb negb]; rewrite ?Z.leb_antisym; try reflexivity.
  Qed.


  (** C4b : la vérification PMP du fetch du matériel ([rv32FetchBad]) est la règle [pmp_ok] de la
      spécification pour un accès instruction de 4 octets. *)
  Lemma ev_fetchBad x (pc: Word.word 32) :
    evalExpr (rv32FetchBad nwidth type x pc) =
    negb (pmp_ok (Zmod.unsigned (hf14 x)) (Zmod.unsigned (hf15 x)) (Zmod.unsigned (hf16 x))
                 (Zmod.unsigned (hf17 x)) (Zmod.unsigned (hf18 x))
                 (if hf9 x then User else Machine) Instr (Zmod.unsigned pc) 4).
  Proof.
    cbv [rv32FetchBad rv32FPmpOk rv32FPmpEntry fst snd rv32FPmpW0 rv32FPmpW1 rv32FPmpA34].
    cbn [evalExpr evalUniBool evalBinBool evalUniBit evalBinBit].
    change (RFp "pmpcfg0" x) with (hf14 x). change (RFp "umode" x) with (hf9 x).
    change (RFp "pmpaddr0" x) with (hf15 x). change (RFp "pmpaddr1" x) with (hf16 x).
    change (RFp "pmpaddr2" x) with (hf17 x). change (RFp "pmpaddr3" x) with (hf18 x).
    simpl evalExpr.
    rewrite (pmp_cfgbit 3 (31 - 3) (hf14 x)), (pmp_cfgbit 2 (31 - 2) (hf14 x)), (pmp_cfgbit 11 (31 - 11) (hf14 x)), (pmp_cfgbit 10 (31 - 10) (hf14 x)), (pmp_cfgbit 19 (31 - 19) (hf14 x)), (pmp_cfgbit 18 (31 - 18) (hf14 x)), (pmp_cfgbit 27 (31 - 27) (hf14 x)), (pmp_cfgbit 26 (31 - 26) (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (3 + 1 + (31 - 3))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (2 + 1 + (31 - 2))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (11 + 1 + (31 - 11))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (10 + 1 + (31 - 10))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (19 + 1 + (31 - 19))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (18 + 1 + (31 - 18))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (27 + 1 + (31 - 27))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    change (@Zmod.unsigned (2 ^ Z.of_nat (26 + 1 + (31 - 26))) (hf14 x)) with (Zmod.unsigned (hf14 x)).
    cbn [evalBinBitBool].
    rewrite (pmp_w0 pc).
    match goal with |- context [(evalZeroExtendTrunc 34 pc + ?c)%Zmod] => set (S := c) end.
    assert (HS: Zmod.unsigned S = 3) by (subst S; vm_compute; reflexivity).
    rewrite (pmp_w1 pc S) by (rewrite HS; lia).
    rewrite HS.
    assert (Z0: Zmod.unsigned (evalConstT (k := Bit 32) $0) = 0) by (vm_compute; reflexivity).
    rewrite ?Z0.
    cbv [pmp_ok entry_match entry_ok region overlaps contains perm cfg_r cfg_w cfg_x no_match_ok pmp_cfg pmp_addr].
    cbv [PmpSpec.pmp_addr].
    rewrite !pmp_cfg_testbit by lia.
    replace (Zmod.unsigned pc + 4 - 1) with (Zmod.unsigned pc + 3) by lia.
    try change (8 * Z.of_nat 0 + 2) with 2. try change (8 * Z.of_nat 0 + 3) with 3. try change (8 * Z.of_nat 1 + 2) with 10. try change (8 * Z.of_nat 1 + 3) with 11. try change (8 * Z.of_nat 2 + 2) with 18. try change (8 * Z.of_nat 2 + 3) with 19. try change (8 * Z.of_nat 3 + 2) with 26. try change (8 * Z.of_nat 3 + 3) with 27.
    try change (Z.of_nat 3) with 3. try change (Z.of_nat 11) with 11. try change (Z.of_nat 19) with 19. try change (Z.of_nat 27) with 27.
    try change (Z.of_nat 2) with 2. try change (Z.of_nat 10) with 10. try change (Z.of_nat 18) with 18. try change (Z.of_nat 26) with 26.
    set (u := Zmod.unsigned (hf14 x)).
    destruct (Z.testbit u 3), (Z.testbit u 11), (Z.testbit u 19), (Z.testbit u 27),
             (Z.testbit u 2), (Z.testbit u 10), (Z.testbit u 18), (Z.testbit u 26), (hf9 x);
      cbv beta iota; cbn [andb orb negb]; rewrite ?Z.leb_antisym; try reflexivity.
  Qed.

  Lemma ev_memFault x (pc a i: Word.word 32) :
    evalExpr (rv32MemFault nwidth type x pc a i)
    = orb (evalExpr (rv32FetchBad nwidth type x pc)) (evalExpr (rv32MemFaultD nwidth type x a i)).
  Proof. reflexivity. Qed.

  (** Les enveloppes [rv32Priv*F] de la faute de fetch (C4b) : sans faute elles valent les enveloppes
      d'interruption [rv32Priv*I] ; avec faute, la faute prend la place de l'instruction. *)
  Lemma ev_privIsF x3 b v1 v2 pc inst :
    evalExpr (rv32PrivIsF nwidth type x3 b v1 v2 pc inst)
    = orb (evalExpr (rv32FetchBad nwidth type x3 pc)) (evalExpr (rv32PrivIsI nwidth type x3 b v1 v2 pc inst)).
  Proof. reflexivity. Qed.

  Lemma ev_privIsF_ok x3 b v1 v2 pc inst :
    evalExpr (rv32FetchBad nwidth type x3 pc) = false ->
    evalExpr (rv32PrivIsF nwidth type x3 b v1 v2 pc inst) = evalExpr (rv32PrivIsI nwidth type x3 b v1 v2 pc inst).
  Proof. intros H. rewrite ev_privIsF, H. reflexivity. Qed.

  Lemma ev_privIsF_T x3 b v1 v2 pc inst :
    evalExpr (rv32FetchBad nwidth type x3 pc) = true ->
    evalExpr (rv32PrivIsF nwidth type x3 b v1 v2 pc inst) = true.
  Proof. intros H. rewrite ev_privIsF, H. reflexivity. Qed.

  Lemma ev_privValF_ok x3 b v1 v2 rdOld pc inst :
    evalExpr (rv32FetchBad nwidth type x3 pc) = false ->
    evalExpr (rv32PrivValF nwidth type x3 b v1 v2 rdOld pc inst)
    = evalExpr (rv32PrivValI nwidth type x3 b v1 v2 rdOld pc inst).
  Proof. intros H. cbv [rv32PrivValF]. cbn [evalExpr]. rewrite H. reflexivity. Qed.

  Lemma ev_privValF_T x3 b v1 v2 rdOld pc inst :
    evalExpr (rv32FetchBad nwidth type x3 pc) = true ->
    evalExpr (rv32PrivValF nwidth type x3 b v1 v2 rdOld pc inst) = rdOld.
  Proof. intros H. cbv [rv32PrivValF]. cbn [evalExpr]. rewrite H. reflexivity. Qed.

  Lemma ev_privNpcF_ok x3 b v1 v2 pc inst :
    evalExpr (rv32FetchBad nwidth type x3 pc) = false ->
    evalExpr (rv32PrivNpcF nwidth type x3 b v1 v2 pc inst) = evalExpr (rv32PrivNpcI nwidth type x3 b v1 v2 pc inst).
  Proof. intros H. cbv [rv32PrivNpcF]. cbn [evalExpr]. rewrite H. reflexivity. Qed.

  Lemma ev_privNpcF_T x3 b v1 v2 pc inst :
    evalExpr (rv32FetchBad nwidth type x3 pc) = true ->
    evalExpr (rv32PrivNpcF nwidth type x3 b v1 v2 pc inst) = evalExpr (rv32FaultNpc nwidth type x3).
  Proof. intros H. cbv [rv32PrivNpcF]. cbn [evalExpr]. rewrite H. reflexivity. Qed.

  Lemma ev_privNextF_ok x3 b v1 v2 pc inst :
    evalExpr (rv32FetchBad nwidth type x3 pc) = false ->
    evalExpr (rv32PrivNextF nwidth type x3 b v1 v2 pc inst) = evalExpr (rv32PrivNextI nwidth type x3 b v1 v2 pc inst).
  Proof. intros H. cbv [rv32PrivNextF]. cbn [evalExpr]. rewrite H. reflexivity. Qed.

  Lemma ev_privNextF_T x3 b v1 v2 pc inst :
    evalExpr (rv32FetchBad nwidth type x3 pc) = true ->
    evalExpr (rv32PrivNextF nwidth type x3 b v1 v2 pc inst) = evalExpr (rv32FaultNext nwidth type x3 pc pc inst).
  Proof. intros H. cbv [rv32PrivNextF]. cbn [evalExpr]. rewrite H. reflexivity. Qed.

  Definition priv_quiet (km: RegsT) : Prop :=
    exists x, FMap.M.find "priv"%string km = Some (existT _ (SyntaxKind rv32PrivK) x) /\
              (forall b, m_irq x b = false) /\ pmp_off x.

  (** Version faible, pour les lemmes de pas : [m_irq] est faux pour le bit [b] que porte réellement
      le registre [mtip] (A3.2). *)
  (** Opaque pour l'automatisation de [kinvert]/[kinv_simpl], qui instancierait sinon le [forall b]. *)
  Definition quiet_prop (km: RegsT) (x: fullType type (SyntaxKind rv32PrivK)) : Prop :=
    forall b, FMap.M.find "mtip"%string km = Some (existT _ (SyntaxKind Bool) b) -> m_irq x b = false.
  Arguments quiet_prop : simpl never.
End IR.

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

  (** A4.2 : la garde Kami « opNm » exclut les chargements et rangements. *)
  Lemma optype_nonmem {n} (e: Word.word 32) (opLd opSt opNm c: Word.word n) :
    (if weq opLd c then true else false) = false ->
    (if weq opSt c then true else false) = false ->
    (if weq (if (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_LOAD then true else false)
             then opLd
             else if (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_STORE then true else false)
                  then opSt else opNm) c then true else false) = true ->
    forall i, decode RV32IM (Zmod.unsigned e) = IInstruction i -> nonmem i.
  Proof.
    intros Hl Hs H i Hd.
    destruct (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_LOAD then true else false) eqn:E1;
      [rewrite Hl in H; discriminate H |].
    destruct (if weq (evalUniBit (Trunc 7 25) e) $Kami.Ex.IsaRv32.opcode_STORE then true else false) eqn:E2;
      [rewrite Hs in H; discriminate H |].
    pose proof (eq_trans (eq_sym (isEq_Bit_eqb 7 _ _)) E1) as F1.
    pose proof (eq_trans (eq_sym (isEq_Bit_eqb 7 _ _)) E2) as F2.
    apply Z.eqb_neq in F1. apply Z.eqb_neq in F2.
    rewrite opcode_unsigned in F1, F2. rewrite k_opld in F1. rewrite k_opst in F2.
    destruct i; cbn [nonmem]; try exact I; exfalso;
      match type of Hd with
      | _ = IInstruction ?ii =>
          assert (Hn: ~ nonmem ii) by (cbn; exact (fun x => x));
          destruct (decode_mem_inv _ _ Hn Hd) as [Hop | Hop]; Lia.lia
      end.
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
    pmp_fetchR (of_hw h) md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    m_isP (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = false ->
    jump_ok (decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)))
            m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc) ->
    (* A4.2 : ni chargement ni rangement (leur accès aux données passe par la PMP) *)
    (forall i, decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction i -> nonmem i) ->
    mcomp_sat_priv (run1 RV32IM : M unit) (sP m mc (of_hw h) md) (fun _ => post) post ->
    free.interp interp_action (run1 RV32IM : M unit) (riscv.Platform.MetricRiscvMachine.mkMetricRiscvMachine m mc)
                (fun r b' => post (mkMPrivMachine b' (of_hw h) md)).
  Proof.
    intros Hok Hf Hl Hnp Hjok Hnm H.
    pose proof (run1_isXAddr4 RV32IM _ _ _ _ _ _ Hf H) as Hx.
    destruct (nonpriv_cases _ Hnp) as [[i Hd] | [[mm Hd] | [Hd Hw0]]].
    - destruct (nj_or_j i) as [Hnj | Hj].
      + exact (run1_transfer RV32IM m mc _ md z _ _ _ (NAP_tail_I i Hnj (Hnm i Hd)) Hl Hd Hf H).
      + rewrite Hd in Hjok.
        refine (run1_transfer_safe RV32IM m mc _ md z _ _ _ (ND_tail_jump _ Hj) _ Hl Hd Hf H).
        assert (Hj2: jump_ok (IInstruction i)
                  (RiscvMachine.getRegs (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr (RiscvMachine.getPc m))) m))
                  (RiscvMachine.getPc (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr (RiscvMachine.getPc m))) m))).
        { clear -Hjok. destruct m as [regs pc npc mem xa log tr]. cbn in Hjok |- *. exact Hjok. }
        exact (Safe_tail_jump _ (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr (RiscvMachine.getPc m))) m) (MetricLogging.addMetricLoads 1 mc) Hj Hj2).
    - exact (run1_transfer RV32IM m mc _ md z _ _ _ (NAP_tail_M mm) Hl Hd Hf H).
    - exfalso.
      assert (Hr: 0 <= Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) < 2 ^ width).
      { pose proof (Zmod.unsigned_range (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) as [R | [R | R]]; [| lia | lia].
        change (2 ^ width) with 4294967296. change (2 ^ (8 * Z.of_nat 4)) with 4294967296 in R. exact R. }
      destruct (run1_priv (Hw := eq_refl) RV32IM m mc h md z (InvalidInstruction (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) post Hok Hr Hf Hx Hl Hd H) as (out & le & Hp & _).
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
    destruct Hok as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 & O19 & O20).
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
              | (* isa-conf2 : wfi, trap seulement en mode S avec TW = 1 *)
                (match type of H with context [if andb ?a ?b then _ else _] => destruct (andb a b) end;
                 injection H as <-; first [apply Ht | exact I])
              | idtac ].
      destruct (PrivMode_ltb md Machine); [injection H as <-; apply Ht |].
      injection H as <-. exact Hm.
    - destruct (memop j); [discriminate H |]. injection H as <-. apply Ht2.
  Qed.
End OutFacts.

Section OutIrq.
  Context {Mem: map.map (bits 32) byte} {Registers: map.map Register (bits 32)} {mmio_spec: MMIOSpec}.
  Lemma ok_out_irq h md pc (regs: Registers) :
    @hw_ok 32 h -> ok_out (irq_out h md pc regs).
  Proof.
    intros (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & O9 & O10 & O11 & O12 & O13 & O14 & O15 & O16 & O17 & O18 & O19 & O20).
    cbv [u32] in O2. change (2 ^ width) with 4294967296 in O2. change (2 ^ 32) with 4294967296 in O2.
    cbv [ok_out irq_out trap_out_i o_npc trap_target].
    rewrite (regToZ_ZToReg_small).
    - apply Z.mod_mul. lia.
    - change (2 ^ width) with 4294967296.
      rewrite Z.shiftl_div_pow2 by lia. change (2 ^ - -2) with 4.
      pose proof (Z.mul_div_le (h_mtvec h) 4 ltac:(lia)).
      pose proof (Z.div_pos (h_mtvec h) 4 ltac:(lia) ltac:(lia)).
      lia.
  Qed.
End OutIrq.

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
    | CSRInstruction Wfi | CSRInstruction (Sfence_vma _ _) | CSRInstruction Uret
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
    destruct HP as [[[[[HP | HP] | HP] | [HP | HP]] | HP] | [HP | [HP | HP]]].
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
    - pose proof (isSys_word _ _ Hw HP) as E. change (115 + 261 * 1048576) with 273678451 in E. rewrite E.
      rewrite decode_wfi. exact I.
    - rewrite (decode_sfence _ HP). exact I.
    - pose proof (isSys_word _ _ Hw HP) as E. change (115 + 2 * 1048576) with 2097267 in E. rewrite E.
      rewrite decode_uret. exact I.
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
