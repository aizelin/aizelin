(** * Instructions légales : le décodeur de riscv-coq face à un prédicat de champs.

    J3b/A2.3.  Le matériel doit lever une exception d'instruction illégale (cause 2, [mtval] =
    [ill_tval] du mot, plus bas) exactement quand [decode RV32IM] rend [InvalidInstruction].  Ce fichier ne dépend que de
    riscv-coq : il définit [m_valid], un prédicat booléen sur les champs du mot (le matériel en
    calcule une copie conforme), et démontre
    [decode RV32IM w = InvalidInstruction w <-> m_valid w = false].

    Les champs sont ceux que [decode] lui-même lit (mêmes [bitSlice]) : la preuve n'a donc besoin
    d'aucune relation arithmétique entre champs, seulement d'une énumération des constantes
    auxquelles chaque champ est comparé. *)

From Coq Require Import ZArith List.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import coqutil.Z.ZLib.

Local Open Scope Z_scope.

(** Les mots dont l'opcode est LOAD, STORE ou BRANCH sont laissés au matériel tel quel (il les
    exécute comme [lw]/[sw]/saut non pris) ; la plateforme privilégiée refuse les traps qu'ils
    lèveraient (voir [PrivPlatform.v], [memlike]). *)

Definition m_f3ld (f3: Z) : bool :=
  orb (orb (orb (Z.eqb f3 0) (Z.eqb f3 1)) (orb (Z.eqb f3 2) (Z.eqb f3 4))) (Z.eqb f3 5).

Definition m_f3st (f3: Z) : bool := orb (orb (Z.eqb f3 0) (Z.eqb f3 1)) (Z.eqb f3 2).

Definition m_f3br (f3: Z) : bool := negb (orb (Z.eqb f3 2) (Z.eqb f3 3)).

(** OP_IMM : les shifts demandent [funct6] et le bit 25 de [shamt] adéquats. *)
Definition m_opimm (f3 f6 b25: Z) : bool :=
  orb (andb (negb (Z.eqb f3 1)) (negb (Z.eqb f3 5)))
      (orb (andb (Z.eqb f3 1) (andb (Z.eqb f6 0) (Z.eqb b25 0)))
           (andb (Z.eqb f3 5) (andb (orb (Z.eqb f6 0) (Z.eqb f6 16)) (Z.eqb b25 0)))).

(** OP (RV32I et M). *)
Definition m_op (f3 f7: Z) : bool :=
  orb (orb (Z.eqb f7 0) (Z.eqb f7 1)) (andb (Z.eqb f7 32) (orb (Z.eqb f3 0) (Z.eqb f3 5))).

(** MISC_MEM : fence et fence.i.  Leurs champs rd, rs1, fm et l'immédiat sont réservés et à ignorer (ISA ;
    patches/riscv-coq/0003 et kami/0014, isa-conf) : seul funct3 compte. *)
Definition m_misc (f3 rd rs1 msb4 f12: Z) : bool := orb (Z.eqb f3 0) (Z.eqb f3 1).

(** SYSTEM : Zicsr (funct3 sauf 0 et 4), puis sfence.vma, ecall, ebreak, uret, sret, mret, wfi. *)
Definition m_sysf0 (rd rs1 f7 f12: Z) : bool :=
  andb (Z.eqb rd 0)
       (orb (Z.eqb f7 9)
            (andb (Z.eqb rs1 0)
                  (orb (orb (orb (Z.eqb f12 0) (Z.eqb f12 1)) (orb (Z.eqb f12 2) (Z.eqb f12 258)))
                       (orb (Z.eqb f12 770) (Z.eqb f12 261))))).

Definition m_sys (f3 rd rs1 f7 f12: Z) : bool :=
  orb (andb (negb (Z.eqb f3 0)) (negb (Z.eqb f3 4))) (andb (Z.eqb f3 0) (m_sysf0 rd rs1 f7 f12)).

Definition m_valid (w: Z) : bool :=
  let opc := bitSlice w 0 7 in
  let f3 := bitSlice w 12 15 in
  let f7 := bitSlice w 25 32 in
  let f6 := bitSlice w 26 32 in
  let b25 := bitSlice w 25 26 in
  let msb4 := bitSlice w 28 32 in
  let rd := bitSlice w 7 12 in
  let rs1 := bitSlice w 15 20 in
  let f12 := bitSlice w 20 32 in
  orb (orb (orb (andb (Z.eqb opc 3) (m_f3ld f3)) (andb (Z.eqb opc 35) (m_f3st f3)))
           (orb (andb (Z.eqb opc 99) (m_f3br f3)) (Z.eqb opc 55)))
      (orb (orb (orb (Z.eqb opc 23) (Z.eqb opc 111)) (andb (Z.eqb opc 103) (Z.eqb f3 0)))
           (orb (orb (andb (Z.eqb opc 19) (m_opimm f3 f6 b25)) (andb (Z.eqb opc 51) (m_op f3 f7)))
                (orb (andb (Z.eqb opc 15) (m_misc f3 rd rs1 msb4 f12))
                     (andb (Z.eqb opc 115) (m_sys f3 rd rs1 f7 f12))))).

Ltac sp :=
  match goal with
  | |- context [Z.eqb (bitSlice ?w ?a ?b) ?k] =>
      let E := fresh "E" in
      destruct (Z.eqb (bitSlice w a b) k) eqn:E;
      [ apply Z.eqb_eq in E; try rewrite E | ]
  end.

Ltac inline_consts :=
  cbv delta [opcode_LOAD opcode_LOAD_FP opcode_MISC_MEM opcode_OP_IMM opcode_AUIPC opcode_OP_IMM_32 opcode_STORE opcode_STORE_FP opcode_AMO opcode_OP opcode_LUI opcode_OP_32 opcode_MADD opcode_MSUB opcode_NMSUB opcode_NMADD opcode_OP_FP opcode_BRANCH opcode_JALR opcode_JAL opcode_SYSTEM funct3_LB funct3_LH funct3_LW funct3_LD funct3_LBU funct3_LHU funct3_LWU funct3_FENCE funct3_FENCE_I funct3_ADDI funct3_SLLI funct3_SLTI funct3_SLTIU funct3_XORI funct3_SRLI funct3_SRAI funct3_ORI funct3_ANDI funct6_SLLI funct6_SRLI funct6_SRAI funct3_ADDIW funct3_SLLIW funct7_SLLIW funct3_SRLIW funct7_SRLIW funct3_SRAIW funct7_SRAIW funct3_SB funct3_SH funct3_SW funct3_SD funct3_ADD funct7_ADD funct3_SUB funct7_SUB funct3_SLL funct7_SLL funct3_SLT funct7_SLT funct3_SLTU funct7_SLTU funct3_XOR funct7_XOR funct3_SRL funct7_SRL funct3_SRA funct7_SRA funct3_OR funct7_OR funct3_AND funct7_AND funct3_MUL funct7_MUL funct3_MULH funct7_MULH funct3_MULHSU funct7_MULHSU funct3_MULHU funct7_MULHU funct3_DIV funct7_DIV funct3_DIVU funct7_DIVU funct3_REM funct7_REM funct3_REMU funct7_REMU funct3_ADDW funct7_ADDW funct3_SUBW funct7_SUBW funct3_SLLW funct7_SLLW funct3_SRLW funct7_SRLW funct3_SRAW funct7_SRAW funct3_MULW funct7_MULW funct3_DIVW funct7_DIVW funct3_DIVUW funct7_DIVUW funct3_REMW funct7_REMW funct3_REMUW funct7_REMUW funct3_BEQ funct3_BNE funct3_BLT funct3_BGE funct3_BLTU funct3_BGEU funct3_JALR funct3_PRIV funct12_ECALL funct12_EBREAK funct12_URET funct12_SRET funct12_MRET funct12_WFI funct7_SFENCE_VMA funct3_CSRRW funct3_CSRRS funct3_CSRRC funct3_CSRRWI funct3_CSRRSI funct3_CSRRCI funct3_AMOW funct3_AMOD funct5_LR funct5_SC funct5_AMOSWAP funct5_AMOADD funct5_AMOXOR funct5_AMOAND funct5_AMOOR funct5_AMOMIN funct5_AMOMAX funct5_AMOMINU funct5_AMOMAXU funct3_FLW funct3_FSW funct7_FADD_S funct7_FSUB_S funct7_FMUL_S funct7_FDIV_S funct7_FSQRT_S funct7_FSGNJ_S funct7_FMIN_S funct7_FCVT_W_S funct7_FMV_X_W funct7_FEQ_S funct7_FCLASS_S funct7_FCVT_S_W funct7_FMV_W_X funct3_FSGNJ_S funct3_FSGNJN_S funct3_FSGNJX_S funct3_FMIN_S funct3_FMAX_S funct3_FMV_X_W funct3_FEQ_S funct3_FLT_S funct3_FLE_S funct3_FCLASS_S rs2_FCVT_W_S rs2_FCVT_WU_S rs2_FCVT_L_S rs2_FCVT_LU_S funct2_FMADD_S].

Lemma dec_inv_iff w :
  (decode RV32IM w = InvalidInstruction w <-> m_valid w = false).
Proof.
  assert (Hr3: 0 <= bitSlice w 12 15 < 8).
  { rewrite bitSlice_alt by lia. change (2 ^ (15 - 12)) with 8.
    split; apply Z.mod_pos_bound; lia. }
  unfold m_valid, m_f3ld, m_f3st, m_f3br, m_opimm, m_op, m_misc, m_sys, m_sysf0.
  cbv beta iota zeta delta [decode].
  inline_consts.
  cbn -[bitSlice].
  repeat (sp; cbn -[bitSlice]).
  all: first [ (split; intros H; discriminate H) | (split; intros _; reflexivity)
             | (exfalso; repeat match goal with H: (_ =? _) = false |- _ => apply Z.eqb_neq in H end; lia) ].
Qed.

(** Les mots d'opcode LOAD, STORE ou BRANCH : laissés au matériel tel quel. *)
Definition memop (w: Z) : bool :=
  orb (orb (Z.eqb (bitSlice w 0 7) 3) (Z.eqb (bitSlice w 0 7) 35)) (Z.eqb (bitSlice w 0 7) 99).

(** « Légal » pour le matériel : valide, ou d'opcode LOAD/STORE/BRANCH (sans regarder [funct3]).
    Le matériel calcule une copie conforme de cette expression ; son contraire est l'instruction
    illégale qui lève un trap de cause 2. *)
Definition m_legal (w: Z) : bool :=
  let opc := bitSlice w 0 7 in
  let f3 := bitSlice w 12 15 in
  let f7 := bitSlice w 25 32 in
  let f6 := bitSlice w 26 32 in
  let b25 := bitSlice w 25 26 in
  let msb4 := bitSlice w 28 32 in
  let rd := bitSlice w 7 12 in
  let rs1 := bitSlice w 15 20 in
  let f12 := bitSlice w 20 32 in
  orb (orb (orb (Z.eqb opc 3) (Z.eqb opc 35)) (orb (Z.eqb opc 99) (Z.eqb opc 55)))
      (orb (orb (orb (Z.eqb opc 23) (Z.eqb opc 111)) (andb (Z.eqb opc 103) (Z.eqb f3 0)))
           (orb (orb (andb (Z.eqb opc 19) (m_opimm f3 f6 b25)) (andb (Z.eqb opc 51) (m_op f3 f7)))
                (orb (andb (Z.eqb opc 15) (m_misc f3 rd rs1 msb4 f12))
                     (andb (Z.eqb opc 115) (m_sys f3 rd rs1 f7 f12))))).

Definition m_ill (w: Z) : bool := negb (m_legal w).

Lemma legal_valid_memop w :
  (m_valid w = true -> m_legal w = true) /\ (m_legal w = true -> orb (m_valid w) (memop w) = true).
Proof.
  assert (Hr3: 0 <= bitSlice w 12 15 < 8).
  { rewrite bitSlice_alt by lia. change (2 ^ (15 - 12)) with 8.
    split; apply Z.mod_pos_bound; lia. }
  unfold m_valid, m_legal, memop, m_f3ld, m_f3st, m_f3br, m_opimm, m_op, m_misc, m_sys, m_sysf0.
  repeat (sp; cbn -[bitSlice]).
  all: first [ (exfalso; repeat match goal with H: (_ =? _) = false |- _ => apply Z.eqb_neq in H end; lia)
             | (split; intros H; first [reflexivity | discriminate H]) ].
Qed.

(** Complétude : un mot que le matériel juge légal et qui n'est pas de la famille mémoire se
    décode en une vraie instruction. *)
Theorem legal_sound w :
  m_legal w = false -> decode RV32IM w = InvalidInstruction w.
Proof.
  intros H. apply (proj2 (dec_inv_iff w)).
  destruct (legal_valid_memop w) as [H1 _].
  destruct (m_valid w) eqn:E; [| reflexivity].
  rewrite (H1 eq_refl) in H. discriminate H.
Qed.

Theorem legal_complete w :
  decode RV32IM w = InvalidInstruction w -> m_legal w = false \/ memop w = true.
Proof.
  intros H. apply (proj1 (dec_inv_iff w)) in H.
  destruct (m_legal w) eqn:E; [| left; reflexivity].
  right. destruct (legal_valid_memop w) as [_ H2].
  specialize (H2 E). rewrite H in H2. exact H2.
Qed.

(** Un mot jugé illégal n'a ni l'opcode d'un saut valide (JAL, JALR à [funct3] nul), ni LOAD, STORE,
    BRANCH. *)
Lemma ill_not_jump w : m_ill w = true ->
  Z.eqb (bitSlice w 0 7) 111 = false /\
  andb (Z.eqb (bitSlice w 0 7) 103) (Z.eqb (bitSlice w 12 15) 0) = false /\
  Z.eqb (bitSlice w 0 7) 99 = false /\ Z.eqb (bitSlice w 0 7) 3 = false /\ Z.eqb (bitSlice w 0 7) 35 = false.
Proof.
  intros H. unfold m_ill, m_legal in H. cbv zeta in H. apply Bool.negb_true_iff in H.
  repeat rewrite Bool.orb_false_iff in H.
  destruct H as [[[H3 H35] [H99 H55]] [[[H23 H111] H103] _]].
  auto.
Qed.

(** [mtval] d'une instruction illégale (isa-conf) : l'instruction fautive dans sa longueur, le mot si ses deux bits
    bas valent 11, sinon ses 16 bits bas (une instruction de 16 bits par son codage) ; comme [Execute.execute] de
    riscv-coq (patches/riscv-coq/0003) et [rv32IllTval] du matériel (patches/kami/0014). *)
Definition ill_tval (i: Z) : Z := if Z.eqb (Z.land i 3) 3 then i else Z.land i 65535.

Lemma ill_tval_range (i: Z) (n: Z) : 16 <= n -> 0 <= i < 2 ^ n -> 0 <= ill_tval i < 2 ^ n.
Proof.
  intros Hn Hi. unfold ill_tval. destruct (Z.eqb (Z.land i 3) 3); [exact Hi |].
  change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound i (2 ^ 16) ltac:(lia)) as B.
  assert (P: 2 ^ 16 <= 2 ^ n) by (apply Z.pow_le_mono_r; lia).
  lia.
Qed.

(** Les 7 bits bas (l'opcode) sont communs au mot et à ses 16 bits bas. *)
Lemma memop_ill_tval (i: Z) : memop (ill_tval i) = memop i.
Proof.
  unfold ill_tval. destruct (Z.eqb (Z.land i 3) 3); [reflexivity |].
  assert (E: bitSlice (Z.land i 65535) 0 7 = bitSlice i 0 7).
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
    rewrite !bitSlice_alt by lia. change (2 ^ 0) with 1. rewrite !Z.div_1_r.
    change (2 ^ (7 - 0)) with (2 ^ 7).
    rewrite <- (Z.mod_mod_divide i (2 ^ 16) (2 ^ 7)); [reflexivity |].
    exists (2 ^ 9). reflexivity. }
  unfold memop. rewrite E. reflexivity.
Qed.
