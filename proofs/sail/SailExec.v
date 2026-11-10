(** * Exécution des instructions du modèle Sail dans l'interprète [run]

    Pour chaque famille (registre-registre [RTYPE], registre-immédiat [ITYPE], décalages immédiats [SHIFTIOP],
    [UTYPE], multiplications et divisions), [run (execute_X ...) st] est calculé : l'instruction réussit
    ([RETIRE_SUCCESS]) et écrit le registre destination avec une fonction pure des registres sources (et du
    pc pour [AUIPC]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs.
Import Defs.
Local Open Scope Z_scope.

(** Indice du registre. *)
Definition ridx (r: regidx) : Z := match r with Regidx i => uint i end.

Lemma ridx_range (r: regidx) : 0 <= ridx r < 32.
Proof.
  destruct r as [i]. unfold ridx. pose proof (uint_range i) as H. cbn in H. specialize (H ltac:(lia)). lia.
Qed.

Lemma rX_bits_run (r: regidx) st : run (rX_bits r) st = Some (sget st (ridx r), st).
Proof. pose proof (ridx_range r). destruct r as [i]. cbn [rX_bits]. apply rX_run. exact H. Qed.

Lemma wX_bits_run (r: regidx) v st : run (wX_bits r v) st = Some (tt, sset st (ridx r) v).
Proof. pose proof (ridx_range r). destruct r as [i]. cbn [wX_bits]. apply wX_run. exact H. Qed.

(** Registre-registre. *)
Definition sail_rop (op: rop) (a b: mword 32) : mword 32 :=
  match op with
  | ADD => add_vec a b
  | SLT => zero_extend' 32 (bool_to_bit (zopz0zI_s a b))
  | SLTU => zero_extend' 32 (bool_to_bit (zopz0zI_u a b))
  | AND => and_vec a b
  | OR => or_vec a b
  | XOR => xor_vec a b
  | SLL => riscv_extras.shift_bits_left a (subrange_vec_dec b (log2_xlen - 1) 0)
  | SRL => riscv_extras.shift_bits_right a (subrange_vec_dec b (log2_xlen - 1) 0)
  | SUB => sub_vec a b
  | SRA => shift_bits_right_arith a (subrange_vec_dec b (log2_xlen - 1) 0)
  end.

Ltac runsimp :=
  repeat (first [ rewrite run_bind0 | rewrite run_bind | rewrite rX_bits_run | rewrite wX_bits_run | rewrite run_ret
                | cbv beta iota ]).

Lemma run_RTYPE rs2 rs1 rd op st :
  run (execute_RTYPE rs2 rs1 rd op) st =
  Some (RETIRE_SUCCESS, sset st (ridx rd) (sail_rop op (sget st (ridx rs1)) (sget st (ridx rs2)))).
Proof. destruct op; unfold execute_RTYPE; cbn [sail_rop]; runsimp; reflexivity. Qed.

(** Registre-immédiat. *)
Definition sail_iop (op: iop) (a: mword 32) (imm: mword 12) : mword 32 :=
  let immext : xlenbits := sign_extend' 32 imm in
  match op with
  | ADDI => add_vec a immext
  | SLTI => zero_extend' 32 (bool_to_bit (zopz0zI_s a immext))
  | SLTIU => zero_extend' 32 (bool_to_bit (zopz0zI_u a immext))
  | ANDI => and_vec a immext
  | ORI => or_vec a immext
  | XORI => xor_vec a immext
  end.

Lemma run_ITYPE imm rs1 rd op st :
  run (execute_ITYPE imm rs1 rd op) st =
  Some (RETIRE_SUCCESS, sset st (ridx rd) (sail_iop op (sget st (ridx rs1)) imm)).
Proof. destruct op; unfold execute_ITYPE; cbn [sail_iop]; runsimp; reflexivity. Qed.

(** Décalages par immédiat. *)
Definition sail_sop (op: sop) (a: mword 32) (shamt: mword 6) : mword 32 :=
  let shamt := subrange_vec_dec shamt (log2_xlen - 1) 0 in
  match op with
  | SLLI => riscv_extras.shift_bits_left a shamt
  | SRLI => riscv_extras.shift_bits_right a shamt
  | SRAI => shift_bits_right_arith a shamt
  end.

Lemma run_SHIFTIOP shamt rs1 rd op st :
  run (execute_SHIFTIOP shamt rs1 rd op) st =
  Some (RETIRE_SUCCESS, sset st (ridx rd) (sail_sop op (sget st (ridx rs1)) shamt)).
Proof. destruct op; unfold execute_SHIFTIOP; cbn [sail_sop]; runsimp; reflexivity. Qed.

(** LUI et AUIPC (lit PC). *)
Lemma run_get_arch_pc st : run (get_arch_pc tt) st = Some (st PC, st).
Proof. reflexivity. Qed.

Definition sail_uop (op: uop) (pc: mword 32) (imm: mword 20) : mword 32 :=
  let off : xlenbits := sign_extend' 32 (concat_vec imm (Ox"000")) in
  match op with LUI => off | AUIPC => add_vec pc off end.

Lemma run_UTYPE imm rd op st :
  run (execute_UTYPE imm rd op) st = Some (RETIRE_SUCCESS, sset st (ridx rd) (sail_uop op (st PC) imm)).
Proof. destruct op; unfold execute_UTYPE; cbn [sail_uop]; runsimp; try rewrite run_get_arch_pc; runsimp; reflexivity. Qed.

(** Multiplications. *)
Definition sail_mul (mo: mul_op) (a b: mword 32) : mword 32 :=
  mult_to_bits_half 32 (mul_op_signed_rs1 mo) (mul_op_signed_rs2 mo) a b (mul_op_result_part mo).

Lemma run_MUL rs2 rs1 rd mo st :
  run (execute_MUL rs2 rs1 rd mo) st =
  Some (RETIRE_SUCCESS, sset st (ridx rd) (sail_mul mo (sget st (ridx rs1)) (sget st (ridx rs2)))).
Proof. unfold execute_MUL, sail_mul; runsimp; reflexivity. Qed.

(** Divisions et restes. *)
Definition sail_div (is_unsigned: bool) (a b: mword 32) : mword 32 :=
  let rs1_int := if is_unsigned then uint a else sint a in
  let rs2_int := if is_unsigned then uint b else sint b in
  let quotient := if Z.eqb rs2_int 0 then Z.opp 1 else riscv_extras.tdiv_int rs1_int rs2_int in
  let quotient :=
    if andb (negb is_unsigned) (Z.geb quotient (pow2 (xlen - 1))) then Z.opp (pow2 (xlen - 1)) else quotient in
  to_bits_truncate 32 quotient.

Lemma run_DIV rs2 rs1 rd u st :
  run (execute_DIV rs2 rs1 rd u) st =
  Some (RETIRE_SUCCESS, sset st (ridx rd) (sail_div u (sget st (ridx rs1)) (sget st (ridx rs2)))).
Proof. unfold execute_DIV, sail_div; runsimp; reflexivity. Qed.

Definition sail_rem (is_unsigned: bool) (a b: mword 32) : mword 32 :=
  let rs1_int := if is_unsigned then uint a else sint a in
  let rs2_int := if is_unsigned then uint b else sint b in
  let remainder := if Z.eqb rs2_int 0 then rs1_int else riscv_extras.tmod_int rs1_int rs2_int in
  to_bits_truncate 32 remainder.

Lemma run_REM rs2 rs1 rd u st :
  run (execute_REM rs2 rs1 rd u) st =
  Some (RETIRE_SUCCESS, sset st (ridx rd) (sail_rem u (sget st (ridx rs1)) (sget st (ridx rs2)))).
Proof. unfold execute_REM, sail_rem; runsimp; reflexivity. Qed.

(** Le répartiteur [execute] du modèle envoie chaque constructeur sur sa clause. *)
Lemma execute_RTYPE_dispatch rs2 rs1 rd op : execute (RTYPE (rs2, rs1, rd, op)) = execute_RTYPE rs2 rs1 rd op.
Proof. reflexivity. Qed.
Lemma execute_ITYPE_dispatch imm rs1 rd op : execute (ITYPE (imm, rs1, rd, op)) = execute_ITYPE imm rs1 rd op.
Proof. reflexivity. Qed.
Lemma execute_SHIFTIOP_dispatch sh rs1 rd op : execute (SHIFTIOP (sh, rs1, rd, op)) = execute_SHIFTIOP sh rs1 rd op.
Proof. reflexivity. Qed.
Lemma execute_UTYPE_dispatch imm rd op : execute (UTYPE (imm, rd, op)) = execute_UTYPE imm rd op.
Proof. reflexivity. Qed.
Lemma execute_MUL_dispatch rs2 rs1 rd mo : execute (MUL (rs2, rs1, rd, mo)) = execute_MUL rs2 rs1 rd mo.
Proof. reflexivity. Qed.
Lemma execute_DIV_dispatch rs2 rs1 rd u : execute (DIV (rs2, rs1, rd, u)) = execute_DIV rs2 rs1 rd u.
Proof. reflexivity. Qed.
Lemma execute_REM_dispatch rs2 rs1 rd u : execute (REM (rs2, rs1, rd, u)) = execute_REM rs2 rs1 rd u.
Proof. reflexivity. Qed.
