(** * Équivalence du modèle Sail RISC-V et de la spécification riscv-coq : calcul sur registres

    Pour chaque instruction de calcul de RV32IM sans accès mémoire ni CSR (registre-registre, registre-immédiat,
    décalages par immédiat, [LUI], [AUIPC], multiplications, divisions, restes), et pour tout état :

    - l'exécution du modèle Sail ([execute_X] de la sortie Rocq de sail-riscv 0.16, interprétée par [run]) réussit
      ([RETIRE_SUCCESS]) et ne touche que le registre destination ;
    - l'exécution de la spécification des théorèmes ([exec_free], conforme à [mcomp_sat_priv]) rend une issue
      normale et ne touche que le registre destination ;
    - les deux états finaux sont en relation ([rel] : mêmes valeurs dans x1..x31 et dans le pc).

    La relation entre une instruction de Sail et l'instruction correspondante de riscv-coq est donnée par les
    fonctions [spec_*] ci-dessous (mêmes registres, même immédiat vu comme entier signé).  Le décodage (mot de
    32 bits vers instruction) n'est pas couvert ici.

    Axiomes : aucun attendu. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith
  Aizelin.Sail.SailArithMD Aizelin.Sail.SailSpec.
Import Defs.
Local Open Scope Z_scope.

Definition regnum (r: register_bitvector_32) : Z :=
  match r with
  | x1 => 1 | x2 => 2 | x3 => 3 | x4 => 4 | x5 => 5 | x6 => 6 | x7 => 7 | x8 => 8 | x9 => 9 | x10 => 10
  | x11 => 11 | x12 => 12 | x13 => 13 | x14 => 14 | x15 => 15 | x16 => 16 | x17 => 17 | x18 => 18 | x19 => 19
  | x20 => 20 | x21 => 21 | x22 => 22 | x23 => 23 | x24 => 24 | x25 => 25 | x26 => 26 | x27 => 27 | x28 => 28
  | x29 => 29 | x30 => 30 | x31 => 31 | _ => 0
  end.

Lemma regnum_xreg i : 1 <= i < 32 -> regnum (xreg i) = i.
Proof. intros H. assert (H': 0 <= i < 32) by lia. cases32 i H'; try lia; reflexivity. Qed.


Section Equiv.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Lemma getRegs_withRegs r (m: RiscvMachine) : getRegs (RiscvMachine.withRegs r m) = r.
  Proof. destruct m; reflexivity. Qed.
  Lemma getPc_withRegs r (m: RiscvMachine) : getPc (RiscvMachine.withRegs r m) = getPc m.
  Proof. destruct m; reflexivity. Qed.
  Local Opaque RiscvMachine.withRegs.
  Local Notation sregs := (@sregs Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation sgetr := (@sgetr Mem Registers).
  Local Notation upd_regs := (@upd_regs Mem Registers).

  Definition rel (st: sstate) (s: MPrivMachine) : Prop :=
    (forall i, 1 <= i < 32 -> st (xreg i) = to_mw (sgetr s i)) /\ st PC = to_mw (spc s).

  Lemma sget_rel st s : rel st s -> forall n, 0 <= n < 32 -> sget st n = to_mw (sgetr s n).
  Proof.
    intros [Hr _] n Hn. unfold sget. destruct (Z.eqb_spec n 0) as [->|Hn0].
    - apply mw_ext. rewrite uint_to_mw. unfold MinimalMMIO.getReg. cbn. rewrite uint_bv. reflexivity.
    - apply Hr. lia.
  Qed.

  Lemma getReg_setReg rd v (regs: Registers) i : 1 <= rd < 32 -> 1 <= i < 32 ->
    MinimalMMIO.getReg (MinimalMMIO.setReg rd v regs) i = if Z.eqb i rd then v else MinimalMMIO.getReg regs i.
  Proof.
    intros Hrd Hi. unfold MinimalMMIO.getReg, MinimalMMIO.setReg.
    assert (E1: ((0 <? rd) && (rd <? 32))%bool = true) by (rewrite Bool.andb_true_iff, !Z.ltb_lt; lia).
    assert (E2: ((0 <? i) && (i <? 32))%bool = true) by (rewrite Bool.andb_true_iff, !Z.ltb_lt; lia).
    rewrite E1, E2. destruct (Z.eqb_spec i rd) as [->|Hne].
    - rewrite map.get_put_same. reflexivity.
    - rewrite map.get_put_diff by lia. reflexivity.
  Qed.

  Lemma rel_upd st s rd (w: mword 32) (v: W) : rel st s -> 0 <= rd < 32 -> w = to_mw v ->
    rel (sset st rd w) (upd_regs s rd v).
  Proof.
    intros [Hr Hp] Hrd ->. unfold rel. unfold sgetr, upd_regs, sregs, spc in *. cbn in *. rewrite ?getRegs_withRegs, ?getPc_withRegs in *. split.
    - intros i Hi. unfold sset. destruct (Z.eqb_spec rd 0) as [->|Hrd0].
      + unfold MinimalMMIO.setReg. cbn. apply Hr. exact Hi.
      + rewrite getReg_setReg by lia.
        destruct (Z.eqb_spec i rd) as [->|Hne].
        * exact (supd_same st (R_bitvector_32 (xreg rd)) (to_mw v)).
        * rewrite supd_other; [apply Hr; exact Hi|].
          intros E. injection E as E. apply Hne. rewrite <- (regnum_xreg i Hi), <- (regnum_xreg rd ltac:(lia)). rewrite E. reflexivity.
    - unfold sset. destruct (Z.eqb_spec rd 0) as [->|Hrd0].
      + exact Hp.
      + rewrite supd_other; [exact Hp|].
        intros E. injection E as E. pose proof (regnum_xreg rd ltac:(lia)) as R. rewrite E in R. cbn in R. lia.
  Qed.

  Local Notation EXF i s := (exec_free (Execute.execute i) s).

  (** ** Registre-registre *)
  Definition spec_rtype (op: rop) (rd rs1 rs2: Z) : Instruction :=
    IInstruction match op with
      | ADD => Add rd rs1 rs2 | SUB => Sub rd rs1 rs2 | SLL => Sll rd rs1 rs2 | SLT => Slt rd rs1 rs2
      | SLTU => Sltu rd rs1 rs2 | XOR => Xor rd rs1 rs2 | SRL => Srl rd rs1 rs2 | SRA => Sra rd rs1 rs2
      | OR => Or rd rs1 rs2 | AND => And rd rs1 rs2
      end.

  Definition sh5 (y: W) : Z := Zmod.unsigned y mod 2 ^ Z.log2 32.

  Definition spec_rval (op: rop) (x y: W) : W :=
    match op with
    | ADD => Zmod.add x y | SUB => Zmod.sub x y
    | SLL => Zmod.slu x (sh5 y) | SRL => Zmod.sru x (sh5 y) | SRA => Zmod.srs x (sh5 y)
    | SLT => if Z.ltb (Zmod.signed x) (Zmod.signed y) then zreg1 else zreg0
    | SLTU => if Z.ltb (Zmod.unsigned x) (Zmod.unsigned y) then zreg1 else zreg0
    | XOR => Zmod.xor x y | OR => Zmod.or x y | AND => Zmod.and x y
    end.

  Lemma bridge_rop op x y : sail_rop op (to_mw x) (to_mw y) = to_mw (spec_rval op x y).
  Proof.
    destruct op; cbn [sail_rop spec_rval sh5];
      [apply br_add | apply br_sub | apply br_sll | apply br_slt | apply br_sltu | apply br_xor | apply br_srl
      | apply br_sra | apply br_or | apply br_and].
  Qed.

  Lemma exec_rtype op rd rs1 rs2 s :
    EXF (spec_rtype op rd rs1 rs2) s = ONormal tt (upd_regs s rd (spec_rval op (sgetr s rs1) (sgetr s rs2))).
  Proof.
    destruct op; cbn [spec_rtype spec_rval sh5].
    - exact (exec_Add rd rs1 rs2 s). - exact (exec_Sub rd rs1 rs2 s). - exact (exec_Sll rd rs1 rs2 s).
    - exact (exec_Slt rd rs1 rs2 s). - exact (exec_Sltu rd rs1 rs2 s). - exact (exec_Xor rd rs1 rs2 s).
    - exact (exec_Srl rd rs1 rs2 s). - exact (exec_Sra rd rs1 rs2 s). - exact (exec_Or rd rs1 rs2 s).
    - exact (exec_And rd rs1 rs2 s).
  Qed.

  Theorem equiv_RTYPE st s r2 r1 rd op : rel st s ->
    exists st' s', run (execute_RTYPE r2 r1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ EXF (spec_rtype op (ridx rd) (ridx r1) (ridx r2)) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hrel. rewrite run_RTYPE. do 2 eexists. split; [reflexivity|]. split; [apply exec_rtype|].
    apply rel_upd; [exact Hrel | apply ridx_range | ].
    rewrite (sget_rel st s Hrel _ (ridx_range r1)), (sget_rel st s Hrel _ (ridx_range r2)). apply bridge_rop.
  Qed.

  (** ** Registre-immédiat : l'immédiat de 12 bits est lu comme entier signé. *)
  Definition spec_itype (op: iop) (rd rs1 imm: Z) : Instruction :=
    IInstruction match op with
      | ADDI => Addi rd rs1 imm | SLTI => Slti rd rs1 imm | SLTIU => Sltiu rd rs1 imm
      | XORI => Xori rd rs1 imm | ORI => Ori rd rs1 imm | ANDI => Andi rd rs1 imm
      end.

  Definition spec_ival (op: iop) (x: W) (imm: Z) : W :=
    let k := Zmod.of_Z (2 ^ 32) imm in
    match op with
    | ADDI => Zmod.add x k
    | SLTI => if Z.ltb (Zmod.signed x) (Zmod.signed k) then zreg1 else zreg0
    | SLTIU => if Z.ltb (Zmod.unsigned x) (Zmod.unsigned k) then zreg1 else zreg0
    | XORI => Zmod.xor x k | ORI => Zmod.or x k | ANDI => Zmod.and x k
    end.

  Lemma bridge_iop op x (imm: mword 12) : sail_iop op (to_mw x) imm = to_mw (spec_ival op x (sint imm)).
  Proof.
    unfold sail_iop. rewrite br_ext. destruct op; cbn [spec_ival];
      [apply br_add | apply br_slt | apply br_sltu | apply br_xor | apply br_or | apply br_and].
  Qed.

  Lemma exec_itype op rd rs1 imm s :
    EXF (spec_itype op rd rs1 imm) s = ONormal tt (upd_regs s rd (spec_ival op (sgetr s rs1) imm)).
  Proof.
    destruct op; cbn [spec_itype spec_ival].
    - exact (exec_Addi rd rs1 s imm). - exact (exec_Slti rd rs1 s imm). - exact (exec_Sltiu rd rs1 s imm).
    - exact (exec_Xori rd rs1 s imm). - exact (exec_Ori rd rs1 s imm). - exact (exec_Andi rd rs1 s imm).
  Qed.

  Theorem equiv_ITYPE st s imm r1 rd op : rel st s ->
    exists st' s', run (execute_ITYPE imm r1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ EXF (spec_itype op (ridx rd) (ridx r1) (sint imm)) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hrel. rewrite run_ITYPE. do 2 eexists. split; [reflexivity|]. split; [apply exec_itype|].
    apply rel_upd; [exact Hrel | apply ridx_range | ].
    rewrite (sget_rel st s Hrel _ (ridx_range r1)). apply bridge_iop.
  Qed.

  (** ** Décalages par immédiat : le champ de 6 bits doit valoir moins de 32 (RV32). *)
  Definition spec_stype (op: sop) (rd rs1 sh: Z) : Instruction :=
    IInstruction match op with SLLI => Slli rd rs1 sh | SRLI => Srli rd rs1 sh | SRAI => Srai rd rs1 sh end.

  Definition spec_sval (op: sop) (x: W) (sh: Z) : W :=
    match op with SLLI => Zmod.slu x sh | SRLI => Zmod.sru x sh | SRAI => Zmod.srs x sh end.

  Lemma bridge_sop op x (sh: mword 6) : uint sh < 32 -> sail_sop op (to_mw x) sh = to_mw (spec_sval op x (uint sh)).
  Proof.
    intros H. unfold sail_sop. destruct op; cbn [spec_sval]; [apply br_slli | apply br_srli | apply br_srai]; exact H.
  Qed.

  Lemma exec_stype op rd rs1 sh s :
    EXF (spec_stype op rd rs1 sh) s = ONormal tt (upd_regs s rd (spec_sval op (sgetr s rs1) sh)).
  Proof.
    destruct op; cbn [spec_stype spec_sval].
    - exact (exec_Slli rd rs1 s sh). - exact (exec_Srli rd rs1 s sh). - exact (exec_Srai rd rs1 s sh).
  Qed.

  Theorem equiv_SHIFTIOP st s sh r1 rd op : rel st s -> uint sh < 32 ->
    exists st' s', run (execute_SHIFTIOP sh r1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ EXF (spec_stype op (ridx rd) (ridx r1) (uint sh)) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hrel Hsh. rewrite run_SHIFTIOP. do 2 eexists. split; [reflexivity|]. split; [apply exec_stype|].
    apply rel_upd; [exact Hrel | apply ridx_range | ].
    rewrite (sget_rel st s Hrel _ (ridx_range r1)). apply bridge_sop. exact Hsh.
  Qed.

  (** ** [LUI] et [AUIPC] : l'immédiat est le mot de 32 bits [imm20 @ 0x000], lu comme entier signé. *)
  Definition uimm (imm: mword 20) : Z := sint (concat_vec imm (Ox"000")).

  Definition spec_utype (op: uop) (rd imm: Z) : Instruction :=
    IInstruction match op with LUI => Lui rd imm | AUIPC => Auipc rd imm end.

  Definition spec_uval (op: uop) (pc: W) (imm: Z) : W :=
    match op with LUI => Zmod.of_Z (2 ^ 32) imm | AUIPC => Zmod.add (Zmod.of_Z (2 ^ 32) imm) pc end.

  Lemma bridge_uop op pc imm : sail_uop op (to_mw pc) imm = to_mw (spec_uval op pc (uimm imm)).
  Proof.
    unfold sail_uop. rewrite br_ext. fold (uimm imm). destruct op; cbn [spec_uval]; [reflexivity|].
    rewrite Zmod.add_comm. apply br_add.
  Qed.

  Lemma exec_utype op rd imm s :
    EXF (spec_utype op rd imm) s = ONormal tt (upd_regs s rd (spec_uval op (spc s) imm)).
  Proof.
    destruct op; cbn [spec_utype spec_uval].
    - exact (exec_Lui rd s imm). - exact (exec_Auipc rd s imm).
  Qed.

  Theorem equiv_UTYPE st s imm rd op : rel st s ->
    exists st' s', run (execute_UTYPE imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ EXF (spec_utype op (ridx rd) (uimm imm)) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hrel. rewrite run_UTYPE. do 2 eexists. split; [reflexivity|]. split; [apply exec_utype|].
    apply rel_upd; [exact Hrel | apply ridx_range | ].
    destruct Hrel as [_ Hp]. rewrite Hp. apply bridge_uop.
  Qed.

  (** ** Extension M *)
  Inductive mkind := KMul | KMulh | KMulhsu | KMulhu.

  Definition sail_mo (k: mkind) : mul_op :=
    match k with
    | KMul => Build_mul_op Low Signed Signed
    | KMulh => Build_mul_op High Signed Signed
    | KMulhsu => Build_mul_op High Signed Unsigned
    | KMulhu => Build_mul_op High Unsigned Unsigned
    end.

  Definition spec_mul (k: mkind) (rd rs1 rs2: Z) : Instruction :=
    MInstruction match k with
      | KMul => Mul rd rs1 rs2 | KMulh => Mulh rd rs1 rs2 | KMulhsu => Mulhsu rd rs1 rs2 | KMulhu => Mulhu rd rs1 rs2
      end.

  Definition spec_mval (k: mkind) (x y: W) : W :=
    match k with
    | KMul => Zmod.mul x y
    | KMulh => Zmod.of_Z (2 ^ 32) (bitSlice (Zmod.signed x * Zmod.signed y) 32 64)
    | KMulhsu => Zmod.of_Z (2 ^ 32) (bitSlice (Zmod.signed x * Zmod.unsigned y) 32 64)
    | KMulhu => Zmod.of_Z (2 ^ 32) (bitSlice (Zmod.unsigned x * Zmod.unsigned y) 32 64)
    end.

  Lemma bridge_mul k x y : sail_mul (sail_mo k) (to_mw x) (to_mw y) = to_mw (spec_mval k x y).
  Proof.
    unfold sail_mul. destruct k; cbn [sail_mo spec_mval mul_op_result_part mul_op_signed_rs1 mul_op_signed_rs2].
    - apply br_mul_low.
    - exact (br_mul_high Signed Signed x y).
    - exact (br_mul_high Signed Unsigned x y).
    - exact (br_mul_high Unsigned Unsigned x y).
  Qed.

  Lemma exec_mul k rd rs1 rs2 s :
    EXF (spec_mul k rd rs1 rs2) s = ONormal tt (upd_regs s rd (spec_mval k (sgetr s rs1) (sgetr s rs2))).
  Proof.
    destruct k; cbn [spec_mul spec_mval].
    - exact (exec_Mul rd rs1 rs2 s). - exact (exec_Mulh rd rs1 rs2 s).
    - exact (exec_Mulhsu rd rs1 rs2 s). - exact (exec_Mulhu rd rs1 rs2 s).
  Qed.

  Theorem equiv_MUL st s r2 r1 rd k : rel st s ->
    exists st' s', run (execute_MUL r2 r1 rd (sail_mo k)) st = Some (RETIRE_SUCCESS, st')
      /\ EXF (spec_mul k (ridx rd) (ridx r1) (ridx r2)) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hrel. rewrite run_MUL. do 2 eexists. split; [reflexivity|]. split; [apply exec_mul|].
    apply rel_upd; [exact Hrel | apply ridx_range | ].
    rewrite (sget_rel st s Hrel _ (ridx_range r1)), (sget_rel st s Hrel _ (ridx_range r2)). apply bridge_mul.
  Qed.

  Definition spec_div_i (u: bool) (rd rs1 rs2: Z) : Instruction :=
    MInstruction (if u then Divu rd rs1 rs2 else Div rd rs1 rs2).
  Definition spec_rem_i (u: bool) (rd rs1 rs2: Z) : Instruction :=
    MInstruction (if u then Remu rd rs1 rs2 else Rem rd rs1 rs2).


  Theorem equiv_DIV st s r2 r1 rd u : rel st s ->
    exists st' s', run (execute_DIV r2 r1 rd u) st = Some (RETIRE_SUCCESS, st')
      /\ EXF (spec_div_i u (ridx rd) (ridx r1) (ridx r2)) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hrel. rewrite run_DIV. destruct u; do 2 eexists; (split; [reflexivity|]); split;
      [exact (exec_Divu (ridx rd) (ridx r1) (ridx r2) s) | | exact (exec_Div (ridx rd) (ridx r1) (ridx r2) s) | ];
      (apply rel_upd; [exact Hrel | apply ridx_range | ]);
      rewrite (sget_rel st s Hrel _ (ridx_range r1)), (sget_rel st s Hrel _ (ridx_range r2)).
    - apply br_div_u.
    - apply br_div_s.
  Qed.

  Theorem equiv_REM st s r2 r1 rd u : rel st s ->
    exists st' s', run (execute_REM r2 r1 rd u) st = Some (RETIRE_SUCCESS, st')
      /\ EXF (spec_rem_i u (ridx rd) (ridx r1) (ridx r2)) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hrel. rewrite run_REM. destruct u; do 2 eexists; (split; [reflexivity|]); split;
      [exact (exec_Remu (ridx rd) (ridx r1) (ridx r2) s) | | exact (exec_Rem (ridx rd) (ridx r1) (ridx r2) s) | ];
      (apply rel_upd; [exact Hrel | apply ridx_range | ]);
      rewrite (sget_rel st s Hrel _ (ridx_range r1)), (sget_rel st s Hrel _ (ridx_range r2)).
    - apply br_rem_u.
    - apply br_rem_s.
  Qed.
End Equiv.

Print Assumptions equiv_RTYPE.
Print Assumptions equiv_ITYPE.
Print Assumptions equiv_SHIFTIOP.
Print Assumptions equiv_UTYPE.
Print Assumptions equiv_MUL.
Print Assumptions equiv_DIV.
Print Assumptions equiv_REM.
