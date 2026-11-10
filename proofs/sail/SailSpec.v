(** * La spécification de riscv-coq calculée sur les registres (instructions sans accès mémoire)

    [exec_free] ([processor.SpecExec], prouvée conforme à la spécification [mcomp_sat_priv] de la plateforme
    privilégiée) calcule [Execute.execute] pour les instructions de calcul : l'issue est normale et seuls le
    banc de registres change ([setReg]) ; le pc, le pc suivant, les CSR et le mode sont conservés.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteM.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Local Open Scope Z_scope.

Section SpecSide.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

  Definition sregs (s: MPrivMachine) : Registers := s.(mpbase).(MetricRiscvMachine.getMachine).(getRegs).
  Definition spc (s: MPrivMachine) : bits 32 := s.(mpbase).(MetricRiscvMachine.getMachine).(getPc).
  Definition snpc (s: MPrivMachine) : bits 32 := s.(mpbase).(MetricRiscvMachine.getMachine).(getNextPc).
  Definition sgetr (s: MPrivMachine) (i: Z) : bits 32 := MinimalMMIO.getReg (sregs s) i.

  (** L'état [s] où le banc de registres a [rd := v] (le reste est inchangé). *)
  Definition upd_regs (s: MPrivMachine) (rd: Z) (v: bits 32) : MPrivMachine :=
    mkMPrivMachine
      (mkMetricRiscvMachine (RiscvMachine.withRegs (MinimalMMIO.setReg rd v (sregs s)) s.(mpbase).(MetricRiscvMachine.getMachine))
         s.(mpbase).(MetricRiscvMachine.getMetrics))
      s.(mpcsrs) s.(mpmode).

  Lemma exec_alu2 rd rs1 rs2 (f: bits 32 -> bits 32 -> bits 32) (s: MPrivMachine) :
    exec_free (Monads.Bind (getRegister rs1) (fun x => Monads.Bind (getRegister rs2) (fun y => setRegister rd (f x y)))) s
    = ONormal tt (upd_regs s rd (f (MinimalMMIO.getReg (sregs s) rs1) (MinimalMMIO.getReg (sregs s) rs2))).
  Proof.
    cbv -[exec_free exec_aprim exec_priv exec_action]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap upd_regs sregs]. reflexivity.
  Qed.

  Lemma exec_alu1 rd rs1 (f: bits 32 -> bits 32) (s: MPrivMachine) :
    exec_free (Monads.Bind (getRegister rs1) (fun x => setRegister rd (f x))) s
    = ONormal tt (upd_regs s rd (f (MinimalMMIO.getReg (sregs s) rs1))).
  Proof.
    cbv -[exec_free exec_aprim exec_priv exec_action]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap upd_regs sregs]. reflexivity.
  Qed.

  Lemma exec_alu0 rd (v: bits 32) (s: MPrivMachine) :
    exec_free (setRegister rd v) s = ONormal tt (upd_regs s rd v).
  Proof.
    cbv -[exec_free exec_aprim exec_priv exec_action]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap upd_regs sregs]. reflexivity.
  Qed.

  Lemma exec_alupc rd (f: bits 32 -> bits 32) (s: MPrivMachine) :
    exec_free (Monads.Bind getPC (fun pc => setRegister rd (f pc))) s = ONormal tt (upd_regs s rd (f (spc s))).
  Proof.
    cbv -[exec_free exec_aprim exec_priv exec_action]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap upd_regs sregs spc]. reflexivity.
  Qed.

  Local Open Scope alu_scope.
  Notation X rs s := (MinimalMMIO.getReg (sregs s) rs).

  (** Registre-registre. *)
  Notation ex2 rd rs1 rs2 f s := (exec_alu2 rd rs1 rs2 f s).

  Section Instrs.
  Variables (rd rs1 rs2: Z) (s: MPrivMachine).
  Local Notation EX i v := (exec_free (Execute.execute (IInstruction i)) s = ONormal tt (upd_regs s rd v)).
  Let x := X rs1 s.
  Let y := X rs2 s.

  Lemma exec_Add : EX (Add rd rs1 rs2) (x + y).            Proof. exact (exec_alu2 rd rs1 rs2 add s). Qed.
  Lemma exec_Sub : EX (Sub rd rs1 rs2) (x - y).            Proof. exact (exec_alu2 rd rs1 rs2 sub s). Qed.
  Lemma exec_Sll : EX (Sll rd rs1 rs2) (sll x (regToShamt y)).
  Proof. exact (exec_alu2 rd rs1 rs2 (fun x y => sll x (regToShamt y)) s). Qed.
  Lemma exec_Srl : EX (Srl rd rs1 rs2) (srl x (regToShamt y)).
  Proof. exact (exec_alu2 rd rs1 rs2 (fun x y => srl x (regToShamt y)) s). Qed.
  Lemma exec_Sra : EX (Sra rd rs1 rs2) (sra x (regToShamt y)).
  Proof. exact (exec_alu2 rd rs1 rs2 (fun x y => sra x (regToShamt y)) s). Qed.
  Lemma exec_Slt : EX (Slt rd rs1 rs2) (if x < y then ZToReg 1 else ZToReg 0).
  Proof. exact (exec_alu2 rd rs1 rs2 (fun x y => if x < y then ZToReg 1 else ZToReg 0) s). Qed.
  Lemma exec_Sltu : EX (Sltu rd rs1 rs2) (if ltu x y then ZToReg 1 else ZToReg 0).
  Proof. exact (exec_alu2 rd rs1 rs2 (fun x y => if ltu x y then ZToReg 1 else ZToReg 0) s). Qed.
  Lemma exec_Xor : EX (Xor rd rs1 rs2) (xor x y).          Proof. exact (exec_alu2 rd rs1 rs2 xor s). Qed.
  Lemma exec_Or : EX (Or rd rs1 rs2) (or x y).             Proof. exact (exec_alu2 rd rs1 rs2 or s). Qed.
  Lemma exec_And : EX (And rd rs1 rs2) (and x y).          Proof. exact (exec_alu2 rd rs1 rs2 and s). Qed.

  Variable imm: Z.
  Lemma exec_Addi : EX (Addi rd rs1 imm) (x + fromImm imm).
  Proof. exact (exec_alu1 rd rs1 (fun x => x + fromImm imm) s). Qed.
  Lemma exec_Slti : EX (Slti rd rs1 imm) (if x < fromImm imm then ZToReg 1 else ZToReg 0).
  Proof. exact (exec_alu1 rd rs1 (fun x => if x < fromImm imm then ZToReg 1 else ZToReg 0) s). Qed.
  Lemma exec_Sltiu : EX (Sltiu rd rs1 imm) (if ltu x (fromImm imm) then ZToReg 1 else ZToReg 0).
  Proof. exact (exec_alu1 rd rs1 (fun x => if ltu x (fromImm imm) then ZToReg 1 else ZToReg 0) s). Qed.
  Lemma exec_Xori : EX (Xori rd rs1 imm) (xor x (fromImm imm)).
  Proof. exact (exec_alu1 rd rs1 (fun x => xor x (fromImm imm)) s). Qed.
  Lemma exec_Ori : EX (Ori rd rs1 imm) (or x (fromImm imm)).
  Proof. exact (exec_alu1 rd rs1 (fun x => or x (fromImm imm)) s). Qed.
  Lemma exec_Andi : EX (Andi rd rs1 imm) (and x (fromImm imm)).
  Proof. exact (exec_alu1 rd rs1 (fun x => and x (fromImm imm)) s). Qed.
  Lemma exec_Slli : EX (Slli rd rs1 imm) (sll x imm).
  Proof. exact (exec_alu1 rd rs1 (fun x => sll x imm) s). Qed.
  Lemma exec_Srli : EX (Srli rd rs1 imm) (srl x imm).
  Proof. exact (exec_alu1 rd rs1 (fun x => srl x imm) s). Qed.
  Lemma exec_Srai : EX (Srai rd rs1 imm) (sra x imm).
  Proof. exact (exec_alu1 rd rs1 (fun x => sra x imm) s). Qed.
  Lemma exec_Lui : EX (Lui rd imm) (fromImm imm).
  Proof. exact (exec_alu0 rd (fromImm imm) s). Qed.
  Lemma exec_Auipc : EX (Auipc rd imm) (fromImm imm + spc s).
  Proof. exact (exec_alupc rd (fun pc => fromImm imm + pc) s). Qed.
  End Instrs.

  Section InstrsM.
  Variables (rd rs1 rs2: Z) (s: MPrivMachine).
  Local Notation EXM i v := (exec_free (Execute.execute (MInstruction i)) s = ONormal tt (upd_regs s rd v)).
  Let x := X rs1 s.
  Let y := X rs2 s.

  Lemma exec_Mul : EXM (Mul rd rs1 rs2) (x * y).
  Proof. exact (exec_alu2 rd rs1 rs2 mul s). Qed.
  Lemma exec_Mulh : EXM (Mulh rd rs1 rs2) (highBits (regToZ_signed x * regToZ_signed y)).
  Proof. exact (exec_alu2 rd rs1 rs2 (fun x y => highBits (regToZ_signed x * regToZ_signed y)) s). Qed.
  Lemma exec_Mulhsu : EXM (Mulhsu rd rs1 rs2) (highBits (regToZ_signed x * regToZ_unsigned y)).
  Proof. exact (exec_alu2 rd rs1 rs2 (fun x y => highBits (regToZ_signed x * regToZ_unsigned y)) s). Qed.
  Lemma exec_Mulhu : EXM (Mulhu rd rs1 rs2) (highBits (regToZ_unsigned x * regToZ_unsigned y)).
  Proof. exact (exec_alu2 rd rs1 rs2 (fun x y => highBits (regToZ_unsigned x * regToZ_unsigned y)) s). Qed.
  Lemma exec_Div : EXM (Div rd rs1 rs2)
    (if andb (reg_eqb x minSigned) (reg_eqb y (negate (ZToReg 1))) then x
     else if reg_eqb y (ZToReg 0) then negate (ZToReg 1) else div x y).
  Proof.
    exact (exec_alu2 rd rs1 rs2 (fun x y => if andb (reg_eqb x minSigned) (reg_eqb y (negate (ZToReg 1))) then x
                                 else if reg_eqb y (ZToReg 0) then negate (ZToReg 1) else div x y) s).
  Qed.
  Lemma exec_Divu : EXM (Divu rd rs1 rs2) (if reg_eqb y (ZToReg 0) then maxUnsigned else divu x y).
  Proof. exact (exec_alu2 rd rs1 rs2 (fun x y => if reg_eqb y (ZToReg 0) then maxUnsigned else divu x y) s). Qed.
  Lemma exec_Rem : EXM (Rem rd rs1 rs2)
    (if andb (reg_eqb x minSigned) (reg_eqb y (negate (ZToReg 1))) then ZToReg 0
     else if reg_eqb y (ZToReg 0) then x else rem x y).
  Proof.
    exact (exec_alu2 rd rs1 rs2 (fun x y => if andb (reg_eqb x minSigned) (reg_eqb y (negate (ZToReg 1))) then ZToReg 0
                                 else if reg_eqb y (ZToReg 0) then x else rem x y) s).
  Qed.
  Lemma exec_Remu : EXM (Remu rd rs1 rs2) (if reg_eqb y (ZToReg 0) then x else remu x y).
  Proof. exact (exec_alu2 rd rs1 rs2 (fun x y => if reg_eqb y (ZToReg 0) then x else remu x y) s). Qed.
  End InstrsM.
End SpecSide.
