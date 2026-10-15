From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteI.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.Transfer.
Import ListNotations.
Local Open Scope Z_scope.
Section P.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).
  Local Notation mkM := mkMetricRiscvMachine.

  Definition misal (t: word) : bool := negb (reg_eqb (remu t (ZToReg 4)) (ZToReg 0)).

  Lemma bb_assoc {A B C} (m: M A) (f: A -> M B) (g: B -> M C) b post :
    free.interp interp_action (Bind m (fun x => Bind (f x) g)) b post ->
    free.interp interp_action (Bind (Bind m f) g) b post.
  Proof. intros H. replace (Bind (Bind m f) g) with (Bind m (fun x => Bind (f x) g)) by exact (eq_sym (free.bind_assoc m f g)). exact H. Qed.
  Lemma bb_ret {A B} (x: A) (k: A -> M B) b post :
    free.interp interp_action (k x) b post -> free.interp interp_action (Bind (Return x) k) b post.
  Proof. intros H. exact H. Qed.
  Lemma bb_getPC {A} (k: word -> M A) m mc post :
    free.interp interp_action (k m.(RiscvMachine.getPc)) (mkM m mc) post ->
    free.interp interp_action (Bind getPC k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bb_getRegister {A} x (k: word -> M A) m mc post :
    free.interp interp_action (k (getReg m.(RiscvMachine.getRegs) x)) (mkM m mc) post ->
    free.interp interp_action (Bind (getRegister x) k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bb_leak {A} e (k: unit -> M A) m mc post :
    free.interp interp_action (k tt) (mkM (RiscvMachine.withLeakageEvent e m) mc) post ->
    free.interp interp_action (Bind (leakEvent e) k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bb_setRegister {A} x v (k: unit -> M A) m mc post :
    free.interp interp_action (k tt) (mkM (RiscvMachine.withRegs (setReg x v m.(RiscvMachine.getRegs)) m) mc) post ->
    free.interp interp_action (Bind (setRegister x v) k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bb_setPC {A} v (k: unit -> M A) m mc post :
    free.interp interp_action (k tt) (mkM (RiscvMachine.withNextPc v m) (addMetricJumps 1 mc)) post ->
    free.interp interp_action (Bind (setPC v) k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.
  Lemma bb_end {A} (k: unit -> M A) m mc post :
    free.interp interp_action (k tt) (mkM (updatePc m) (addMetricInstructions 1 mc)) post ->
    free.interp interp_action (Bind endCycleNormal k) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.

  Lemma base_endCycleNormal m mc post :
    post tt (mkM (updatePc m) (addMetricInstructions 1 mc)) ->
    free.interp interp_action (endCycleNormal : M unit) (mkM m mc) post.
  Proof. destruct m; intros H; exact H. Qed.

  Ltac bs1 :=
    lazymatch goal with
    | |- free.interp _ (Bind (Bind _ _) _) _ _ => apply bb_assoc
    | |- free.interp _ (Bind (Return _) _) _ _ => apply bb_ret
    | |- free.interp _ (Bind getPC _) _ _ => apply bb_getPC
    | |- free.interp _ (Bind (getRegister _) _) _ _ => apply bb_getRegister
    | |- free.interp _ (Bind (leakEvent _) _) _ _ => apply bb_leak
    | |- free.interp _ (Bind (setRegister _ _) _) _ _ => apply bb_setRegister
    | |- free.interp _ (Bind (setPC _) _) _ _ => apply bb_setPC
    | |- free.interp _ (Bind endCycleNormal _) _ _ => apply bb_end
    | |- free.interp _ endCycleNormal _ _ => apply base_endCycleNormal
    | |- True => exact I
    | |- (fun _ _ => True) _ _ => exact I
    end.
  Ltac bsnorm :=
    cbv beta;
    cbn [RiscvMachine.getPc RiscvMachine.getRegs RiscvMachine.withLeakageEvent RiscvMachine.withRegs
         RiscvMachine.withNextPc] in *.
  Ltac bsif :=
    lazymatch goal with
    | |- free.interp _ (Bind (if ?c then _ else _) _) _ _ =>
        let E := fresh "E" in
        destruct c eqn:E;
        [ first [ (exfalso; congruence)
                | (exfalso; match goal with Hk: ?p -> ?q, Hp: ?p |- _ => specialize (Hk Hp); congruence end)
                | (exfalso; match goal with Hk: true = true -> _ |- _ => specialize (Hk eq_refl); congruence end)
                | cbv iota ]
        | cbv iota ]
    end.
  Ltac bs := repeat (first [bs1 | bsif]; bsnorm).

  Definition jump_ok (ins: Instruction) (regs: Registers) (pc: word) : Prop :=
    match ins with
    | IInstruction (Jal _ imm) => misal (add pc (ZToReg imm)) = false
    | IInstruction (Jalr _ rs1 imm) => misal (and (add (getReg regs rs1) (ZToReg imm)) (lnot (ZToReg 1))) = false
    | IInstruction (Beq rs1 rs2 imm) =>
        reg_eqb (getReg regs rs1) (getReg regs rs2) = true -> misal (add pc (ZToReg imm)) = false
    | IInstruction (Bne rs1 rs2 imm) =>
        negb (reg_eqb (getReg regs rs1) (getReg regs rs2)) = true -> misal (add pc (ZToReg imm)) = false
    | IInstruction (Blt rs1 rs2 imm) =>
        signed_less_than (getReg regs rs1) (getReg regs rs2) = true -> misal (add pc (ZToReg imm)) = false
    | IInstruction (Bge rs1 rs2 imm) =>
        negb (signed_less_than (getReg regs rs1) (getReg regs rs2)) = true -> misal (add pc (ZToReg imm)) = false
    | IInstruction (Bltu rs1 rs2 imm) =>
        ltu (getReg regs rs1) (getReg regs rs2) = true -> misal (add pc (ZToReg imm)) = false
    | IInstruction (Bgeu rs1 rs2 imm) =>
        negb (ltu (getReg regs rs1) (getReg regs rs2)) = true -> misal (add pc (ZToReg imm)) = false
    | _ => True
    end.

  Definition isjump (ins: Instruction) : Prop :=
    match ins with
    | IInstruction (Jal _ _) | IInstruction (Jalr _ _ _) | IInstruction (Beq _ _ _) | IInstruction (Bne _ _ _)
    | IInstruction (Blt _ _ _) | IInstruction (Bge _ _ _) | IInstruction (Bltu _ _ _) | IInstruction (Bgeu _ _ _) => True
    | _ => False
    end.

  Lemma Safe_tail_jump ins m mc :
    isjump ins -> jump_ok ins m.(RiscvMachine.getRegs) m.(RiscvMachine.getPc) ->
    Safe (tail_of ins) (mkM m mc).
  Proof.
    destruct m as [regs pc npc mem xa log trace]. cbn [RiscvMachine.getRegs RiscvMachine.getPc].
    intros Hj Hok. unfold Safe, tail_of.
    destruct ins as [i | | | | | | | | | ]; try contradiction Hj. destruct i; try contradiction Hj;
      cbv [jump_ok] in Hok; unfold misal in Hok;
      cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I Execute.execute ExecuteI.execute when];
      bs.
  Qed.
End P.
