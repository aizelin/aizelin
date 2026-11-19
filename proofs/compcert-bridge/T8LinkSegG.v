(** * T8 : [stepGS] et [LeakOKS] pour chaque forme (garde d'écriture [GrdS]) — généré à partir des [stepG_*] / [leak_*] de T8Real.v *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.Memory coqutil.Map.OfListWord.
Require Import coqutil.Word.LittleEndianList coqutil.Word.Bitwidth coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.VirtualMemory riscv.Spec.LeakageOfInstr riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem.
Import ListNotations.
Local Open Scope Z_scope.

Require Import t8.T8Real t8.T8LinkSeg.
Section SegG.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.

  Lemma iaGS_nost Dom Wr (a : @riscv_primitive 32 _) s P :
    (forall c x v, a <> StoreWord c x v) -> Grd Dom a -> ia a s P -> iaGS Dom Wr a s P.
  Proof.
    intros N G H. split; [exact G|]. split; [|exact H].
    destruct a; first [exact I | (exfalso; exact (N _ _ _ eq_refl))].
  Qed.

  Definition LeakOKS (Dom Wr : W -> Prop) (i : InstructionI) (s : st) : Prop :=
    free.interp (iaGS Dom Wr) (leakage_of_instr (Machine.getRegister : Z -> M W) (IInstruction i)) s (fun _ s1 => s1 = s).
  Ltac lkS := unfold LeakOKS, leakage_of_instr, iaGS; cbn [GrdS];
    first [ reflexivity
          | (split; [assumption|]; split; [exact I|]; cbn; first [reflexivity | (split; [assumption|]; split; [exact I|]; reflexivity)]) ].

  Lemma stepGS_addi Dom Wr rd rs imm s P : 0 <= rd < 32 -> 0 <= rs < 32 -> T8Sim.step (Addi rd rs imm) s P -> stepGS Dom Wr (Addi rd rs imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H.
    cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get in H |- *.
    apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|].
    exact H.
  Qed.

  Lemma stepGS_add Dom Wr rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Add rd a b) s P -> stepGS Dom Wr (Decode.Add rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H3|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_lui Dom Wr rd imm s P : 0 <= rd < 32 -> T8Sim.step (Lui rd imm) s P -> stepGS Dom Wr (Lui rd imm) s P.
  Proof.
    intros H1 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_slli Dom Wr rd a sh s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Slli rd a sh) s P -> stepGS Dom Wr (Slli rd a sh) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_lbu Dom Wr rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 ->
    Dom (Utility.add (getr (start s) a) (ZToReg imm)) ->
    T8Sim.step (Lbu rd a imm) s P -> stepGS Dom Wr (Lbu rd a imm) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_tr, interp_loadb. apply iaGS_nost; [intros c x v Ec; discriminate | exact (conj eq_refl H3)|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_sw Dom Wr a b imm s P : 0 <= a < 32 -> 0 <= b < 32 ->
    (forall i, (i < 4)%nat -> Wr (Zmod.add (Utility.add (getr (start s) a) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i)))) ->
    (forall i, (i < 4)%nat -> Dom (Zmod.add (Utility.add (getr (start s) a) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i)))) ->
    T8Sim.step (Sw a b imm) s P -> stepGS Dom Wr (Sw a b imm) s P.
  Proof.
    intros H1 H2 HW H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. cbn [ia]. rewrite interp_tr, interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|].
    cbn [ia]. rewrite interp_storew. unfold iaGS. split; [exact (conj eq_refl H3)|]. split; [exact HW|]. exact H.
  Qed.

  Lemma stepGS_auipc Dom Wr rd imm s P : 0 <= rd < 32 -> T8Sim.step (Auipc rd imm) s P -> stepGS Dom Wr (Auipc rd imm) s P.
  Proof.
    intros H1 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_getpc. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_jal Dom Wr rd imm s P : 0 <= rd < 32 -> T8Sim.step (Jal rd imm) s P -> stepGS Dom Wr (Jal rd imm) s P.
  Proof.
    intros H1 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_getpc. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. cbn [ia]. 
    rewrite interp_getpc in H. cbn [ia] in H. cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    match type of H with context [if ?c then _ else _] => destruct c eqn:E2 end.
    - exfalso. cbv in H. exact H.
    - destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E3; [exfalso; congruence|].
      rewrite interp_set. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. cbn [ia]. rewrite interp_setpc1. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|].
      exact H.
  Qed.

  Lemma stepGS_jalr Dom Wr rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Jalr rd a imm) s P -> stepGS Dom Wr (Jalr rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_getpc. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H. cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    match type of H with context [if ?c then _ else _] => destruct c eqn:E2 end.
    - exfalso. cbv in H. exact H.
    - rewrite interp_set. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. cbn [ia]. rewrite interp_setpc1. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|].
      exact H.
  Qed.

  Lemma stepGS_beq Dom Wr a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Beq a b imm) s P -> stepGS Dom Wr (Beq a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_getpc. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    destruct (reg_eqb (getr (start s) a) (getr (start s) b)) eqn:E1.
    - destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. exact H.
    - exact H.
  Qed.

  Lemma stepGS_sub Dom Wr rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sub rd a b) s P -> stepGS Dom Wr (Decode.Sub rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H3|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_and Dom Wr rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.And rd a b) s P -> stepGS Dom Wr (Decode.And rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H3|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_or Dom Wr rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Or rd a b) s P -> stepGS Dom Wr (Decode.Or rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H3|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_xor Dom Wr rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Xor rd a b) s P -> stepGS Dom Wr (Decode.Xor rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H3|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_slt Dom Wr rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Slt rd a b) s P -> stepGS Dom Wr (Decode.Slt rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H3|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_sltu Dom Wr rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sltu rd a b) s P -> stepGS Dom Wr (Decode.Sltu rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H3|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_sll Dom Wr rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sll rd a b) s P -> stepGS Dom Wr (Decode.Sll rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H3|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_srl Dom Wr rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Srl rd a b) s P -> stepGS Dom Wr (Decode.Srl rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H3|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_sra Dom Wr rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sra rd a b) s P -> stepGS Dom Wr (Decode.Sra rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H3|].
    cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_andi Dom Wr rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Andi rd a imm) s P -> stepGS Dom Wr (Andi rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_ori Dom Wr rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Ori rd a imm) s P -> stepGS Dom Wr (Ori rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_xori Dom Wr rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Xori rd a imm) s P -> stepGS Dom Wr (Xori rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_slti Dom Wr rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Slti rd a imm) s P -> stepGS Dom Wr (Slti rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_sltiu Dom Wr rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Sltiu rd a imm) s P -> stepGS Dom Wr (Sltiu rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_srli Dom Wr rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Srli rd a imm) s P -> stepGS Dom Wr (Srli rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_srai Dom Wr rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Srai rd a imm) s P -> stepGS Dom Wr (Srai rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_set1. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGS_bne Dom Wr a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bne a b imm) s P -> stepGS Dom Wr (Bne a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_getpc. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. exact H.
    - intros H. exact H.
  Qed.

  Lemma stepGS_blt Dom Wr a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Blt a b imm) s P -> stepGS Dom Wr (Blt a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_getpc. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. exact H.
    - intros H. exact H.
  Qed.

  Lemma stepGS_bge Dom Wr a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bge a b imm) s P -> stepGS Dom Wr (Bge a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_getpc. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. exact H.
    - intros H. exact H.
  Qed.

  Lemma stepGS_bltu Dom Wr a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bltu a b imm) s P -> stepGS Dom Wr (Bltu a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_getpc. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. exact H.
    - intros H. exact H.
  Qed.

  Lemma stepGS_bgeu Dom Wr a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bgeu a b imm) s P -> stepGS Dom Wr (Bgeu a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGS. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H1|]. cbn [ia]. rewrite interp_get. apply iaGS_nost; [intros c x v Ec; discriminate | exact H2|]. cbn [ia]. rewrite interp_getpc. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. apply iaGS_nost; [intros c x v Ec; discriminate | exact I|]. exact H.
    - intros H. exact H.
  Qed.

  Lemma leakS_addi Dom Wr rd rs imm s : LeakOKS Dom Wr (Addi rd rs imm) s. Proof. lkS. Qed.
  Lemma leakS_add Dom Wr rd a b s : LeakOKS Dom Wr (Decode.Add rd a b) s. Proof. lkS. Qed.
  Lemma leakS_lui Dom Wr rd imm s : LeakOKS Dom Wr (Lui rd imm) s. Proof. lkS. Qed.
  Lemma leakS_slli Dom Wr rd a sh s : LeakOKS Dom Wr (Slli rd a sh) s. Proof. lkS. Qed.
  Lemma leakS_auipc Dom Wr rd imm s : LeakOKS Dom Wr (Auipc rd imm) s. Proof. lkS. Qed.
  Lemma leakS_jal Dom Wr rd imm s : LeakOKS Dom Wr (Jal rd imm) s. Proof. lkS. Qed.
  Lemma leakS_lbu Dom Wr rd a imm s : 0 <= a < 32 -> LeakOKS Dom Wr (Lbu rd a imm) s. Proof. intros; lkS. Qed.
  Lemma leakS_sw Dom Wr a b imm s : 0 <= a < 32 -> LeakOKS Dom Wr (Sw a b imm) s. Proof. intros; lkS. Qed.
  Lemma leakS_jalr Dom Wr rd a imm s : 0 <= a < 32 -> LeakOKS Dom Wr (Jalr rd a imm) s. Proof. intros; lkS. Qed.
  Lemma leakS_beq Dom Wr a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKS Dom Wr (Beq a b imm) s. Proof. intros; lkS. Qed.
  Lemma leakS_sub Dom Wr rd a b s : LeakOKS Dom Wr (Decode.Sub rd a b) s. Proof. lkS. Qed.
  Lemma leakS_and Dom Wr rd a b s : LeakOKS Dom Wr (Decode.And rd a b) s. Proof. lkS. Qed.
  Lemma leakS_or Dom Wr rd a b s : LeakOKS Dom Wr (Decode.Or rd a b) s. Proof. lkS. Qed.
  Lemma leakS_xor Dom Wr rd a b s : LeakOKS Dom Wr (Decode.Xor rd a b) s. Proof. lkS. Qed.
  Lemma leakS_slt Dom Wr rd a b s : LeakOKS Dom Wr (Decode.Slt rd a b) s. Proof. lkS. Qed.
  Lemma leakS_sltu Dom Wr rd a b s : LeakOKS Dom Wr (Decode.Sltu rd a b) s. Proof. lkS. Qed.
  Lemma leakS_sll Dom Wr rd a b s : LeakOKS Dom Wr (Decode.Sll rd a b) s. Proof. lkS. Qed.
  Lemma leakS_srl Dom Wr rd a b s : LeakOKS Dom Wr (Decode.Srl rd a b) s. Proof. lkS. Qed.
  Lemma leakS_sra Dom Wr rd a b s : LeakOKS Dom Wr (Decode.Sra rd a b) s. Proof. lkS. Qed.
  Lemma leakS_andi Dom Wr rd a imm s : LeakOKS Dom Wr (Andi rd a imm) s. Proof. lkS. Qed.
  Lemma leakS_ori Dom Wr rd a imm s : LeakOKS Dom Wr (Ori rd a imm) s. Proof. lkS. Qed.
  Lemma leakS_xori Dom Wr rd a imm s : LeakOKS Dom Wr (Xori rd a imm) s. Proof. lkS. Qed.
  Lemma leakS_slti Dom Wr rd a imm s : LeakOKS Dom Wr (Slti rd a imm) s. Proof. lkS. Qed.
  Lemma leakS_sltiu Dom Wr rd a imm s : LeakOKS Dom Wr (Sltiu rd a imm) s. Proof. lkS. Qed.
  Lemma leakS_srli Dom Wr rd a imm s : LeakOKS Dom Wr (Srli rd a imm) s. Proof. lkS. Qed.
  Lemma leakS_srai Dom Wr rd a imm s : LeakOKS Dom Wr (Srai rd a imm) s. Proof. lkS. Qed.
  Lemma leakS_bne Dom Wr a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKS Dom Wr (Bne a b imm) s. Proof. intros; lkS. Qed.
  Lemma leakS_blt Dom Wr a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKS Dom Wr (Blt a b imm) s. Proof. intros; lkS. Qed.
  Lemma leakS_bge Dom Wr a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKS Dom Wr (Bge a b imm) s. Proof. intros; lkS. Qed.
  Lemma leakS_bltu Dom Wr a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKS Dom Wr (Bltu a b imm) s. Proof. intros; lkS. Qed.
  Lemma leakS_bgeu Dom Wr a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKS Dom Wr (Bgeu a b imm) s. Proof. intros; lkS. Qed.
End SegG.

Print Assumptions stepGS_addi.
Print Assumptions stepGS_add.
Print Assumptions stepGS_lui.
