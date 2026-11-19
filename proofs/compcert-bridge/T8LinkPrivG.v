(** * T8 (point (c) d'EcallLink) : [stepGP] et [LeakOKP] pour chaque forme, sur la monade à métriques [Mt]

    Les hypothèses « par forme » de [T8LinkPriv5.xs_run1_unique] : le pas réduit [execute i] et le programme de fuite,
    dans la monade à métriques, sous les gardes [iaG] et la garde PMP [GrdP].  Les lemmes sont ceux de T8LinkSegG.v
    ([stepGS_*]) transcrits pour [Mt] : chaque primitive est une paire (fonction de métriques, primitive), la garde de
    [GrdP] est triviale hors lectures et écritures.  Ce lot : les formes à écriture de registre (sans mémoire ni [pc]). *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.Memory coqutil.Map.OfListWord.
Require Import coqutil.Word.LittleEndianList coqutil.Word.Bitwidth coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.VirtualMemory riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real.
Import ListNotations.
Local Open Scope Z_scope.

Section PrivG.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Definition iaGP (Dom: W -> Prop) (cs: PrivRegs) (md: PrivMode) (a: @action 32 _) (s: st)
    (P: primitive_result (snd a) -> st -> Prop) : Prop := iaG Dom (snd a) s P /\ GrdP cs md (snd a).

  Definition stepGP (Dom: W -> Prop) cs md (i: InstructionI) (s: st) (P: st -> Prop) : Prop :=
    free.interp (iaGP Dom cs md) (@ExecuteI.execute Mt W _ _ _ _ i) (start s) (fun _ s1 => P (fin s1)).

  Definition LeakOKP (Dom: W -> Prop) cs md (i: InstructionI) (s: st) : Prop :=
    free.interp (iaGP Dom cs md) (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction i)) s (fun _ s1 => s1 = s).

  Lemma iaGP_nomem Dom cs md (a : @action 32 _) s P :
    (forall c x, snd a <> LoadByte c x) -> (forall c x v, snd a <> StoreWord c x v) ->
    Grd Dom (snd a) -> ia (snd a) s P -> iaGP Dom cs md a s P.
  Proof.
    intros N1 N2 G H. split; [split; assumption|].
    destruct a as [f p]; cbn [snd] in *. destruct p; cbn [GrdP];
      first [exact I | (exfalso; exact (N1 _ _ eq_refl)) | (exfalso; exact (N2 _ _ _ eq_refl))].
  Qed.

  Lemma interp_get_t (G: forall a: @action 32 _, st -> (primitive_result (snd a) -> st -> Prop) -> Prop) T r (k: W -> Mt T) s P :
    free.interp G (Bind (getRegister r) k) s P = G (id, GetRegister r) s (fun x s1 => free.interp G (k x) s1 P).
  Proof. reflexivity. Qed.
  Lemma interp_set_t (G: forall a: @action 32 _, st -> (primitive_result (snd a) -> st -> Prop) -> Prop) T r v (k: unit -> Mt T) s P :
    free.interp G (Bind (setRegister r v) k) s P = G (id, SetRegister r v) s (fun x s1 => free.interp G (k x) s1 P).
  Proof. reflexivity. Qed.
  Lemma interp_set1_t (G: forall a: @action 32 _, st -> (primitive_result (snd a) -> st -> Prop) -> Prop) r v s P :
    free.interp G (setRegister r v : Mt unit) s P = G (id, SetRegister r v) s (fun x s1 => P x s1).
  Proof. reflexivity. Qed.

  Lemma stepGP_add Dom cs md rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Add rd a b) s P -> stepGP Dom cs md (Decode.Add rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H3|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_sub Dom cs md rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sub rd a b) s P -> stepGP Dom cs md (Decode.Sub rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H3|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_and Dom cs md rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.And rd a b) s P -> stepGP Dom cs md (Decode.And rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H3|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_or Dom cs md rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Or rd a b) s P -> stepGP Dom cs md (Decode.Or rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H3|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_xor Dom cs md rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Xor rd a b) s P -> stepGP Dom cs md (Decode.Xor rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H3|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_slt Dom cs md rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Slt rd a b) s P -> stepGP Dom cs md (Decode.Slt rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H3|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_sltu Dom cs md rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sltu rd a b) s P -> stepGP Dom cs md (Decode.Sltu rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H3|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_sll Dom cs md rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sll rd a b) s P -> stepGP Dom cs md (Decode.Sll rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H3|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_srl Dom cs md rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Srl rd a b) s P -> stepGP Dom cs md (Decode.Srl rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H3|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_sra Dom cs md rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sra rd a b) s P -> stepGP Dom cs md (Decode.Sra rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H3|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_addi Dom cs md rd rs imm s P : 0 <= rd < 32 -> 0 <= rs < 32 -> T8Sim.step (Addi rd rs imm) s P -> stepGP Dom cs md (Addi rd rs imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H.
    cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get in H. rewrite interp_get_t.
    apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|].
    exact H.
  Qed.

  Lemma stepGP_andi Dom cs md rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Andi rd a imm) s P -> stepGP Dom cs md (Andi rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_ori Dom cs md rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Ori rd a imm) s P -> stepGP Dom cs md (Ori rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_xori Dom cs md rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Xori rd a imm) s P -> stepGP Dom cs md (Xori rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_slti Dom cs md rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Slti rd a imm) s P -> stepGP Dom cs md (Slti rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_sltiu Dom cs md rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Sltiu rd a imm) s P -> stepGP Dom cs md (Sltiu rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_slli Dom cs md rd a sh s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Slli rd a sh) s P -> stepGP Dom cs md (Slli rd a sh) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_srli Dom cs md rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Srli rd a imm) s P -> stepGP Dom cs md (Srli rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_srai Dom cs md rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Srai rd a imm) s P -> stepGP Dom cs md (Srai rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_lui Dom cs md rd imm s P : 0 <= rd < 32 -> T8Sim.step (Lui rd imm) s P -> stepGP Dom cs md (Lui rd imm) s P.
  Proof.
    intros H1 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma leakP_add Dom cs md rd a b s : LeakOKP Dom cs md (Decode.Add rd a b) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_sub Dom cs md rd a b s : LeakOKP Dom cs md (Decode.Sub rd a b) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_and Dom cs md rd a b s : LeakOKP Dom cs md (Decode.And rd a b) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_or Dom cs md rd a b s : LeakOKP Dom cs md (Decode.Or rd a b) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_xor Dom cs md rd a b s : LeakOKP Dom cs md (Decode.Xor rd a b) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_slt Dom cs md rd a b s : LeakOKP Dom cs md (Decode.Slt rd a b) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_sltu Dom cs md rd a b s : LeakOKP Dom cs md (Decode.Sltu rd a b) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_sll Dom cs md rd a b s : LeakOKP Dom cs md (Decode.Sll rd a b) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_srl Dom cs md rd a b s : LeakOKP Dom cs md (Decode.Srl rd a b) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_sra Dom cs md rd a b s : LeakOKP Dom cs md (Decode.Sra rd a b) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_addi Dom cs md rd rs imm s : LeakOKP Dom cs md (Addi rd rs imm) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_andi Dom cs md rd a imm s : LeakOKP Dom cs md (Andi rd a imm) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_ori Dom cs md rd a imm s : LeakOKP Dom cs md (Ori rd a imm) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_xori Dom cs md rd a imm s : LeakOKP Dom cs md (Xori rd a imm) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_slti Dom cs md rd a imm s : LeakOKP Dom cs md (Slti rd a imm) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_sltiu Dom cs md rd a imm s : LeakOKP Dom cs md (Sltiu rd a imm) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_slli Dom cs md rd a sh s : LeakOKP Dom cs md (Slli rd a sh) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_srli Dom cs md rd a imm s : LeakOKP Dom cs md (Srli rd a imm) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_srai Dom cs md rd a imm s : LeakOKP Dom cs md (Srai rd a imm) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
  Lemma leakP_lui Dom cs md rd imm s : LeakOKP Dom cs md (Lui rd imm) s. Proof. unfold LeakOKP, leakage_of_instr; cbn; reflexivity. Qed.
End PrivG.
