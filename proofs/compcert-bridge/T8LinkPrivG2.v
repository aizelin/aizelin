(** * T8 (point (c) d'EcallLink) : [stepGP] et [leakP] des formes restantes, monade à métriques [Mt]

    Suite de T8LinkPrivG.v : [auipc], [jal], [jalr], les six branchements, [lbu] et [sw].  Les gardes PMP des accès
    ([lbu] : lecture d'un octet ; [sw] : écriture d'un mot) sont des hypothèses nommées [pmp_gate ... = true] ; elles
    viennent de [PmpAny] / [OwnSt] pour les adresses de la pile du processus. *)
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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkPrivG.
Import ListNotations.
Local Open Scope Z_scope.

Section PrivG2.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Lemma interp_getpc_t (G: forall a: @action 32 _, st -> (primitive_result (snd a) -> st -> Prop) -> Prop) T (k: W -> Mt T) s P :
    free.interp G (Bind getPC k) s P = G (id, GetPC) s (fun x s1 => free.interp G (k x) s1 P).
  Proof. reflexivity. Qed.
  Lemma interp_setpc1_t (G: forall a: @action 32 _, st -> (primitive_result (snd a) -> st -> Prop) -> Prop) v s P :
    free.interp G (setPC v : Mt unit) s P = G (addMetricJumps 1, SetPC v) s (fun x s1 => P x s1).
  Proof. reflexivity. Qed.
  Lemma interp_tr_t (G: forall a: @action 32 _, st -> (primitive_result (snd a) -> st -> Prop) -> Prop) T k al a (f: W -> Mt T) s P :
    free.interp G (Bind (Spec.VirtualMemory.translate k al a) f) s P = free.interp G (f a) s P.
  Proof. reflexivity. Qed.
  Lemma interp_loadb_t (G: forall a: @action 32 _, st -> (primitive_result (snd a) -> st -> Prop) -> Prop) T c x (k: _ -> Mt T) s P :
    free.interp G (Bind (Machine.loadByte c x) k) s P = G (addMetricLoads 1, LoadByte c x) s (fun y s1 => free.interp G (k y) s1 P).
  Proof. reflexivity. Qed.
  Lemma interp_storew_t (G: forall a: @action 32 _, st -> (primitive_result (snd a) -> st -> Prop) -> Prop) c x v s P :
    free.interp G (Machine.storeWord c x v : Mt unit) s P = G (addMetricStores 1, StoreWord c x v) s (fun y s1 => P y s1).
  Proof. reflexivity. Qed.

  Lemma iaGP_ld Dom cs md f c x s P :
    Grd Dom (LoadByte c x) -> pmp_gate c cs md (ld_access c) (regToZ_unsigned x) 1 = true -> ia (LoadByte c x) s P ->
    iaGP Dom cs md (f, LoadByte c x) s P.
  Proof. intros G HP H. split; [split; assumption|]. cbn [snd GrdP]. exact HP. Qed.

  Lemma iaGP_st Dom cs md f c x v s P :
    Grd Dom (StoreWord c x v) -> pmp_gate c cs md Store (regToZ_unsigned x) 4 = true -> ia (StoreWord c x v) s P ->
    iaGP Dom cs md (f, StoreWord c x v) s P.
  Proof. intros G HP H. split; [split; assumption|]. cbn [snd GrdP]. exact HP. Qed.

  Lemma stepGP_lbu Dom cs md rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 ->
    Dom (Utility.add (getr (start s) a) (ZToReg imm)) ->
    pmp_gate Execute cs md (ld_access Execute) (regToZ_unsigned (Utility.add (getr (start s) a) (ZToReg imm))) 1 = true ->
    T8Sim.step (Lbu rd a imm) s P -> stepGP Dom cs md (Lbu rd a imm) s P.
  Proof.
    intros H1 H2 H3 HP H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia].
    rewrite interp_tr_t, interp_loadb_t. apply iaGP_ld; [exact (conj eq_refl H3) | exact HP|].
    cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_sw Dom cs md a b imm s P : 0 <= a < 32 -> 0 <= b < 32 ->
    (forall i, (i < 4)%nat -> Dom (Zmod.add (Utility.add (getr (start s) a) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i)))) ->
    pmp_gate Execute cs md Store (regToZ_unsigned (Utility.add (getr (start s) a) (ZToReg imm))) 4 = true ->
    T8Sim.step (Sw a b imm) s P -> stepGP Dom cs md (Sw a b imm) s P.
  Proof.
    intros H1 H2 H3 HP H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. cbn [snd ia].
    rewrite interp_tr_t, interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|].
    cbn [snd ia]. rewrite interp_storew_t. apply iaGP_st; [exact (conj eq_refl H3) | exact HP|]. exact H.
  Qed.

  Ltac lkP := unfold LeakOKP, leakage_of_instr, iaGP, iaG; cbn [snd GrdP];
    first [ reflexivity
          | (split; [split; [assumption|]; cbn; first [reflexivity | (split; [split; [assumption|]; cbn; reflexivity | exact I])] | exact I]) ].

  Lemma stepGP_auipc Dom cs md rd imm s P : 0 <= rd < 32 -> T8Sim.step (Auipc rd imm) s P -> stepGP Dom cs md (Auipc rd imm) s P.
  Proof.
    intros H1 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_getpc_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. cbn [snd ia]. rewrite interp_set1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. exact H.
  Qed.

  Lemma stepGP_jal Dom cs md rd imm s P : 0 <= rd < 32 -> T8Sim.step (Jal rd imm) s P -> stepGP Dom cs md (Jal rd imm) s P.
  Proof.
    intros H1 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_getpc_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. cbn [snd ia]. 
    rewrite interp_getpc in H. cbn [ia] in H. cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    match type of H with context [if ?c then _ else _] => destruct c eqn:E2 end.
    - exfalso. cbv in H. exact H.
    - destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E3; [exfalso; congruence|].
      rewrite interp_set_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. cbn [snd ia]. rewrite interp_setpc1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|].
      exact H.
  Qed.

  Lemma stepGP_jalr Dom cs md rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Jalr rd a imm) s P -> stepGP Dom cs md (Jalr rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_getpc_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. cbn [snd ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H. cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    match type of H with context [if ?c then _ else _] => destruct c eqn:E2 end.
    - exfalso. cbv in H. exact H.
    - rewrite interp_set_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. cbn [snd ia]. rewrite interp_setpc1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|].
      exact H.
  Qed.

  Lemma stepGP_beq Dom cs md a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Beq a b imm) s P -> stepGP Dom cs md (Beq a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_getpc_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. cbn [snd ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    destruct (reg_eqb (getr (start s) a) (getr (start s) b)) eqn:E1.
    - destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. exact H.
    - exact H.
  Qed.

  Lemma stepGP_bne Dom cs md a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bne a b imm) s P -> stepGP Dom cs md (Bne a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_getpc_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. cbn [snd ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. exact H.
    - intros H. exact H.
  Qed.

  Lemma stepGP_blt Dom cs md a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Blt a b imm) s P -> stepGP Dom cs md (Blt a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_getpc_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. cbn [snd ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. exact H.
    - intros H. exact H.
  Qed.

  Lemma stepGP_bge Dom cs md a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bge a b imm) s P -> stepGP Dom cs md (Bge a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_getpc_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. cbn [snd ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. exact H.
    - intros H. exact H.
  Qed.

  Lemma stepGP_bltu Dom cs md a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bltu a b imm) s P -> stepGP Dom cs md (Bltu a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_getpc_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. cbn [snd ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. exact H.
    - intros H. exact H.
  Qed.

  Lemma stepGP_bgeu Dom cs md a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bgeu a b imm) s P -> stepGP Dom cs md (Bgeu a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepGP. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H1|]. cbn [snd ia]. rewrite interp_get_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact H2|]. cbn [snd ia]. rewrite interp_getpc_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. cbn [snd ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1_t. apply iaGP_nomem; [intros c x Ec; discriminate | intros c x v Ec; discriminate | exact I|]. exact H.
    - intros H. exact H.
  Qed.

  Lemma leakP_auipc Dom cs md rd imm s : LeakOKP Dom cs md (Auipc rd imm) s. Proof. lkP. Qed.
  Lemma leakP_jal Dom cs md rd imm s : LeakOKP Dom cs md (Jal rd imm) s. Proof. lkP. Qed.
  Lemma leakP_jalr Dom cs md rd a imm s : 0 <= a < 32 -> LeakOKP Dom cs md (Jalr rd a imm) s. Proof. intros; lkP. Qed.
  Lemma leakP_beq Dom cs md a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKP Dom cs md (Beq a b imm) s. Proof. intros; lkP. Qed.
  Lemma leakP_bne Dom cs md a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKP Dom cs md (Bne a b imm) s. Proof. intros; lkP. Qed.
  Lemma leakP_blt Dom cs md a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKP Dom cs md (Blt a b imm) s. Proof. intros; lkP. Qed.
  Lemma leakP_bge Dom cs md a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKP Dom cs md (Bge a b imm) s. Proof. intros; lkP. Qed.
  Lemma leakP_bltu Dom cs md a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKP Dom cs md (Bltu a b imm) s. Proof. intros; lkP. Qed.
  Lemma leakP_bgeu Dom cs md a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOKP Dom cs md (Bgeu a b imm) s. Proof. intros; lkP. Qed.
  Lemma leakP_lbu Dom cs md rd a imm s : 0 <= a < 32 -> LeakOKP Dom cs md (Lbu rd a imm) s. Proof. intros; lkP. Qed.
  Lemma leakP_sw Dom cs md a b imm s : 0 <= a < 32 -> LeakOKP Dom cs md (Sw a b imm) s. Proof. intros; lkP. Qed.
End PrivG2.
