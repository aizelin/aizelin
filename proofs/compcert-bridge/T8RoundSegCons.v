(** * T8 : voie B pour le consommateur (chemin « aucun message »), côté simulation

    Pour un état de CompCert [R] au [PC] de l'étiquette 9 (index 4) : [consA_seg] (haut de boucle jusqu'à l'[ecall] de [sys_recv]
    rendant [0xFFFFFFFF]), [consB_seg] (après le [jalr] de retour de [sys_recv] jusqu'à l'[ecall] de [sys_yield] : [addi a5/t6], [beq]
    pris, [jal sys_yield]), [consC_seg] (après le [jalr] de retour de [sys_yield] : [j] vers l'étiquette 9 puis [consA_seg] sur [C12 R]),
    avec les états explicites à l'[ecall] et le contrat [ecall_contract_at] en cet état. *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run2 t8.T8Kernel t8.T8Rz t8.T8ExtConf t8.T8RzRun2 t8.T8RzRun3.
Require Import t8.T8Consumer t8.T8Cons t8.T8StepsRed t8.T8SegI t8.T8FirstSegC t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8LinkSegRz.
Require Import t8.T8RoundSim t8.T8RoundOk t8.T8RoundSegB.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Section RCn.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0.

Local Notation addrc := (laddr bmain 12312 (T8Consumer.code_main Hp) symaddr).

Definition PostCa (R : regset) : st -> Prop := fun s2 =>
  srel addrc ((set_pair (One (IR X10)) (Vint Int.mone) (undef_caller_save_regs (C6 Hp R))) # PC <- (C6 Hp R (IR X1))) s2 /\
  mrel addrc (mC m0) s2 /\ Rz s2.

Definition PostCb (R : regset) : st -> Prop := fun s2 =>
  srel addrc (C11 Hp R) s2 /\ mrel addrc (mC m0) s2 /\ Rz s2.

Definition LICA : list (list InstructionI) := [[Addi 10 0 0]; [Jal 1 48]].
Definition LLCA : list (Memory.Mem.mem * W * list InstructionI) :=
  [ (mC m0, ZToReg 0, [Addi 10 0 0]); (mC m0, ZToReg 0, [Jal 1 48]) ].
Definition LcCA : list segc := toSegs LLCA ++ [(mC m0, ZToReg (Int.unsigned Int.mone), recv_code)].

Local Ltac apx f := solve [ eapply f; try eassumption ].

Theorem consA_seg (R : regset) (HR : R PC = Vptr bmain (Ptrofs.repr 4)) :
  forall s, Rz s -> srel addrc R s -> mrel addrc (mC m0) s -> stepsSegsCZ addrc LcCA s (PostCa R).
Proof.
  destruct (T8Consumer.Consumer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  pose proof (sxosC Hp ls HLay Ha0 Hrange Hlen) as sx.
  intros s Hz S0 M0.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  unfold LcCA, LLCA, toSegs. cbn [map app fst snd].
  assert (A1 : ops_ok (ge Hp) addrc symtab R (Paddiw X10 X0 (Int.repr 0))) by exact (ch4 Hp R).
  assert (A2 : exec_instr (ge Hp) (fmain Hp) (Paddiw X10 X0 (Int.repr 0)) R (mC m0) = Next (C5 R) (mC m0)) by exact (cs4 Hp m0 R).
  refine (sx 4 R (mC m0) (Paddiw X10 X0 (Int.repr 0)) _ (C5 R) (mC m0) _ (PostCa R) HR ltac:(lia) eq_refl (or_introl A1)
            ltac:(vm_compute; reflexivity) A2 _ s Hz S0 M0).
  intros s1 Hz1 S1 M1.
  assert (B0 : (C5 R) PC = Vptr bmain (Ptrofs.repr 5)) by exact (CPC5 Hp R HR).
  assert (B1 : ops_ok (ge Hp) addrc symtab (C5 R) (Pjal_s 1%positive signature_main)) by exact (ch5 Hp R).
  assert (B2 : exec_instr (ge Hp) (fmain Hp) (Pjal_s 1%positive signature_main) (C5 R) (mC m0) = Next (C6 Hp R) (mC m0)) by exact (cs5 Hp m0 R).
  refine (sx 5 (C5 R) (mC m0) (Pjal_s 1%positive signature_main) _ (C6 Hp R) (mC m0) _ (PostCa R) B0 ltac:(lia) eq_refl (or_introl B1)
            ltac:(vm_compute; reflexivity) B2 _ s1 Hz1 S1 M1).
  intros s2 Hz2 S2 M2.
  refine (sim_xor_z (fmain Hp) bmain 12312 symaddr (C6 Hp R) (mC m0) brecv (Ptrofs.repr 6) Int.mone _ (PostCa R)
            (CPC6 Hp R) (CX1_6 Hp R HR) _ _ _ s2 Hz2 S2 M2).
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code (fmain Hp)) symaddr bmain 6) with (addrc bmain 6).
    rewrite (addr_main6 Hp). unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code (fmain Hp)) symaddr bmain 6) with (addrc bmain 6).
    rewrite (addr_main6 Hp). reflexivity.
  - intros s3 Hz3 S3 M3. exact (conj S3 (conj M3 Hz3)).
Qed.

Lemma ok_LICA s : alz s -> ok_redR (concat LICA) s.
Proof.
  intros H. apply ok_redR_alz; [|exact H].
  unfold LICA. cbn [concat app]. repeat constructor; cbn [allowed rf]; repeat split; try reflexivity; lia.
Qed.

Theorem consA_ecall_sim (R : regset) (HR : R PC = Vptr bmain (Ptrofs.repr 4)) :
  forall s, Rz s -> srel addrc R s -> mrel addrc (mC m0) s -> alz s ->
  Rz (redR (Addi 17 0 2) (redR (Addi 11 0 (-1)) (fredR (concat LICA) s))) /\
  forall s1, ecall_contract_at addrc (mC m0) (redR (Addi 17 0 2) (redR (Addi 11 0 (-1)) (fredR (concat LICA) s))) (ZToReg (Int.unsigned Int.mone)) s1 ->
    T8Sim.step (Addi 10 11 0) s1 (fun s2 => T8Sim.step (Jalr 0 1 0) s2 (PostCa R)).
Proof.
  intros s Hz S0 M0 Hal.
  pose proof (consA_seg R HR s Hz S0 M0) as H. unfold LcCA in H.
  rewrite (stepsSegsCZ_R_app addrc LLCA _ s _ (okLR_of_concat LICA s (ok_LICA s Hal))) in H.
  change (concat (map snd LLCA)) with (concat LICA) in H.
  cbn [stepsSegsCZ recv_code stepsEcZ] in H.
  rewrite step_addi in H. cbv beta in H. rewrite step_addi in H. cbv beta in H.
  exact H.
Qed.

Print Assumptions consA_ecall_sim.


Definition LICB : list (list InstructionI) := [[Addi 31 0 (-1)]; [Beq 10 31 20]; [Jal 1 40]].
Definition LLCB : list (Memory.Mem.mem * W * list InstructionI) :=
  [ (mC m0, ZToReg 0, [Addi 31 0 (-1)]); (mC m0, ZToReg 0, [Beq 10 31 20]); (mC m0, ZToReg 0, [Jal 1 40]) ].
Definition LcCB (w : W) : list segc := toSegs LLCB ++ [(mC m0, w, void_code 0)].

Lemma C7_expl (R : regset) : C7 Hp R = (set_pair (One (IR X10)) (Vint Int.mone) (undef_caller_save_regs (C6 Hp R))) # PC <- (C6 Hp R (IR X1)).
Proof. unfold C7. rewrite res_recv. reflexivity. Qed.

Theorem consB_seg (R : regset) (HR : R PC = Vptr bmain (Ptrofs.repr 4)) (w : W) :
  forall s, Rz s -> srel addrc (C7 Hp R) s -> mrel addrc (mC m0) s -> stepsSegsCZ addrc (LcCB w) s (PostCb R).
Proof.
  destruct (T8Consumer.Consumer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  pose proof (sxosC Hp ls HLay Ha0 Hrange Hlen) as sx.
  intros s Hz S0 M0.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  unfold LcCB, LLCB, toSegs. cbn [map app fst snd].
  assert (A1 : ops_ok (ge Hp) addrc symtab (C7 Hp R) (Paddiw X31 X0 (Int.repr (-1)))) by exact (ch6 Hp R).
  assert (A2 : exec_instr (ge Hp) (fmain Hp) (Paddiw X31 X0 (Int.repr (-1))) (C7 Hp R) (mC m0) = Next (C8 Hp R) (mC m0)) by exact (cs6 Hp m0 R).
  refine (sx 6 (C7 Hp R) (mC m0) (Paddiw X31 X0 (Int.repr (-1))) _ (C8 Hp R) (mC m0) _ (PostCb R) (CPC7 Hp R HR) ltac:(lia) eq_refl (or_introl A1)
            ltac:(vm_compute; reflexivity) A2 _ s Hz S0 M0).
  intros s1 Hz1 S1 M1.
  assert (B1 : ops_ok (ge Hp) addrc symtab (C8 Hp R) (Pbeqw (X X10) (X X31) 2%positive)) by exact (ch7 Hp R).
  assert (B2 : exec_instr (ge Hp) (fmain Hp) (Pbeqw (X X10) (X X31) 2%positive) (C8 Hp R) (mC m0) = Next (C9 Hp R) (mC m0)) by exact (cs7 Hp m0 R HR).
  refine (sx 7 (C8 Hp R) (mC m0) (Pbeqw (X X10) (X X31) 2%positive) _ (C9 Hp R) (mC m0) _ (PostCb R) (CPC8 Hp R HR) ltac:(lia) eq_refl (or_introl B1)
            ltac:(vm_compute; reflexivity) B2 _ s1 Hz1 S1 M1).
  intros s2 Hz2 S2 M2.
  assert (D1 : ops_ok (ge Hp) addrc symtab (C9 Hp R) (Pjal_s 2%positive signature_main)) by exact (ch13 Hp R).
  assert (D2 : exec_instr (ge Hp) (fmain Hp) (Pjal_s 2%positive signature_main) (C9 Hp R) (mC m0) = Next (C10 Hp R) (mC m0)) by exact (cs13 Hp m0 R).
  refine (sx 13 (C9 Hp R) (mC m0) (Pjal_s 2%positive signature_main) _ (C10 Hp R) (mC m0) _ (PostCb R) (CPC9 Hp R) ltac:(lia) eq_refl (or_introl D1)
            ltac:(vm_compute; reflexivity) D2 _ s2 Hz2 S2 M2).
  intros s3 Hz3 S3 M3.
  refine (sim_xov_z (ge Hp) (fmain Hp) bmain 12312 symaddr stubv (C10 Hp R) (mC m0) ef_yield byield (Ptrofs.repr 14) 0 w _ (PostCb R)
            (CPC10 Hp R) (fun_yield Hp) (CX1_10 Hp R) (conj eq_refl (conj eq_refl stub_yield_ok)) _ _ _ s3 Hz3 S3 M3).
  - rewrite (ptrofs_uns_repr Hp 14) by (unfold M32; lia). change (laddr bmain 12312 (fn_code (fmain Hp)) symaddr bmain 14) with (addrc bmain 14).
    rewrite (addr_main14 Hp). unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 14) by (unfold M32; lia). change (laddr bmain 12312 (fn_code (fmain Hp)) symaddr bmain 14) with (addrc bmain 14).
    rewrite (addr_main14 Hp). reflexivity.
  - intros s4 Hz4 S4 M4. exact (conj S4 (conj M4 Hz4)).
Qed.

Lemma ok_LICB s : alz s -> ok_redR (concat LICB) s.
Proof.
  intros H. apply ok_redR_alz; [|exact H].
  unfold LICB. cbn [concat app]. repeat constructor; cbn [allowed rf]; repeat split; try reflexivity; lia.
Qed.

Theorem consB_ecall_sim (R : regset) (HR : R PC = Vptr bmain (Ptrofs.repr 4)) (w : W) :
  forall s, Rz s -> srel addrc (C7 Hp R) s -> mrel addrc (mC m0) s -> alz s ->
  Rz (redR (Addi 17 0 0) (fredR (concat LICB) s)) /\
  forall s1, ecall_contract_at addrc (mC m0) (redR (Addi 17 0 0) (fredR (concat LICB) s)) w s1 ->
    T8Sim.step (Jalr 0 1 0) s1 (PostCb R).
Proof.
  intros s Hz S0 M0 Hal.
  pose proof (consB_seg R HR w s Hz S0 M0) as H. unfold LcCB in H.
  rewrite (stepsSegsCZ_R_app addrc LLCB _ s _ (okLR_of_concat LICB s (ok_LICB s Hal))) in H.
  change (concat (map snd LLCB)) with (concat LICB) in H.
  cbn [stepsSegsCZ void_code stepsEcZ] in H.
  rewrite step_addi in H. cbv beta in H. exact H.
Qed.

Print Assumptions consB_ecall_sim.


Lemma PostCa_C7 (R : regset) s : PostCa R s <-> srel addrc (C7 Hp R) s /\ mrel addrc (mC m0) s /\ Rz s.
Proof. unfold PostCa. rewrite C7_expl. tauto. Qed.

Definition LICC : list (list InstructionI) := [Jal 0 (-36)] :: LICA.
Definition LLCC : list (Memory.Mem.mem * W * list InstructionI) := (mC m0, ZToReg 0, [Jal 0 (-36)]) :: LLCA.

Lemma consC_seg (R : regset) (HR : R PC = Vptr bmain (Ptrofs.repr 4)) :
  forall s, Rz s -> srel addrc (C11 Hp R) s -> mrel addrc (mC m0) s ->
    stepsSegsCZ addrc (toSegs LLCC ++ [(mC m0, ZToReg (Int.unsigned Int.mone), recv_code)]) s (PostCa (C12 Hp R)).
Proof.
  destruct (T8Consumer.Consumer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  pose proof (sxosC Hp ls HLay Ha0 Hrange Hlen) as sx.
  intros s Hz S0 M0.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  assert (A1 : ops_ok (ge Hp) addrc symtab (C11 Hp R) (Pj_l 9%positive)) by exact (ch14 Hp R).
  assert (A2 : exec_instr (ge Hp) (fmain Hp) (Pj_l 9%positive) (C11 Hp R) (mC m0) = Next (C12 Hp R) (mC m0)) by exact (cs14 Hp m0 R).
  unfold LLCC. cbn [toSegs app map fst snd].
  refine (sx 14 (C11 Hp R) (mC m0) (Pj_l 9%positive) _ (C12 Hp R) (mC m0) _ (PostCa (C12 Hp R)) (CPC11 Hp R) ltac:(lia) eq_refl (or_introl A1)
            ltac:(vm_compute; reflexivity) A2 _ s Hz S0 M0).
  intros s1 Hz1 S1 M1.
  exact (consA_seg (C12 Hp R) (CPC12 Hp R) s1 Hz1 S1 M1).
Qed.

Theorem consC_ecall_sim (R : regset) (HR : R PC = Vptr bmain (Ptrofs.repr 4)) :
  forall s, Rz s -> srel addrc (C11 Hp R) s -> mrel addrc (mC m0) s -> alz s ->
  Rz (redR (Addi 17 0 2) (redR (Addi 11 0 (-1)) (fredR (concat LICC) s))) /\
  forall s1, ecall_contract_at addrc (mC m0) (redR (Addi 17 0 2) (redR (Addi 11 0 (-1)) (fredR (concat LICC) s))) (ZToReg (Int.unsigned Int.mone)) s1 ->
    T8Sim.step (Addi 10 11 0) s1 (fun s2 => T8Sim.step (Jalr 0 1 0) s2 (PostCa (C12 Hp R))).
Proof.
  intros s Hz S0 M0 Hal.
  pose proof (consC_seg R HR s Hz S0 M0) as H.
  assert (Hok : ok_redR (concat LICC) s).
  { apply ok_redR_alz; [|exact Hal]. unfold LICC, LICA. cbn [concat app]. repeat constructor; cbn [allowed rf]; repeat split; try reflexivity; lia. }
  rewrite (stepsSegsCZ_R_app addrc LLCC _ s _ (okLR_of_concat (map snd LLCC) s Hok)) in H.
  change (concat (map snd LLCC)) with (concat LICC) in H.
  cbn [stepsSegsCZ recv_code stepsEcZ] in H.
  rewrite step_addi in H. cbv beta in H. rewrite step_addi in H. cbv beta in H.
  exact H.
Qed.

Print Assumptions consC_ecall_sim.

End RCn.
