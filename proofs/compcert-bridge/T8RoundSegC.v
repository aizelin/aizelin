(** * T8 : voie B, étape 3c : du retour de [sys_yield] à l'[ecall] de [sys_send] du tour suivant, côté simulation

    Pour l'état de CompCert [Y2 R] (retour de [sys_yield], [R = N12 (T9 S i)] si [i <= 18], [R = W12 (T9 S 19)] sinon) :
    [inv_next_n]/[inv_next_w] donnent [Inv (i+1) (Y3 R)] / [Inv 0 (Y3 R)] ; [loop_resume_send_sim] enchaîne le [j] de retour à
    l'étiquette 14 (index 21) et [T8RoundSeg.loop_send_ecall_sim] sur l'état [Y3 R] : l'état à l'[ecall] est
    [redS (addi a7 1) (fredR (concat (LIR)) s)] pour l'état de départ [s] ([pc s = 0x206c]). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run2 t8.T8Kernel t8.T8Rz t8.T8ExtConf t8.T8RzRun2 t8.T8RzRun3.
Require Import t8.T8Producer t8.T8Prod t8.T8StepsRed t8.T8SegI t8.T8FirstSeg t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8LinkSegRz.
Require Import t8.T8RoundSim t8.T8RoundOk t8.T8RoundSeg t8.T8RoundSegB.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Section RC.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.

Local Notation addrf := (laddr bmain 8216 (T8Producer.code_main Hp) symaddr).
Local Ltac apx f := solve [ eapply f; try eassumption ].

Lemma inv_next_n (S : regset) (i : Z) (HI : Inv i S) (Hi18 : i <= 18) : Inv (i + 1) (Y3 Hp (N12 (T9 Hp S i))).
Proof.
  assert (HR : (N12 (T9 Hp S i)) PC = Vptr bmain (Ptrofs.repr 20)) by exact (NPC12 (T9 Hp S i)).
  split; [apx YPC3 |]. first [rewrite (YX8 Hp _) | rewrite (YX8 _)]. pose proof (TX8_9 Hp S i HI) as H89. apx NX8_12.
Qed.

Lemma inv_next_w (S : regset) (i : Z) (HI : Inv i S) (Hi19 : i = 19) : Inv 0 (Y3 Hp (W12 (T9 Hp S i))).
Proof.
  assert (HR : (W12 (T9 Hp S i)) PC = Vptr bmain (Ptrofs.repr 20)) by exact (WPC12 Hp _).
  split; [apx YPC3 |]. first [rewrite (YX8 Hp _) | rewrite (YX8 _)]. apx WX8_12.
Qed.


Definition LLR : list (Memory.Mem.mem * W * list InstructionI) := (mD m0, ZToReg 0, [Jal 0 (-60)]) :: LLA m0.
Definition LIR : list (list InstructionI) := [Jal 0 (-60)] :: LIA.

Lemma resume_seg (R : regset) (i' : Z) (HR : R PC = Vptr bmain (Ptrofs.repr 20)) (HI : Inv i' (Y3 Hp R)) (Hi : 0 <= i' <= 19) (w : W) :
  forall s, Rz s -> srel addrf (Y2 Hp R) s -> mrel addrf (mD m0) s ->
    stepsSegsCZ addrf (toSegs LLR ++ [(mD m0, w, void_code 1)]) s (PostA Hp m0 (Y3 Hp R) i').
Proof.
  destruct (T8Producer.Producer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  pose proof (sxos Hp ls HLay Ha0 Hrange Hlen) as sx.
  intros s Hz S0 M0.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  assert (A0 : (Y2 Hp R) PC = Vptr bmain (Ptrofs.repr 21)) by exact (YPC2 Hp R HR).
  assert (A1 : ops_ok (ge Hp) addrf symtab (Y2 Hp R) (Pj_l 14%positive)) by apx yh21.
  assert (A2 : exec_instr (ge Hp) (fmain Hp) (Pj_l 14%positive) (Y2 Hp R) (mD m0) = Next (Y3 Hp R) (mD m0)) by apx ys21.
  unfold LLR. cbn [toSegs app map fst snd].
  refine (sx 21 (Y2 Hp R) (mD m0) (Pj_l 14%positive) _ (Y3 Hp R) (mD m0) _ (PostA Hp m0 (Y3 Hp R) i') A0 ltac:(lia) eq_refl (or_introl A1)
            ltac:(vm_compute; reflexivity) A2 _ s Hz S0 M0).
  intros s1 Hz1 S1 M1.
  exact (loop_send_seg Hp m0 Hm0 (Y3 Hp R) i' HI Hi w s1 Hz1 S1 M1).
Qed.

Theorem loop_resume_send_sim (R : regset) (i' : Z) (HR : R PC = Vptr bmain (Ptrofs.repr 20)) (HI : Inv i' (Y3 Hp R)) (Hi : 0 <= i' <= 19) (w : W) :
  forall s, Rz s -> srel addrf (Y2 Hp R) s -> mrel addrf (mD m0) s -> pc s = ZToReg 0x206c ->
  Rz (redR (Addi 17 0 1) (fredR (concat LIR) s)) /\
  forall s1, ecall_contract_at addrf (mD m0) (redR (Addi 17 0 1) (fredR (concat LIR) s)) w s1 ->
    T8Sim.step (Jalr 0 1 0) s1 (PostA Hp m0 (Y3 Hp R) i').
Proof.
  intros s Hz S0 M0 Hpc.
  pose proof (resume_seg R i' HR HI Hi w s Hz S0 M0) as H.
  assert (Hok : ok_redR (concat LIR) s).
  { apply ok_redR_alz; [|exists 0x206c; split; [exact Hpc|reflexivity]].
    unfold LIR. cbn [concat app]. repeat constructor; cbn [allowed rf]; repeat split; try reflexivity; lia. }
  assert (E : toSegs LLR ++ [(mD m0, w, void_code 1)] = toSegs LLR ++ [(mD m0, w, void_code 1)]) by reflexivity.
  rewrite (stepsSegsCZ_R_app addrf LLR _ s _ (okLR_of_concat (map snd LLR) s Hok)) in H.
  change (concat (map snd LLR)) with (concat LIR) in H.
  cbn [stepsSegsCZ void_code stepsEcZ] in H.
  rewrite step_addi in H. cbv beta in H. exact H.
Qed.

Print Assumptions loop_resume_send_sim.


(** Le premier tour : l'état de CompCert après le premier [sys_send] est [T6 Q6 0] (donc [PostF = PostA Q6 0]). *)
Lemma Qend_T6 : Qend Hp = T6 Hp Q6 0.
Proof. reflexivity. Qed.

Lemma PostF_PostA : PostF Hp m0 = PostA Hp m0 Q6 0.
Proof. unfold PostF, PostA. rewrite Qend_T6. reflexivity. Qed.

End RC.
