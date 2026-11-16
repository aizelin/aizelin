(** * T8 : voie B, étape 3b : du retour de [sys_send] à l'[ecall] de [sys_yield], côté simulation, pour un état [S] quelconque

    Pour [Inv i S] et l'état de CompCert [T6 S i] (index 11, retour de [sys_send]) : [loop_yield_seg_n] (cas [i <= 18], [beq] non pris)
    et [loop_yield_seg_w] (cas [i = 19], [beq] pris) donnent la liste EXPLICITE de segments (les développements des instructions
    d'index 11 à 20, puis le segment [void_code 0] de [sys_yield]) jusqu'à l'état de CompCert [Y2 R] (retour de [sys_yield]). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run2 t8.T8Kernel t8.T8Rz t8.T8ExtConf t8.T8RzRun2 t8.T8RzRun3.
Require Import t8.T8Producer t8.T8Prod t8.T8StepsRed t8.T8SegI t8.T8FirstSeg t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8LinkSegRz t8.T8RoundSim t8.T8RoundOk.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

(** [stepsSegsCZ] sur des segments d'instructions avec [jalr]/[beq] : pli de [redR]. *)
Fixpoint okLR (LL : list (list InstructionI)) (s : st) : Prop :=
  match LL with [] => True | l :: r => ok_redR l s /\ okLR r (fredR l s) end.

Lemma stepsEcZ_R addr m w (l : list InstructionI) : forall s P,
  stepsEcZ addr m w (map IInstruction l) s P = steps (map IInstruction l) s P.
Proof. exact (stepsEcZ_I addr m w l). Qed.

Lemma stepsSegsCZ_R_app addr (LL : list (Memory.Mem.mem * W * list InstructionI)) (R : list segc) :
  forall s P, okLR (map snd LL) s ->
  stepsSegsCZ addr (toSegs LL ++ R) s P = stepsSegsCZ addr R (fredR (concat (map snd LL)) s) P.
Proof.
  induction LL as [|[[m w] l] r IH]; intros s P Hok; [reflexivity|].
  cbn [map concat toSegs app stepsSegsCZ fst snd] in *. destruct Hok as (Hl & Hr).
  rewrite stepsEcZ_I, (steps_redR l s _ Hl). cbv beta.
  unfold toSegs in IH.
  rewrite (IH (fredR l s) P Hr). unfold fredR at 2 3. rewrite fold_left_app. reflexivity.
Qed.

Section RB.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.

Local Notation addrf := (laddr bmain 8216 (T8Producer.code_main Hp) symaddr).

Definition PostB (R : regset) : st -> Prop :=
  fun s2 => srel addrf (Y2 Hp R) s2 /\ mrel addrf (mD m0) s2 /\ Rz s2.

Definition LLBn : list (Memory.Mem.mem * W * list InstructionI) :=
  [ (mD m0, ZToReg 0, [Auipc 12 0; Addi 12 12 88]);
    (mD m0, ZToReg 0, [Add 15 12 8]);
    (mD m0, ZToReg 0, [Lbu 14 15 1]);
    (mD m0, ZToReg 0, [Beq 14 0 12]);
    (mD m0, ZToReg 0, [Addi 8 8 1]);
    (mD m0, ZToReg 0, [Jal 0 8]);
    (mD m0, ZToReg 0, [Jal 1 40]) ].

Definition LLBw : list (Memory.Mem.mem * W * list InstructionI) :=
  [ (mD m0, ZToReg 0, [Auipc 12 0; Addi 12 12 88]);
    (mD m0, ZToReg 0, [Add 15 12 8]);
    (mD m0, ZToReg 0, [Lbu 14 15 1]);
    (mD m0, ZToReg 0, [Beq 14 0 12]);
    (mD m0, ZToReg 0, [Addi 8 0 0]);
    (mD m0, ZToReg 0, []);
    (mD m0, ZToReg 0, [Jal 1 40]) ].

Definition LcBn (w : W) : list segc := toSegs LLBn ++ [(mD m0, w, void_code 0)].
Definition LcBw (w : W) : list segc := toSegs LLBw ++ [(mD m0, w, void_code 0)].

Local Ltac apx f := solve [ eapply f; try eassumption ].


(** Les trois premières instructions (index 11 à 13) : de [T6 S i] à [T9 S i]. *)
Lemma head3 (S : regset) (i : Z) (HI : Inv i S) (Hi : 0 <= i <= 19) (Ls' : list segc) (Post : st -> Prop)
  (K : forall s, Rz s -> srel addrf (T9 Hp S i) s -> mrel addrf (mD m0) s -> stepsSegsCZ addrf Ls' s Post) :
  forall s, Rz s -> srel addrf (T6 Hp S i) s -> mrel addrf (mD m0) s ->
    stepsSegsCZ addrf ((mD m0, ZToReg 0, map IInstruction [Auipc 12 0; Addi 12 12 88]) :: (mD m0, ZToReg 0, map IInstruction [Add 15 12 8]) :: (mD m0, ZToReg 0, map IInstruction [Lbu 14 15 1]) :: Ls') s Post.
Proof.
  destruct (T8Producer.Producer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  pose proof (sxos Hp ls HLay Ha0 Hrange Hlen) as sx.
  intros s Hz S0 M0.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  refine (sx 11 (T6 Hp S i) (mD m0) (Ploadsymbol X12 1%positive (p0 Hp)) _ (T7 Hp S i) (mD m0) _ Post ltac:(apx TPC6) ltac:(lia) eq_refl (or_introl ltac:(apx th11))
            ltac:(vm_compute; reflexivity) ltac:(apx ts11) _ s Hz S0 M0).
  intros s1 Hz1 S1 M1.
  refine (sx 12 (T7 Hp S i) (mD m0) (Paddw X15 (X X12) (X X8)) _ (T8 Hp S i) (mD m0) _ Post ltac:(apx TPC7) ltac:(lia) eq_refl (or_intror ltac:(apx th12))
            ltac:(vm_compute; reflexivity) ltac:(apx ts12) _ s1 Hz1 S1 M1).
  intros s2 Hz2 S2 M2.
  refine (sx 13 (T8 Hp S i) (mD m0) (Plbu X14 X15 (Ofsimm (p1 Hp))) _ (T9 Hp S i) (mD m0) _ Post ltac:(apx TPC8) ltac:(lia) eq_refl (or_intror ltac:(apx th13))
            ltac:(vm_compute; reflexivity) ltac:(apx ts13) _ s2 Hz2 S2 M2).
  exact K.
Qed.



Definition LTn (w : W) : list segc :=
  [ (mD m0, ZToReg 0, map IInstruction [Beq 14 0 12]); (mD m0, ZToReg 0, map IInstruction [Addi 8 8 1]);
    (mD m0, ZToReg 0, map IInstruction [Jal 0 8]); (mD m0, ZToReg 0, map IInstruction [Jal 1 40]);
    (mD m0, w, void_code 0) ].

Lemma tail_n_seg (S : regset) (i : Z) (HI : Inv i S) (Hi : 0 <= i <= 19) (Hi18 : i <= 18) (w : W) :
  forall s, Rz s -> srel addrf (T9 Hp S i) s -> mrel addrf (mD m0) s -> stepsSegsCZ addrf (LTn w) s (PostB (N12 (T9 Hp S i))).
Proof.
  destruct (T8Producer.Producer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  pose proof (sxos Hp ls HLay Ha0 Hrange Hlen) as sx.
  intros s Hz S0 M0.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  assert (HPC : (T9 Hp S i) PC = Vptr bmain (Ptrofs.repr 14)) by exact (TPC9 Hp S i HI).
  assert (H8 : (T9 Hp S i) (IR X8) = Vint (Int.repr i)) by exact (TX8_9 Hp S i HI).
  assert (H14 : (T9 Hp S i) (IR X14) = Vint (kb (i + 1))) by exact (TX14_9 Hp S i).
  unfold LTn.
  refine (sx 14 (T9 Hp S i) (mD m0) (Pbeqw (X X14) X0 4%positive) _ (N10 (T9 Hp S i)) (mD m0) _ (PostB (N12 (T9 Hp S i))) HPC ltac:(lia) eq_refl (or_introl ltac:(apx th14))
            ltac:(vm_compute; reflexivity) ltac:(apx ts14n) _ s Hz S0 M0).
  intros s1 Hz1 S1 M1.
  refine (sx 15 (N10 (T9 Hp S i)) (mD m0) (Paddiw X8 (X X8) (Int.repr 1)) _ (N11 (T9 Hp S i)) (mD m0) _ (PostB (N12 (T9 Hp S i))) ltac:(apx NPC10) ltac:(lia) eq_refl (or_introl ltac:(apx th15))
            ltac:(vm_compute; reflexivity) ltac:(apx ts15) _ s1 Hz1 S1 M1).
  intros s2 Hz2 S2 M2.
  refine (sx 16 (N11 (T9 Hp S i)) (mD m0) (Pj_l 2%positive) _ (N12 (T9 Hp S i)) (mD m0) _ (PostB (N12 (T9 Hp S i))) ltac:(apx NPC11) ltac:(lia) eq_refl (or_introl ltac:(apx th16))
            ltac:(vm_compute; reflexivity) ltac:(apx ts16) _ s2 Hz2 S2 M2).
  intros s3 Hz3 S3 M3.
  pose proof (NPC12 (T9 Hp S i)) as HR.
  refine (sx 20 (N12 (T9 Hp S i)) (mD m0) (Pjal_s 3%positive signature_main) _ (Y1 Hp (N12 (T9 Hp S i))) (mD m0) _ (PostB (N12 (T9 Hp S i))) HR ltac:(lia) eq_refl (or_introl ltac:(apx yh20))
            ltac:(vm_compute; reflexivity) ltac:(apx ys20) _ s3 Hz3 S3 M3).
  intros s4 Hz4 S4 M4.
  refine (sim_xov_z (ge Hp) (fmain Hp) bmain 8216 symaddr stubv (Y1 Hp (N12 (T9 Hp S i))) (mD m0) ef_yield byield (Ptrofs.repr 21) 0 w _ (PostB (N12 (T9 Hp S i)))
            ltac:(apx YPC1) (fun_yield Hp) ltac:(apx YX1) (or_intror (conj eq_refl (conj eq_refl stub_yield_ok))) _ _ _ s4 Hz4 S4 M4).
  - rewrite (ptrofs_uns_repr Hp 21) by (unfold M32; lia). change (laddr bmain 8216 (fn_code (fmain Hp)) symaddr bmain 21) with (addrf bmain 21).
    rewrite (addr_main21 Hp). unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 21) by (unfold M32; lia). change (laddr bmain 8216 (fn_code (fmain Hp)) symaddr bmain 21) with (addrf bmain 21).
    rewrite (addr_main21 Hp). reflexivity.
  - intros s5 Hz5 S5 M5. exact (conj S5 (conj M5 Hz5)).
Qed.

End RB.
