(** * T8 : les rondes réelles du consommateur (chemin sans message) suivent la simulation de CompCert

    PÉRIMÈTRE. Ce fichier couvre les exécutions du consommateur où CHAQUE [sys_recv] rend 0xFFFFFFFF (« aucun message »). L'hypothèse
    [Hq] de [loop_rounds_sim_c] (chaque réception du noyau rend 0xFFFFFFFF, [NM]) est FAUSSE dans l'exécution réelle dès qu'un message
    est en file pour le consommateur : le théorème ne dit rien de ces exécutions. Le consommateur sans message n'est pas celui qui écrit
    sur le port de sortie : le chemin avec message ([sw] vers 0x1001200c) n'a pas de sémantique CompCert ([sw_vint_stuck],
    docs/t8-plan.md) et n'est pas couvert.

    [SIMSC R s2] : à la reprise [s2] qui suit un [ecall] de [sys_recv], l'état de CompCert est [R] (au [PC] de l'étiquette 9) et l'état
    réduit réel, après l'[addi a0 a1 0] et le [jalr] de retour, est en relation avec lui : [PostCa R] ([srel (C7 R)], [mrel mC], [Rz]).
    [round_sim_c] : une ronde réelle ([consumer_round_nm_full]) conserve [SIMSC] : le contrat du noyau à l'[ecall] de [sys_yield] puis
    à celui de [sys_recv] (états [sE] de [ECONC], égaux aux états de la simulation par [T8LinkLoopEqC]) est celui qu'attendent
    [consB_ecall_sim] et [consC_ecall_sim] ([T8RoundSegCons]) ; [loop_rounds_sim_c] : [n] rondes. *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Kernel t8.T8ExtConf t8.T8Rz t8.T8RzSeg t8.T8StepsRed t8.T8RoundSim t8.T8RoundSimC.
Require Import t8.T8Consumer t8.T8Cons t8.T8RoundOk t8.T8RoundSegB t8.T8RoundSegCons t8.T8LinkLoopEqC t8.T8Conf.
Require Import t8.T8LinkSegMain6 t8.T8LinkSegMain10.
Require Import KCompile riscv.Platform.MetricRiscvMachine processor.PrivPlatform processor.KernelUSys riscv.Platform.FE310ExtSpec KHwInv KImageStat KImageBoot KImageEx.
Require Import processor.CsrSpec riscv.Spec.Machine t8.T8ConsRound.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Local Notation mach s := (getMachine (mpbase s)).

Lemma prsc_regs cs e x1 s : PRSC cs e x1 s ->
  pc (reduce (mach s)) = ZToReg e /\ getr (reduce (mach s)) 1 = ZToReg x1.
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & Es & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp & H1).
  subst s. exact (conj Hp H1).
Qed.

Lemma step_jalr_redRC (s : st) (a : Z) (Ha : a = 0x3030 \/ a = 0x304c) (H1 : getr s 1 = ZToReg a) (P : st -> Prop) :
  T8Sim.step (Jalr 0 1 0) s P = P (redR (Jalr 0 1 0) s).
Proof.
  unfold redR. apply step_jalr0_gen.
  rewrite (jv_constC s a Ha H1), unsigned_zreg. destruct Ha as [-> | ->]; vm_compute; reflexivity.
Qed.

Lemma pc_jalr_redRC (s : st) (a : Z) (Ha : a = 0x3030 \/ a = 0x304c) (H1 : getr s 1 = ZToReg a) :
  pc (redR (Jalr 0 1 0) s) = ZToReg a.
Proof. cbn [redR pc]. exact (jv_constC s a Ha H1). Qed.

Lemma x1_addi10 (u : st) : getr (redR (Addi 10 11 0) u) 1 = getr u 1.
Proof. cbn [redR redS red]. rewrite gs_other by lia. reflexivity. Qed.

Lemma mone_w : (ZToReg (Int.unsigned Int.mone) : W) = ZToReg (-1).
Proof. vm_compute. reflexivity. Qed.

Section SimC.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0.

Local Notation addrc := (laddr bmain 12312 (T8Consumer.code_main Hp) symaddr).

Definition SIMSC (R : regset) (s2 : MPrivMachine) : Prop :=
  R PC = Vptr bmain (Ptrofs.repr 4) /\ PostCa Hp m0 R (redR (Jalr 0 1 0) (redR (Addi 10 11 0) (reduce (mach s2)))).

Lemma simsc_of (R : regset) (s2 : MPrivMachine) (m2 : RiscvMachine.RiscvMachine) (E : mach s2 = m2) :
  R PC = Vptr bmain (Ptrofs.repr 4) -> PostCa Hp m0 R (redR (Jalr 0 1 0) (redR (Addi 10 11 0) (reduce m2))) -> SIMSC R s2.
Proof. intros H1 H2. subst m2. exact (conj H1 H2). Qed.

(** Le contrat par mémoire à un [ecall] du consommateur, sur la mémoire de CompCert [mC] (confinée : [T8Conf.confined_cons]). *)
Lemma econc_mC e x1 sE s2 : ECONC e x1 sE s2 ->
  exists m2 mc2 h22, s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
    ecall_contract_at addrc (mC m0) sE (getReg (RiscvMachine.getRegs m2) 11) (reduce m2).
Proof.
  intros (m2 & mc2 & h22 & me & qs0 & E & Hl & Hp1 & H1 & Hw & Hc).
  exists m2, mc2, h22. refine (conj E _).
  exact (Hc _ _ (T8Conf.confined_cons Hp (T8Cons.mC m0) (T8Cons.Vinv_C Hp m0 Hm0))).
Qed.

Theorem round_sim_c (R : regset) cs (Hq : forall sE s, ECONC 0x3064 0x3030 sE s -> NM s) s2 :
  PRSC cs 0x3068 0x3030 s2 -> NM s2 -> SIMSC R s2 ->
  runsToNonDet.runsTo XS s2 (fun s4 => PRSC cs 0x3068 0x3030 s4 /\ NM s4 /\ exists R', R' = C12 Hp R /\ SIMSC R' s4).
Proof.
  intros HP HN (HR & S6 & M6 & Z6).
  eapply runsToNonDet.runsTo_weaken; [exact (consumer_round_nm_full cs s2 HP HN)|].
  intros s4 (H4 & mid & Ey & Pm & Es).
  assert (NM4 : NM s4) by exact (Hq _ _ Es).
  refine (conj H4 (conj NM4 _)).
  destruct (prsc_regs _ _ _ _ HP) as (Hpc2 & H12).
  destruct (prsc_regs _ _ _ _ Pm) as (Hpcm & H1m).
  destruct (prsc_regs _ _ _ _ H4) as (Hpc4 & H14).
  set (u := reduce (mach s2)) in *.
  assert (HA1 : getr (redR (Addi 10 11 0) u) 1 = ZToReg 0x3030) by (rewrite x1_addi10; exact H12).
  assert (HpcA : pc (redR (Jalr 0 1 0) (redR (Addi 10 11 0) u)) = ZToReg 0x3030) by exact (pc_jalr_redRC _ 0x3030 (or_introl eq_refl) HA1).
  assert (HalA : alz (redR (Jalr 0 1 0) (redR (Addi 10 11 0) u))) by (exists 0x3030; split; [exact HpcA | reflexivity]).
  assert (S6' : srel addrc (C7 Hp R) (redR (Jalr 0 1 0) (redR (Addi 10 11 0) u))).
  { exact (proj1 ((proj1 (PostCa_C7 Hp m0 R _)) (conj S6 (conj M6 Z6)))). }
  destruct (econc_mC _ _ _ _ Ey) as (m2y & mc2y & h2y & Emid & Cy).
  assert (Emach : mach mid = m2y) by (rewrite Emid; reflexivity).
  rewrite Emach in H1m.
  rewrite Emach in Es.
  rewrite (fredR_Lcnm u) in Cy.
  destruct (consB_ecall_sim Hp m0 R HR (getReg (RiscvMachine.getRegs m2y) 11) _ Z6 S6' M6 HalA) as (_ & Hs).
  pose proof (Hs (reduce m2y) Cy) as Hstep.
  rewrite (step_jalr_redRC (reduce m2y) 0x304c (or_intror eq_refl) H1m) in Hstep.
  destruct Hstep as (S2 & M2 & Z2).
  assert (HpcB : pc (redR (Jalr 0 1 0) (reduce m2y)) = ZToReg 0x304c) by exact (pc_jalr_redRC _ 0x304c (or_intror eq_refl) H1m).
  assert (HalB : alz (redR (Jalr 0 1 0) (reduce m2y))) by (exists 0x304c; split; [exact HpcB | reflexivity]).
  destruct (econc_mC _ _ _ _ Es) as (m2s & mc2s & h2s & E4 & Cs).
  assert (Emach4 : mach s4 = m2s) by (rewrite E4; reflexivity).
  rewrite (fredR_Lcback (reduce m2y)) in Cs.
  destruct NM4 as (m2' & mc' & h' & E' & Ha).
  assert (Em : m2s = m2') by (rewrite E4 in E'; exact (f_equal (fun x => getMachine (mpbase x)) E')).
  subst m2'.
  assert (Hm : getReg (RiscvMachine.getRegs m2s) 11 = ZToReg (Int.unsigned Int.mone)) by (rewrite Ha; vm_compute; reflexivity).
  rewrite Hm in Cs.
  destruct (consC_ecall_sim Hp m0 R HR _ Z2 S2 M2 HalB) as (_ & Hs2).
  pose proof (Hs2 (reduce m2s) Cs) as Hf.
  rewrite (step_redS_one (Addi 10 11 0) (reduce m2s) _ I) in Hf. cbv beta in Hf.
  change (redS (Addi 10 11 0) (reduce m2s)) with (redR (Addi 10 11 0) (reduce m2s)) in Hf.
  rewrite Emach4 in H14.
  assert (HB1 : getr (redR (Addi 10 11 0) (reduce m2s)) 1 = ZToReg 0x3030) by (rewrite x1_addi10; exact H14).
  rewrite (step_jalr_redRC _ 0x3030 (or_introl eq_refl) HB1) in Hf.
  exists (C12 Hp R). refine (conj eq_refl _). unfold SIMSC. rewrite <- Emach4 in Hf.
  exact (conj (CPC12 Hp R) Hf).
Qed.

(** [after_rounds n s P] : après [n] rondes réelles successives à partir de [s], [P] tient (chaque ronde est un [runsTo]). *)
Fixpoint after_rounds (n : nat) (s : MPrivMachine) (P : MPrivMachine -> Prop) : Prop :=
  match n with
  | O => P s
  | S k => runsToNonDet.runsTo XS s (fun s' => after_rounds k s' P)
  end.

Theorem loop_rounds_sim_c cs (Hq : forall sE s, ECONC 0x3064 0x3030 sE s -> NM s) (n : nat) : forall R s2,
  PRSC cs 0x3068 0x3030 s2 -> NM s2 -> SIMSC R s2 ->
  after_rounds n s2 (fun s => PRSC cs 0x3068 0x3030 s /\ NM s /\ exists R', SIMSC R' s).
Proof.
  induction n as [|n IH]; intros R s2 HP HN HS.
  - exact (conj HP (conj HN (ex_intro _ R HS))).
  - cbn [after_rounds]. eapply runsToNonDet.runsTo_weaken; [exact (round_sim_c R cs Hq s2 HP HN HS)|].
    intros mid (Hm & Nm & R' & _ & HS'). exact (IH R' mid Hm Nm HS').
Qed.

End SimC.

Print Assumptions round_sim_c.
Print Assumptions loop_rounds_sim_c.
