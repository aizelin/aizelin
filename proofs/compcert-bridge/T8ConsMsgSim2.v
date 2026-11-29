(** * T8 : chemin avec message du consommateur, cote CompCert : le second [sys_recv] (apres une ronde sans message) rend [v <> 0xFFFFFFFF]

    [consA_seg_v], [consC_seg_v], [consC_ecall_sim_v] : [T8RoundSegCons.consA_seg], [consC_seg], [consC_ecall_sim] avec la valeur rendue
    par [sys_recv] quelconque ([nn]) au lieu de 0xFFFFFFFF ; la postcondition est [PostCav (C12 R) nn] (a0 = [nn]).
    [sim_msg_after_round] : de la reprise 0x3068 sans message ([PRSC], [NM], [SIMSC R]), de la ronde [sys_yield] puis [sys_recv] (faits
    de [consumer_round_nm]/[consumer_round_back]), si le second [sys_recv] rend [v], CompCert est dans l etat [C12 R] : [SIMSCm (C12 R) v]. *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run2 t8.T8Kernel t8.T8ExtConf t8.T8Rz t8.T8RzSeg t8.T8RzRun2 t8.T8RzRun3 t8.T8StepsRed t8.T8SegI t8.T8FirstSegC.
Require Import t8.T8RoundSim t8.T8RoundSimC.
Require Import t8.T8Consumer t8.T8Cons t8.T8RoundOk t8.T8RoundSegB t8.T8RoundSegCons t8.T8LinkLoopEqC t8.T8Conf.
Require Import t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkSegRz.
Require Import KCompile riscv.Platform.MetricRiscvMachine processor.PrivPlatform processor.KernelUSys riscv.Platform.FE310ExtSpec KHwInv KImageStat KImageBoot KImageEx.
Require Import processor.CsrSpec riscv.Spec.Machine t8.T8ConsRound t8.T8ConsSimRounds t8.T8ConsMsgSim.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Local Notation mach s := (getMachine (mpbase s)).

Section Sim2.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0.

Local Notation addrc := (laddr bmain 12312 (T8Consumer.code_main Hp) symaddr).

Theorem consA_seg_v (R : regset) (HR : R PC = Vptr bmain (Ptrofs.repr 4)) (nn : Int.int) :
  forall s, Rz s -> srel addrc R s -> mrel addrc (mC m0) s ->
    stepsSegsCZ addrc (toSegs (LLCA m0) ++ [(mC m0, ZToReg (Int.unsigned nn), recv_code)]) s (PostCav Hp m0 R nn).
Proof.
  destruct (T8Consumer.Consumer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  pose proof (sxosC Hp ls HLay Ha0 Hrange Hlen) as sx.
  intros s Hz S0 M0.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  unfold LLCA, toSegs. cbn [map app fst snd].
  assert (A1 : ops_ok (ge Hp) addrc symtab R (Paddiw X10 X0 (Int.repr 1))) by exact (ch4 Hp R).
  assert (A2 : exec_instr (ge Hp) (fmain Hp) (Paddiw X10 X0 (Int.repr 1)) R (mC m0) = Next (C5 R) (mC m0)) by exact (cs4 Hp m0 R).
  refine (sx 4 R (mC m0) (Paddiw X10 X0 (Int.repr 1)) _ (C5 R) (mC m0) _ (PostCav Hp m0 R nn) HR ltac:(lia) eq_refl (or_introl A1)
            ltac:(vm_compute; reflexivity) A2 _ s Hz S0 M0).
  intros s1 Hz1 S1 M1.
  assert (B0 : (C5 R) PC = Vptr bmain (Ptrofs.repr 5)) by exact (CPC5 Hp R HR).
  assert (B1 : ops_ok (ge Hp) addrc symtab (C5 R) (Pjal_s 1%positive signature_main)) by exact (ch5 Hp R).
  assert (B2 : exec_instr (ge Hp) (fmain Hp) (Pjal_s 1%positive signature_main) (C5 R) (mC m0) = Next (C6 Hp R) (mC m0)) by exact (cs5 Hp m0 R).
  refine (sx 5 (C5 R) (mC m0) (Pjal_s 1%positive signature_main) _ (C6 Hp R) (mC m0) _ (PostCav Hp m0 R nn) B0 ltac:(lia) eq_refl (or_introl B1)
            ltac:(vm_compute; reflexivity) B2 _ s1 Hz1 S1 M1).
  intros s2 Hz2 S2 M2.
  refine (sim_xor_z (fmain Hp) bmain 12312 symaddr (C6 Hp R) (mC m0) brecv (Ptrofs.repr 6) nn _ (PostCav Hp m0 R nn)
            (CPC6 Hp R) (CX1_6 Hp R HR) _ _ _ s2 Hz2 S2 M2).
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code (fmain Hp)) symaddr bmain 6) with (addrc bmain 6).
    rewrite (addr_main6 Hp). unfold M32. lia.
  - rewrite (ptrofs_uns_repr Hp 6) by (unfold M32; lia). change (laddr bmain 12312 (fn_code (fmain Hp)) symaddr bmain 6) with (addrc bmain 6).
    rewrite (addr_main6 Hp). reflexivity.
  - intros s3 Hz3 S3 M3. exact (conj S3 (conj M3 Hz3)).
Qed.

Theorem consC_seg_v (R : regset) (HR : R PC = Vptr bmain (Ptrofs.repr 4)) (nn : Int.int) :
  forall s, Rz s -> srel addrc (C11 Hp R) s -> mrel addrc (mC m0) s ->
    stepsSegsCZ addrc (toSegs (LLCC m0) ++ [(mC m0, ZToReg (Int.unsigned nn), recv_code)]) s (PostCav Hp m0 (C12 Hp R) nn).
Proof.
  destruct (T8Consumer.Consumer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  pose proof (sxosC Hp ls HLay Ha0 Hrange Hlen) as sx.
  intros s Hz S0 M0.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  assert (A1 : ops_ok (ge Hp) addrc symtab (C11 Hp R) (Pj_l 9%positive)) by exact (ch14 Hp R).
  assert (A2 : exec_instr (ge Hp) (fmain Hp) (Pj_l 9%positive) (C11 Hp R) (mC m0) = Next (C12 Hp R) (mC m0)) by exact (cs14 Hp m0 R).
  unfold LLCC. cbn [toSegs app map fst snd].
  refine (sx 14 (C11 Hp R) (mC m0) (Pj_l 9%positive) _ (C12 Hp R) (mC m0) _ (PostCav Hp m0 (C12 Hp R) nn) (CPC11 Hp R) ltac:(lia) eq_refl (or_introl A1)
            ltac:(vm_compute; reflexivity) A2 _ s Hz S0 M0).
  intros s1 Hz1 S1 M1.
  exact (consA_seg_v (C12 Hp R) (CPC12 Hp R) nn s1 Hz1 S1 M1).
Qed.

Theorem consC_ecall_sim_v (R : regset) (HR : R PC = Vptr bmain (Ptrofs.repr 4)) (nn : Int.int) :
  forall s, Rz s -> srel addrc (C11 Hp R) s -> mrel addrc (mC m0) s -> alz s ->
  Rz (redR (Addi 17 0 2) (redR (Addi 11 0 (-1)) (fredR (concat LICC) s))) /\
  forall s1, ecall_contract_at addrc (mC m0) (redR (Addi 17 0 2) (redR (Addi 11 0 (-1)) (fredR (concat LICC) s))) (ZToReg (Int.unsigned nn)) s1 ->
    T8Sim.step (Addi 10 11 0) s1 (fun s2 => T8Sim.step (Jalr 0 1 0) s2 (PostCav Hp m0 (C12 Hp R) nn)).
Proof.
  intros s Hz S0 M0 Hal.
  pose proof (consC_seg_v R HR nn s Hz S0 M0) as H.
  assert (Hok : ok_redR (concat LICC) s).
  { apply ok_redR_alz; [|exact Hal]. unfold LICC, LICA. cbn [concat app]. repeat constructor; cbn [allowed rf]; repeat split; try reflexivity; lia. }
  rewrite (stepsSegsCZ_R_app addrc (LLCC m0) _ s _ (okLR_of_concat (map snd (LLCC m0)) s Hok)) in H.
  change (concat (map snd (LLCC m0))) with (concat LICC) in H.
  cbn [stepsSegsCZ recv_code stepsEcZ] in H.
  rewrite step_addi in H. cbv beta in H. rewrite step_addi in H. cbv beta in H.
  exact H.
Qed.

(** De la reprise 0x3068 sans message jusqu a la reprise 0x3068 avec le message [v] : CompCert passe de [R] a [C12 R]. *)
Lemma sim_msg_after_round (R : regset) cs (v : Int.int) s2 mid s4 :
  PRSC cs 0x3068 0x3030 s2 -> NM s2 -> SIMSC Hp m0 R s2 ->
  ECONC 0x3074 0x304c (fredR Lcnm (reduce (mach s2))) mid -> PRSC cs 0x3078 0x304c mid ->
  PRSC cs 0x3068 0x3030 s4 -> ECONC 0x3064 0x3030 (fredR Lcback (reduce (mach mid))) s4 ->
  getReg (RiscvMachine.getRegs (mach s4)) 11 = ZToReg (Int.unsigned v) ->
  SIMSCm Hp m0 (C12 Hp R) v s4.
Proof.
  intros HP HN (HR & S6 & M6 & Z6) Ey Pm H4 Es Hv.
  destruct (prsc_regs _ _ _ _ HP) as (Hpc2 & H12).
  destruct (prsc_regs _ _ _ _ Pm) as (Hpcm & H1m).
  destruct (prsc_regs _ _ _ _ H4) as (Hpc4 & H14).
  set (u := reduce (mach s2)) in *.
  assert (HA1 : getr (redR (Addi 10 11 0) u) 1 = ZToReg 0x3030) by (rewrite x1_addi10; exact H12).
  assert (HpcA : pc (redR (Jalr 0 1 0) (redR (Addi 10 11 0) u)) = ZToReg 0x3030) by exact (pc_jalr_redRC _ 0x3030 (or_introl eq_refl) HA1).
  assert (HalA : alz (redR (Jalr 0 1 0) (redR (Addi 10 11 0) u))) by (exists 0x3030; split; [exact HpcA | reflexivity]).
  assert (S6' : srel addrc (C7 Hp R) (redR (Jalr 0 1 0) (redR (Addi 10 11 0) u))).
  { exact (proj1 ((proj1 (PostCa_C7 Hp m0 R _)) (conj S6 (conj M6 Z6)))). }
  destruct (econc_mC Hp m0 Hm0 _ _ _ _ Ey) as (m2y & mc2y & h2y & Emid & Cy).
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
  destruct (econc_mC Hp m0 Hm0 _ _ _ _ Es) as (m2s & mc2s & h2s & E4 & Cs).
  assert (Emach4 : mach s4 = m2s) by (rewrite E4; reflexivity).
  rewrite (fredR_Lcback (reduce m2y)) in Cs.
  rewrite Emach4 in Hv. rewrite Hv in Cs.
  destruct (consC_ecall_sim_v R HR v _ Z2 S2 M2 HalB) as (_ & Hs2).
  pose proof (Hs2 (reduce m2s) Cs) as Hf.
  rewrite (step_redS_one (Addi 10 11 0) (reduce m2s) _ I) in Hf. cbv beta in Hf.
  change (redS (Addi 10 11 0) (reduce m2s)) with (redR (Addi 10 11 0) (reduce m2s)) in Hf.
  rewrite Emach4 in H14.
  assert (HB1 : getr (redR (Addi 10 11 0) (reduce m2s)) 1 = ZToReg 0x3030) by (rewrite x1_addi10; exact H14).
  rewrite (step_jalr_redRC _ 0x3030 (or_introl eq_refl) HB1) in Hf.
  unfold SIMSCm. rewrite <- Emach4 in Hf.
  exact (conj (CPC12 Hp R) Hf).
Qed.

End Sim2.

Print Assumptions consC_ecall_sim_v.
Print Assumptions sim_msg_after_round.
