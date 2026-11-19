(** * T8 : les rondes réelles du producteur suivent la simulation de CompCert

    [SIMS S i s2] : à la reprise [s2] qui suit un [ecall] de [sys_send], l'état de CompCert est [S] ([Inv i S]) et l'état réduit
    réel [u = reduce (machine de s2)], après le [jalr] de retour ([redR (Jalr 0 1 0) u], [pc = 0x2048]), est en relation avec lui :
    [PostA S i] ([srel (T6 S i)], [mrel mD], [Rz]).
    [round_sim] : une ronde réelle ([round_full_con]) conserve [SIMS] : le contrat du noyau à l'[ecall] de [sys_yield] puis à celui de
    [sys_send] (états [s_e] de [ECON], égaux aux états de la simulation par [T8LinkLoopEq]) est celui qu'attendent
    [loop_yield_ecall_sim_n/_w] et [loop_resume_send_sim] ([T8RoundSegB], [T8RoundSegC]) ; [loop_rounds_sim] : [n] rondes.
    Reste, hors de ce fichier : [SIMS Q6 0] à la première reprise (le premier [ecall] vient du segment de démarrage, [T8FirstSeg]). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Kernel t8.T8ExtConf t8.T8Rz t8.T8RzSeg t8.T8StepsRed t8.T8RoundSim.
Require Import t8.T8Producer t8.T8Prod t8.T8RoundOk t8.T8RoundSeg t8.T8RoundSegB t8.T8RoundSegC t8.T8ConfRun t8.T8LinkLoopEq.
Require Import t8.T8LoopRound t8.T8RoundGen t8.T8RoundCon.
Require Import KCompile riscv.Platform.MetricRiscvMachine processor.PrivPlatform processor.KernelUSys riscv.Platform.FE310ExtSpec KHwInv KImageStat KImageBoot KImageEx.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Local Notation mach s := (getMachine (mpbase s)).

Lemma prs_regs cs e x1 k s : PRS cs e x1 k s ->
  pc (reduce (mach s)) = ZToReg e /\ getr (reduce (mach s)) 8 = ZToReg k /\ getr (reduce (mach s)) 1 = ZToReg x1.
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & Es & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp & H8 & H1).
  subst s. exact (conj Hp (conj H8 H1)).
Qed.

Lemma step_jalr_redR (s : st) (a : Z) (Ha : a = 0x2048 \/ a = 0x206c) (H1 : getr s 1 = ZToReg a) (P : st -> Prop) :
  T8Sim.step (Jalr 0 1 0) s P = P (redR (Jalr 0 1 0) s).
Proof.
  unfold redR. apply step_jalr0_gen.
  rewrite (jv_const s a Ha H1), unsigned_zreg. destruct Ha as [-> | ->]; vm_compute; reflexivity.
Qed.

Lemma pc_jalr_redR (s : st) (a : Z) (Ha : a = 0x2048 \/ a = 0x206c) (H1 : getr s 1 = ZToReg a) :
  pc (redR (Jalr 0 1 0) s) = ZToReg a.
Proof. cbn [redR pc]. exact (jv_const s a Ha H1). Qed.

Section Sim.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.

Definition SIMS (S : regset) (i : Z) (s2 : MPrivMachine) : Prop :=
  Inv i S /\ PostA Hp m0 S i (redR (Jalr 0 1 0) (reduce (mach s2))).

Definition Snext (S : regset) (i : Z) : regset :=
  if Z.eq_dec i 19 then Y3 Hp (W12 (T9 Hp S 19)) else Y3 Hp (N12 (T9 Hp S i)).

Theorem round_sim (S : regset) (i : Z) (Hi : 0 <= i <= 19) cs s2 :
  PRS cs 0x2078 0x2048 i s2 -> SIMS S i s2 ->
  runsToNonDet.runsTo XS s2 (fun s4 => PRS cs 0x2078 0x2048 (nxt i) s4 /\ SIMS (Snext S i) (nxt i) s4).
Proof.
  intros HP (HI & S6 & M6 & Z6).
  eapply runsToNonDet.runsTo_weaken; [exact (round_full_con cs i Hi s2 HP)|].
  intros s4 (H4 & mid & Ey & Pm & Es).
  destruct (prs_regs _ _ _ _ _ HP) as (Hpc2 & H82 & H12).
  destruct (prs_regs _ _ _ _ _ Pm) as (Hpcm & H8m & H1m).
  destruct (prs_regs _ _ _ _ _ H4) as (Hpc4 & H84 & H14).
  refine (conj H4 _).
  set (u := reduce (mach s2)) in *.
  set (u' := reduce (mach mid)) in *.
  set (u'' := reduce (mach s4)) in *.
  assert (Hpcs : pc (redR (Jalr 0 1 0) u) = ZToReg 0x2048) by exact (pc_jalr_redR u 0x2048 (or_introl eq_refl) H12).
  destruct (econ_mD Hp m0 Hm0 _ _ _ _ _ Ey) as (m2y & mc2y & h2y & mey & Emid & _ & _ & _ & _ & Cy).
  destruct (econ_mD Hp m0 Hm0 _ _ _ _ _ Es) as (m2s & mc2s & h2s & mes & E4 & _ & _ & _ & _ & Cs).
  assert (Emach : mach mid = m2y) by (rewrite Emid; reflexivity).
  assert (Emach4 : mach s4 = m2s) by (rewrite E4; reflexivity).
  (* l'ecall de sys_yield *)
  assert (Hyield : exists R, T8Sim.step (Jalr 0 1 0) u' (PostB Hp m0 R) /\
                    (R = N12 (T9 Hp S i) /\ i <= 18 /\ Inv (i + 1) (Y3 Hp R) /\ R PC = Vptr bmain (Ptrofs.repr 20) /\ nxt i = i + 1
                     \/ R = W12 (T9 Hp S i) /\ i = 19 /\ Inv 0 (Y3 Hp R) /\ R PC = Vptr bmain (Ptrofs.repr 20) /\ nxt i = 0)).
  { destruct (Z.eq_dec i 19) as [E19 | N19].
    - destruct (loop_yield_ecall_sim_w Hp m0 Hm0 S i HI Hi E19 (getReg (RiscvMachine.getRegs m2y) 11) (redR (Jalr 0 1 0) u) Z6 S6 M6 Hpcs) as (_ & Hs).
      exists (W12 (T9 Hp S i)). refine (conj _ (or_intror (conj eq_refl (conj E19 (conj (inv_next_w Hp S i HI E19) (conj (WPC12 Hp _) _)))))).
      + apply Hs. rewrite E19 in *. pose proof (Cy) as Cy'. unfold u' in *. rewrite Emach.
        replace (fredR (Lsr (Z.eqb i 19)) u) with (redR (Addi 17 0 0) (fredR (concat LIBw) (redR (Jalr 0 1 0) u))) in Cy.
        * exact Cy.
        * rewrite E19. exact (fredR_Lsr_true u).
      + rewrite E19. reflexivity.
    - destruct (loop_yield_ecall_sim_n Hp m0 Hm0 S i HI Hi ltac:(lia) (getReg (RiscvMachine.getRegs m2y) 11) (redR (Jalr 0 1 0) u) Z6 S6 M6 Hpcs) as (_ & Hs).
      assert (H18 : i <= 18) by lia.
      exists (N12 (T9 Hp S i)). refine (conj _ (or_introl (conj eq_refl (conj H18 (conj (inv_next_n Hp S i HI H18) (conj (NPC12 (T9 Hp S i)) _)))))).
      + apply Hs. unfold u'. rewrite Emach.
        replace (fredR (Lsr (Z.eqb i 19)) u) with (redR (Addi 17 0 0) (fredR (concat LIBn) (redR (Jalr 0 1 0) u))) in Cy.
        * exact Cy.
        * rewrite (proj2 (Z.eqb_neq i 19) N19). exact (fredR_Lsr_false u).
      + unfold nxt. rewrite (proj2 (Z.eqb_neq i 19) N19). reflexivity. }
  destruct Hyield as (R & Hstep & Hcase).
  rewrite (step_jalr_redR u' 0x206c (or_intror eq_refl) H1m) in Hstep.
  destruct Hstep as (S2 & M2 & Z2).
  assert (Hpcu : pc (redR (Jalr 0 1 0) u') = ZToReg 0x206c) by exact (pc_jalr_redR u' 0x206c (or_intror eq_refl) H1m).
  destruct Hcase as [(ER & Hi18 & HIn & HRPC & Hn) | (ER & Hi19 & HIw & HRPC & Hn)].
  - destruct (loop_resume_send_sim Hp m0 Hm0 R (i + 1) HRPC HIn ltac:(lia) (getReg (RiscvMachine.getRegs m2s) 11) (redR (Jalr 0 1 0) u') Z2 S2 M2 Hpcu) as (_ & Hs).
    assert (ES : Snext S i = Y3 Hp R) by (subst R; unfold Snext; destruct (Z.eq_dec i 19) as [E | N]; [exfalso; lia | reflexivity]).
    rewrite ES. unfold SIMS. rewrite Hn. refine (conj HIn _).
    pose proof (Hs) as Hs'.
    assert (Hc : ecall_contract_at (laddr bmain 8216 (T8Producer.code_main Hp) symaddr) (mD m0)
                   (redR (Addi 17 0 1) (fredR (concat LIR) (redR (Jalr 0 1 0) u'))) (getReg (RiscvMachine.getRegs m2s) 11) u'').
    { unfold u''. rewrite Emach4. replace (fredR Lyr (reduce (mach mid))) with (redR (Addi 17 0 1) (fredR (concat LIR) (redR (Jalr 0 1 0) (reduce (mach mid))))) in Cs.
      - exact Cs.
      - exact (fredR_Lyr _). }
    pose proof (Hs u'' Hc) as Hf. rewrite (step_jalr_redR u'' 0x2048 (or_introl eq_refl) H14) in Hf. exact Hf.
  - destruct (loop_resume_send_sim Hp m0 Hm0 R 0 HRPC HIw ltac:(lia) (getReg (RiscvMachine.getRegs m2s) 11) (redR (Jalr 0 1 0) u') Z2 S2 M2 Hpcu) as (_ & Hs).
    assert (ES : Snext S i = Y3 Hp R) by (subst R; unfold Snext; destruct (Z.eq_dec i 19) as [E | N]; [rewrite E; reflexivity | exfalso; exact (N Hi19)]).
    rewrite ES. unfold SIMS. rewrite Hn. refine (conj HIw _).
    assert (Hc : ecall_contract_at (laddr bmain 8216 (T8Producer.code_main Hp) symaddr) (mD m0)
                   (redR (Addi 17 0 1) (fredR (concat LIR) (redR (Jalr 0 1 0) u'))) (getReg (RiscvMachine.getRegs m2s) 11) u'').
    { unfold u''. rewrite Emach4. replace (fredR Lyr (reduce (mach mid))) with (redR (Addi 17 0 1) (fredR (concat LIR) (redR (Jalr 0 1 0) (reduce (mach mid))))) in Cs.
      - exact Cs.
      - exact (fredR_Lyr _). }
    pose proof (Hs u'' Hc) as Hf. rewrite (step_jalr_redR u'' 0x2048 (or_introl eq_refl) H14) in Hf. exact Hf.
Qed.

Theorem loop_rounds_sim cs n : forall (S : regset) k, 0 <= k <= 19 -> forall s2,
  PRS cs 0x2078 0x2048 k s2 -> SIMS S k s2 ->
  runsToNonDet.runsTo XS s2 (fun s => PRS cs 0x2078 0x2048 (nxtn n k) s /\ exists S', SIMS S' (nxtn n k) s).
Proof.
  induction n as [|n IH]; intros S k Hk s2 HP HS.
  - cbn. apply runsToNonDet.runsToDone. exact (conj HP (ex_intro _ S HS)).
  - cbn. eapply runsToNonDet.runsTo_trans; [exact (round_sim S k Hk cs s2 HP HS)|].
    intros mid (Hm & HS').
    exact (IH (Snext S k) (nxt k) (nxt_range k Hk) mid Hm HS').
Qed.

(** Du premier état de reprise (après le premier [ecall]), où la simulation est en [Q6 0] ([PostF_PostA]), à tous les tours. *)
Theorem producer_sim_rounds cs n s2 :
  PRS cs 0x2078 0x2048 0 s2 -> PostA Hp m0 Q6 0 (redR (Jalr 0 1 0) (reduce (mach s2))) ->
  runsToNonDet.runsTo XS s2 (fun s => PRS cs 0x2078 0x2048 (nxtn n 0) s /\ exists S', SIMS S' (nxtn n 0) s).
Proof.
  intros HP HA. refine (loop_rounds_sim cs n Q6 0 ltac:(lia) s2 HP (conj _ HA)).
  first [exact (Inv_Q6 Hp m0 Hm0) | exact (Inv_Q6 Hp) | exact (Inv_Q6 Hp m0) | exact Inv_Q6].
Qed.

End Sim.

Print Assumptions step_jalr_redR.
Print Assumptions round_sim.
Print Assumptions loop_rounds_sim.
Print Assumptions producer_sim_rounds.
