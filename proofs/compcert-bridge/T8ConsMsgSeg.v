(** * T8 : segment du consommateur avec message, de la reprise après [sys_recv] au [sw] vers le port de sortie (exclu)

    Jumeau de [T8LinkConsLoop.segment_cons_nm] pour le chemin où [sys_recv] rend [a1 = v <> 0xFFFFFFFF].  De la reprise (pc 0x3068,
    [x1 = 0x3030], [x11 = v]) : 7 pas ([Addi 10 11 0], [Jalr 0 1 0], [Addi 31 0 -1], [Beq 10 31 20] non pris, [Lui 11 0x10012000],
    [Addi 11 11 12], [Slli 12 10 16]) ; le pc vaut 0x3044 : le [sw x12 0(x11)] (port 0x1001200c) n'est PAS exécuté.  Aucun accès
    mémoire.  Registres atteints : [x10 = v], [x11 = 0x1001200c], [x12 = v << 16], [x31 = -1], [x1 = 0x3030].
    [segment_cons_msg] : même forme que [segment_cons_nm] ([det_run], [ModeChain], [code_invC], [Rpm], [Rz]) ; l'état réduit est
    [fold_left redCM Lcmsg (reduce b)] ([redCM] : [redR] plus [Lui] et [Slli]). *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives riscv.Utility.Encode.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.KernelUT processor.KernelSaves processor.KernelProg
  processor.CsrSpec processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8Rz t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv4
  t8.T8LinkPrivG t8.T8LinkPrivG2 t8.T8LinkPriv6 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkCrt0 t8.T8Link t8.T8LinkStart3 t8.T8LinkSegProd3
  t8.T8LinkSegCons t8.T8LinkSegMain t8.T8LinkSegMain2 t8.T8LinkSegMain3 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7
  t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8LinkSegModes t8.T8LinkSegRz
  t8.T8LinkLoop1 t8.T8LinkConsB t8.T8LinkConsC1 t8.T8LinkConsC2 t8.T8LinkConsC3 t8.T8RoundSim t8.T8RoundSimC t8.T8LinkConsLoop.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Arguments det_run : simpl never.

(** La liste des 7 instructions et son réducteur : [redR] plus [Lui] et [Slli]. *)
Definition Lcmsg : list InstructionI :=
  [Addi 10 11 0; Jalr 0 1 0; Addi 31 0 (-1); Beq 10 31 20; Lui 11 0x10012000; Addi 11 11 12; Slli 12 10 16].

Definition redCM (i : InstructionI) (s : st) : st :=
  match i with
  | Lui rd imm => adv (setr s rd (ZToReg imm))
  | Slli rd a sh => adv (setr s rd (Utility.sll (getr s a) sh))
  | _ => redR i s
  end.

Section ConsMsgStep.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Local Ltac ns := unfold leakage_of_instr; cbv [ExecuteI.execute]; cbn;
    repeat first [ exact I | split | intros ? | (match goal with |- uses_nostore (if ?c then _ else _) => destruct c; cbn [uses_nostore nostore snd] end) ].

  Lemma ns_exec_lui rd imm : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Lui rd imm)).
  Proof. ns. Qed.
  Lemma ns_leak_lui rd imm : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Lui rd imm))).
  Proof. ns. Qed.
  Lemma ns_exec_slli rd a sh : uses_nostore (@ExecuteI.execute Mt W _ _ _ _ (Slli rd a sh)).
  Proof. ns. Qed.
  Lemma ns_leak_slli rd a sh : uses_nostore (leakage_of_instr (Machine.getRegister : Z -> Mt W) (IInstruction (Slli rd a sh))).
  Proof. ns. Qed.

  Theorem lui_stepC Dom cs md (mem0 : Mem) xa0 rd imm a s (mp : MPrivMachine) :
    0 <= rd < 32 ->
    0x3000 <= a -> a + 4 <= 0x4000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_invC mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Lui rd imm) ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_invC mem0 xa0 mp' /\
      Rpm Dom cs md (start (adv (setr s rd (ZToReg imm)))) mp'.
  Proof.
    intros H1 Hlo Hhi Hpc R Hinv HF.
    refine (one_stepC Dom cs md mem0 xa0 (Lui rd imm) a s _ mp Hlo Hhi Hpc R Hinv HF
              (leakP_lui Dom cs md rd imm (start s)) (ns_leak_lui rd imm) (ns_exec_lui rd imm) _).
    apply stepGP_lui; [exact H1 | rewrite step_lui; reflexivity].
  Qed.

  Theorem slli_stepC Dom cs md (mem0 : Mem) xa0 rd ra sh a s (mp : MPrivMachine) :
    0 <= rd < 32 -> 0 <= ra < 32 ->
    0x3000 <= a -> a + 4 <= 0x4000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_invC mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Slli rd ra sh) ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_invC mem0 xa0 mp' /\
      Rpm Dom cs md (start (adv (setr s rd (Utility.sll (getr s ra) sh)))) mp'.
  Proof.
    intros H1 H2 Hlo Hhi Hpc R Hinv HF.
    refine (one_stepC Dom cs md mem0 xa0 (Slli rd ra sh) a s _ mp Hlo Hhi Hpc R Hinv HF
              (leakP_slli Dom cs md rd ra sh (start s)) (ns_leak_slli rd ra sh) (ns_exec_slli rd ra sh) _).
    apply stepGP_slli; [exact H1 | exact H2 | rewrite step_slli; reflexivity].
  Qed.
End ConsMsgStep.

Section ConsMsg.
  Context {mmio_spec : MMIOSpec}.

  Theorem segment_cons_msg (b : RiscvMachine.RiscvMachine) c h mc (v : W)
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP1)
    (Hpc : RiscvMachine.getPc b = pcZ 0x3068)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4))
    (H1 : getr (reduce b) 1 = ZToReg 0x3030) (H11 : getr (reduce b) 11 = v)
    (Hv : Utility.reg_eqb v (ZToReg (-1)) = false) :
    exists mp' s', det_run interp_action_priv (runN 7) (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) tt mp' /\
      ModeChain User 7 (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) /\
      code_invC (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp' /\
      Rpm DomU (of_hw h) User (start s') mp' /\ pc s' = ZToReg 0x3044 /\ getr s' 10 = v /\
      getr s' 11 = ZToReg 0x1001200c /\ getr s' 12 = Utility.sll v 16 /\ getr s' 31 = ZToReg (-1) /\
      getr s' 1 = ZToReg 0x3030 /\ Rz s' /\ s' = fold_left (fun s i => redCM i s) Lcmsg (reduce b).
  Proof.
    set (mp0 := mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User).
    set (xa := RiscvMachine.getXAddrs b).
    pose proof HU as HU'. destruct HU' as (_ & _ & Hpmp & _).
    destruct (start_rm b c xa h HU) as (Rm0 & HRz0).
    assert (Hst : start (reduce b) = reduce b).
    { unfold start, reduce. cbn [pc]. rewrite <- Hnpc. reflexivity. }
    assert (Rp : Rpm DomU (of_hw h) User (start (reduce b)) mp0).
    { rewrite Hst. refine (conj Rm0 (conj eq_refl eq_refl)). }
    assert (Hpcs : pc (reduce b) = ZToReg 0x3068) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    assert (Hinv0 : code_invC (RiscvMachine.getMem b) xa mp0)
      by (split; [intros a _; reflexivity | intros a _ H; exact H]).
    set (s := reduce b) in *.
    (* Addi 10 11 0 *)
    set (lA := [Addi 10 11 0]).
    assert (HlA : all_rf lA) by (cbn; repeat split; lia).
    destruct (straight_lineC DomU (of_hw h) User (RiscvMachine.getMem b) xa lA 0x3068 s mp0 HlA ltac:(lia) ltac:(cbn; lia) Hpcs Rp Hinv0
                (conj (uenv_cons_fetchok b c xa h HU Hc 26 (Addi 10 11 0) eq_refl ltac:(lia)) I))
      as (mpA & HdA & HiA & RA & HMA).
    set (sA := run_red lA s) in *.
    assert (HpcA : pc sA = ZToReg 0x306c) by (subst sA lA; cbn [run_red fold_left red]; rewrite pc_adv, pc_setr, Hpcs, zadd_zreg; reflexivity).
    assert (H10A : getr sA 10 = v).
    { subst sA lA. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite H11. exact (add_zero_r v). }
    assert (H1A : getr sA 1 = ZToReg 0x3030) by (subst sA lA; cbn [run_red fold_left red]; rewrite gs_other by lia; exact H1).
    assert (HzA : Rz sA) by (subst sA; exact (Rz_run_red lA s HlA HRz0)).
    (* Jalr 0 1 0 *)
    assert (Hal : Zmod.unsigned (getr sA 1) mod 4 = 0).
    { rewrite H1A, unsigned_zreg. rewrite (Z.mod_small 0x3030 4294967296) by lia. reflexivity. }
    destruct (jalr0_stepC DomU (of_hw h) User (RiscvMachine.getMem b) xa 1 0x306c sA mpA ltac:(lia) ltac:(lia) ltac:(lia) HpcA RA HiA
                (uenv_cons_fetchok b c xa h HU Hc 27 (Jalr 0 1 0) eq_refl ltac:(lia)) Hal)
      as (mpJ & HdJ & HiJ & RJ).
    set (sJ := mkst (regs sA) (getr sA 1) (getr sA 1)) in *.
    assert (HpcJ : pc sJ = ZToReg 0x3030) by (subst sJ; cbn [pc]; exact H1A).
    assert (H10J : getr sJ 10 = v) by (subst sJ; rewrite getr_mkst; exact H10A).
    assert (H1J : getr sJ 1 = ZToReg 0x3030) by (subst sJ; rewrite getr_mkst; exact H1A).
    assert (HzJ : Rz sJ) by (subst sJ; exact (Rz_mkst _ _ _ HzA)).
    (* Addi 31 0 -1 *)
    set (lB := [Addi 31 0 (-1)]).
    assert (HlB : all_rf lB) by (cbn; repeat split; lia).
    destruct (straight_lineC DomU (of_hw h) User (RiscvMachine.getMem b) xa lB 0x3030 sJ mpJ HlB ltac:(lia) ltac:(cbn; lia) HpcJ RJ HiJ
                (conj (uenv_cons_fetchok b c xa h HU Hc 12 (Addi 31 0 (-1)) eq_refl ltac:(lia)) I))
      as (mpB & HdB & HiB & RB & HMB).
    set (sB := run_red lB sJ) in *.
    assert (HpcB : pc sB = ZToReg 0x3034) by (subst sB lB; cbn [run_red fold_left red]; rewrite pc_adv, pc_setr, HpcJ, zadd_zreg; reflexivity).
    assert (H31B : getr sB 31 = ZToReg (0 + -1)).
    { subst sB lB. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite getr_zero, zadd_zreg. reflexivity. }
    assert (H10B : getr sB 10 = v) by (subst sB lB; cbn [run_red fold_left red]; rewrite gs_other by lia; exact H10J).
    assert (H1B : getr sB 1 = ZToReg 0x3030) by (subst sB lB; cbn [run_red fold_left red]; rewrite gs_other by lia; exact H1J).
    assert (HzB : Rz sB) by (subst sB; exact (Rz_run_red lB sJ HlB HzJ)).
    (* Beq 10 31 20 : non pris (v <> -1) *)
    assert (Hneq : Utility.reg_eqb (getr sB 10) (getr sB 31) = false).
    { rewrite H10B, H31B. change (0 + -1) with (-1). exact Hv. }
    assert (HalQ : Utility.reg_eqb (getr sB 10) (getr sB 31) = true -> Zmod.unsigned (Utility.add (pc sB) (ZToReg 20)) mod 4 = 0).
    { intros H. rewrite Hneq in H. discriminate H. }
    destruct (beq_stepC DomU (of_hw h) User (RiscvMachine.getMem b) xa 10 31 20 0x3034 sB mpB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HpcB RB HiB
                (uenv_cons_fetchok b c xa h HU Hc 13 (Beq 10 31 20) eq_refl ltac:(lia)) HalQ)
      as (mpQ & HdQ & HiQ & RQ).
    rewrite Hneq in RQ.
    set (sQ := adv sB) in *.
    assert (HpcQ : pc sQ = ZToReg 0x3038) by (subst sQ; rewrite pc_adv, HpcB, zadd_zreg; reflexivity).
    assert (H10Q : getr sQ 10 = v) by (subst sQ; exact H10B).
    assert (H31Q : getr sQ 31 = ZToReg (-1)) by (subst sQ; change (getr (adv sB) 31 = ZToReg (-1)); unfold adv; rewrite getr_mkst; rewrite H31B; reflexivity).
    assert (H1Q : getr sQ 1 = ZToReg 0x3030) by (subst sQ; unfold adv; rewrite getr_mkst; exact H1B).
    assert (HzQ : Rz sQ) by (subst sQ; unfold adv; exact (Rz_mkst _ _ _ HzB)).
    (* Lui 11 0x10012000 *)
    destruct (lui_stepC DomU (of_hw h) User (RiscvMachine.getMem b) xa 11 0x10012000 0x3038 sQ mpQ ltac:(lia) ltac:(lia) ltac:(lia) HpcQ RQ HiQ
                (uenv_cons_fetchok b c xa h HU Hc 14 (Lui 11 0x10012000) eq_refl ltac:(lia)))
      as (mpL & HdL & HiL & RL).
    set (sL := adv (setr sQ 11 (ZToReg 0x10012000))) in *.
    assert (HpcL : pc sL = ZToReg 0x303c) by (subst sL; rewrite pc_adv, pc_setr, HpcQ, zadd_zreg; reflexivity).
    assert (H11L : getr sL 11 = ZToReg 0x10012000) by (subst sL; rewrite gs_same by lia; reflexivity).
    assert (H10L : getr sL 10 = v) by (subst sL; rewrite gs_other by lia; exact H10Q).
    assert (H31L : getr sL 31 = ZToReg (-1)) by (subst sL; rewrite gs_other by lia; exact H31Q).
    assert (H1L : getr sL 1 = ZToReg 0x3030) by (subst sL; rewrite gs_other by lia; exact H1Q).
    assert (HzL : Rz sL) by (subst sL; unfold adv; exact (Rz_mkst _ _ _ (Rz_setr _ 11 _ ltac:(lia) HzQ))).
    (* Addi 11 11 12 *)
    set (lD := [Addi 11 11 12]).
    assert (HlD : all_rf lD) by (cbn; repeat split; lia).
    destruct (straight_lineC DomU (of_hw h) User (RiscvMachine.getMem b) xa lD 0x303c sL mpL HlD ltac:(lia) ltac:(cbn; lia) HpcL RL HiL
                (conj (uenv_cons_fetchok b c xa h HU Hc 15 (Addi 11 11 12) eq_refl ltac:(lia)) I))
      as (mpD & HdD & HiD & RD & HMD).
    set (sD := run_red lD sL) in *.
    assert (HpcD : pc sD = ZToReg 0x3040) by (subst sD lD; cbn [run_red fold_left red]; rewrite pc_adv, pc_setr, HpcL, zadd_zreg; reflexivity).
    assert (H11D : getr sD 11 = ZToReg 0x1001200c).
    { subst sD lD. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite H11L, zadd_zreg. reflexivity. }
    assert (H10D : getr sD 10 = v) by (subst sD lD; cbn [run_red fold_left red]; rewrite gs_other by lia; exact H10L).
    assert (H31D : getr sD 31 = ZToReg (-1)) by (subst sD lD; cbn [run_red fold_left red]; rewrite gs_other by lia; exact H31L).
    assert (H1D : getr sD 1 = ZToReg 0x3030) by (subst sD lD; cbn [run_red fold_left red]; rewrite gs_other by lia; exact H1L).
    assert (HzD : Rz sD) by (subst sD; exact (Rz_run_red lD sL HlD HzL)).
    (* Slli 12 10 16 *)
    destruct (slli_stepC DomU (of_hw h) User (RiscvMachine.getMem b) xa 12 10 16 0x3040 sD mpD ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HpcD RD HiD
                (uenv_cons_fetchok b c xa h HU Hc 16 (Slli 12 10 16) eq_refl ltac:(lia)))
      as (mpS & HdS & HiS & RS).
    set (sS := adv (setr sD 12 (Utility.sll (getr sD 10) 16))) in *.
    exists mpS, sS.
    refine (conj _ (conj _ (conj HiS (conj RS (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _
               (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ HdA HdJ) HdB) HdQ) HdL) HdD) HdS).
    - pose proof (det_run_runN_app _ _ _ _ _ HdA HdJ) as D2.
      pose proof (det_run_runN_app _ _ _ _ _ D2 HdB) as D3.
      pose proof (det_run_runN_app _ _ _ _ _ D3 HdQ) as D4.
      pose proof (det_run_runN_app _ _ _ _ _ D4 HdL) as D5.
      pose proof (det_run_runN_app _ _ _ _ _ D5 HdD) as D6.
      exact (chain_seq User (1 + 1 + 1 + 1 + 1 + 1) 1 mp0 mpD D6
               (chain_seq User (1 + 1 + 1 + 1 + 1) 1 mp0 mpL D5
                  (chain_seq User (1 + 1 + 1 + 1) 1 mp0 mpQ D4
                     (chain_seq User (1 + 1 + 1) 1 mp0 mpB D3
                        (chain_seq User (1 + 1) 1 mp0 mpJ D2
                           (chain_seq User 1 1 mp0 mpA HdA HMA (chain_one User mpA (proj2 (proj2 RA))))
                           HMB)
                        (chain_one User mpB (proj2 (proj2 RB))))
                     (chain_one User mpQ (proj2 (proj2 RQ))))
                  HMD)
               (chain_one User mpD (proj2 (proj2 RD)))).
    - subst sS. rewrite pc_adv, pc_setr, HpcD, zadd_zreg. reflexivity.
    - subst sS. rewrite gs_other by lia. exact H10D.
    - subst sS. rewrite gs_other by lia. exact H11D.
    - subst sS. rewrite gs_same by lia. rewrite H10D. reflexivity.
    - subst sS. rewrite gs_other by lia. exact H31D.
    - subst sS. rewrite gs_other by lia. exact H1D.
    - subst sS. unfold adv. exact (Rz_mkst _ _ _ (Rz_setr _ 12 _ ltac:(lia) HzD)).
    - assert (EJ : redCM (Jalr 0 1 0) sA = sJ).
      { subst sJ. cbn [redCM redR]. rewrite (jv_constC sA 0x3030 (or_introl eq_refl) H1A), H1A. reflexivity. }
      assert (EA : redCM (Addi 10 11 0) s = sA) by reflexivity.
      assert (EB : redCM (Addi 31 0 (-1)) sJ = sB) by reflexivity.
      assert (EQ : redCM (Beq 10 31 20) sB = sQ).
      { subst sQ. cbn [redCM redR]. rewrite Hneq. reflexivity. }
      assert (EL : redCM (Lui 11 0x10012000) sQ = sL) by reflexivity.
      assert (ED : redCM (Addi 11 11 12) sL = sD) by reflexivity.
      assert (ES : redCM (Slli 12 10 16) sD = sS) by reflexivity.
      unfold Lcmsg. cbn [fold_left]. rewrite EA, EJ, EB, EQ, EL, ED, ES. reflexivity.
  Qed.
End ConsMsg.

Print Assumptions lui_stepC.
Print Assumptions slli_stepC.
Print Assumptions segment_cons_msg.
