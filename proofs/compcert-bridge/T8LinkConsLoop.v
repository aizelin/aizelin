(** * T8 : boucle du consommateur (chemin sans message), segments entre les [ecall]

    Le consommateur ([cons_prog] : [sys_recv] en 0x305c, [ecall] en 0x3064 ; [sys_yield] en 0x3070, [ecall] en 0x3074) :
    - [segment_cons_nm] : de la reprise après [sys_recv] (pc 0x3068 : [Addi 10 11 0] ; [x1 = 0x3030], [x11 = 0xFFFFFFFF] : pas de message)
      à l'[ecall] de [sys_yield] (0x3074) : 6 pas ([Addi 10 11 0], [Jalr 0 1 0], [Addi 31 0 -1], [Beq 10 31 20] pris, [Jal 1 40],
      [Addi 17 0 0]) ; [x17 = 0], [x1 = 0x304c].
    - [segment_cons_back] : de la reprise après [sys_yield] (pc 0x3078, [x1 = 0x304c]) à l'[ecall] de [sys_recv] (0x3064) : 6 pas
      ([Jalr 0 1 0], [Jal 0 -36], [Addi 10 0 0], [Jal 1 48], [Addi 11 0 -1], [Addi 17 0 2]) ; [x17 = 2], [x10 = 0], [x11 = 0xFFFFFFFF],
      [x1 = 0x3030].
    Aucun accès mémoire.  [ufetchable_ecall_cons_yield] : l'[ecall] de 0x3074 est lisible. *)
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
  t8.T8LinkLoop1 t8.T8LinkConsB t8.T8LinkConsC1 t8.T8LinkConsC2 t8.T8LinkConsC3 t8.T8RoundSim t8.T8RoundSimC.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Arguments det_run : simpl never.

Section ConsLoopStep.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  (** [jalr0_step] et [beq_step] de T8LinkLoop1 pour la région de code du consommateur ([code_invC], [0x3000, 0x4000)). *)
  Theorem jalr0_stepC Dom cs md (mem0 : Mem) xa0 rs a s (mp : MPrivMachine) :
    0 <= rs < 32 ->
    0x3000 <= a -> a + 4 <= 0x4000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_invC mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Jalr 0 rs 0) ->
    Zmod.unsigned (getr s rs) mod 4 = 0 ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_invC mem0 xa0 mp' /\
      Rpm Dom cs md (start (mkst (regs s) (getr s rs) (getr s rs))) mp'.
  Proof.
    intros H1 Hlo Hhi Hpc R Hinv HF Hal.
    refine (one_stepC Dom cs md mem0 xa0 (Jalr 0 rs 0) a s _ mp Hlo Hhi Hpc R Hinv HF
              (leakP_jalr Dom cs md 0 rs 0 (start s) H1) (ns_leak_jalr 0 rs 0) (ns_exec_jalr 0 rs 0) _).
    apply stepGP_jalr; [lia | exact H1 | rewrite step_jalr0 by exact Hal; reflexivity].
  Qed.

  Theorem beq_stepC Dom cs md (mem0 : Mem) xa0 ra rb imm a s (mp : MPrivMachine) :
    0 <= ra < 32 -> 0 <= rb < 32 ->
    0x3000 <= a -> a + 4 <= 0x4000 -> pc s = ZToReg a -> Rpm Dom cs md (start s) mp -> code_invC mem0 xa0 mp ->
    FetchOK cs md mem0 xa0 a (Beq ra rb imm) ->
    (Utility.reg_eqb (getr s ra) (getr s rb) = true -> Zmod.unsigned (Utility.add (pc s) (ZToReg imm)) mod 4 = 0) ->
    exists mp', det_run interp_action_priv (runN 1) mp tt mp' /\ code_invC mem0 xa0 mp' /\
      Rpm Dom cs md (start (if Utility.reg_eqb (getr s ra) (getr s rb)
                            then mkst (regs s) (Utility.add (pc s) (ZToReg imm)) (Utility.add (pc s) (ZToReg imm))
                            else adv s)) mp'.
  Proof.
    intros H1 H2 Hlo Hhi Hpc R Hinv HF Hal.
    refine (one_stepC Dom cs md mem0 xa0 (Beq ra rb imm) a s _ mp Hlo Hhi Hpc R Hinv HF
              (leakP_beq Dom cs md ra rb imm (start s) H1 H2) (ns_leak_beq ra rb imm) (ns_exec_beq ra rb imm) _).
    apply stepGP_beq; [exact H1 | exact H2 | rewrite step_beq by exact Hal; cbv beta; destruct (Utility.reg_eqb (getr s ra) (getr s rb)); reflexivity].
  Qed.
End ConsLoopStep.

Section ConsLoop.
  Context {mmio_spec : MMIOSpec}.

  Theorem segment_cons_nm (b : RiscvMachine.RiscvMachine) c h mc
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP1)
    (Hpc : RiscvMachine.getPc b = pcZ 0x3068)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4))
    (H1 : getr (reduce b) 1 = ZToReg 0x3030) (H11 : getr (reduce b) 11 = ZToReg (-1)) :
    exists mp' s', det_run interp_action_priv (runN 6) (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) tt mp' /\
      ModeChain User 6 (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) /\
      code_invC (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp' /\
      Rpm DomU (of_hw h) User (start s') mp' /\ pc s' = ZToReg 0x3074 /\ getr s' 17 = ZToReg 0 /\
      getr s' 1 = ZToReg 0x304c /\ Rz s' /\ s' = fredR Lcnm (reduce b).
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
    assert (H10A : getr sA 10 = ZToReg (-1 + 0)).
    { subst sA lA. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite H11, zadd_zreg. reflexivity. }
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
    assert (H10J : getr sJ 10 = ZToReg (-1 + 0)) by (subst sJ; rewrite getr_mkst; exact H10A).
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
    assert (H10B : getr sB 10 = ZToReg (-1 + 0)) by (subst sB lB; cbn [run_red fold_left red]; rewrite gs_other by lia; exact H10J).
    assert (HzB : Rz sB) by (subst sB; exact (Rz_run_red lB sJ HlB HzJ)).
    (* Beq 10 31 20 : pris *)
    assert (Heq : Utility.reg_eqb (getr sB 10) (getr sB 31) = true).
    { rewrite H10B, H31B. assert (E : (ZToReg (-1 + 0) : W) = ZToReg (0 + -1)) by (f_equal; lia). rewrite E. exact (Zmod.eqb_refl _). }
    assert (HalQ : Utility.reg_eqb (getr sB 10) (getr sB 31) = true -> Zmod.unsigned (Utility.add (pc sB) (ZToReg 20)) mod 4 = 0).
    { intros _. rewrite HpcB, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x3034 + 20) 4294967296) by lia. reflexivity. }
    destruct (beq_stepC DomU (of_hw h) User (RiscvMachine.getMem b) xa 10 31 20 0x3034 sB mpB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HpcB RB HiB
                (uenv_cons_fetchok b c xa h HU Hc 13 (Beq 10 31 20) eq_refl ltac:(lia)) HalQ)
      as (mpQ & HdQ & HiQ & RQ).
    rewrite Heq in RQ.
    set (sQ := mkst (regs sB) (Utility.add (pc sB) (ZToReg 20)) (Utility.add (pc sB) (ZToReg 20))) in *.
    assert (HpcQ : pc sQ = ZToReg 0x3048) by (subst sQ; cbn [pc]; rewrite HpcB, zadd_zreg; reflexivity).
    assert (HzQ : Rz sQ) by (subst sQ; exact (Rz_mkst _ _ _ HzB)).
    (* Jal 1 40 *)
    assert (HalR : Zmod.unsigned (Utility.add (pc sQ) (ZToReg 40)) mod 4 = 0).
    { rewrite HpcQ, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x3048 + 40) 4294967296) by lia. reflexivity. }
    destruct (jal_stepC DomU (of_hw h) User (RiscvMachine.getMem b) xa 1 40 0x3048 sQ mpQ ltac:(lia) ltac:(lia) ltac:(lia) HpcQ RQ HiQ
                (uenv_cons_fetchok b c xa h HU Hc 18 (Jal 1 40) eq_refl ltac:(lia)) HalR)
      as (mpR & HdR & HiR & RR).
    set (sR := mkst (regs (setr sQ 1 (Utility.add (pc sQ) (ZToReg 4)))) (Utility.add (pc sQ) (ZToReg 40)) (Utility.add (pc sQ) (ZToReg 40))) in *.
    assert (HpcR : pc sR = ZToReg 0x3070) by (subst sR; cbn [pc]; rewrite HpcQ, zadd_zreg; reflexivity).
    assert (H1R : getr sR 1 = ZToReg 0x304c) by (subst sR; rewrite getr_mkstset_s by lia; rewrite HpcQ, zadd_zreg; reflexivity).
    assert (HzR : Rz sR) by (subst sR; exact (Rz_mkst _ _ _ (Rz_setr _ 1 _ ltac:(lia) HzQ))).
    (* Addi 17 0 0 *)
    set (lC := [Addi 17 0 0]).
    assert (HlC : all_rf lC) by (cbn; repeat split; lia).
    destruct (straight_lineC DomU (of_hw h) User (RiscvMachine.getMem b) xa lC 0x3070 sR mpR HlC ltac:(lia) ltac:(cbn; lia) HpcR RR HiR
                (conj (uenv_cons_fetchok b c xa h HU Hc 28 (Addi 17 0 0) eq_refl ltac:(lia)) I))
      as (mpC & HdC & HiC & RC & HMC).
    exists mpC, (run_red lC sR).
    refine (conj _ (conj _ (conj HiC (conj RC (conj _ (conj _ (conj _ (conj _ _)))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _
               (det_run_runN_app _ _ _ _ _ HdA HdJ) HdB) HdQ) HdR) HdC).
    - pose proof (det_run_runN_app _ _ _ _ _ HdA HdJ) as D2.
      pose proof (det_run_runN_app _ _ _ _ _ D2 HdB) as D3.
      pose proof (det_run_runN_app _ _ _ _ _ D3 HdQ) as D4.
      pose proof (det_run_runN_app _ _ _ _ _ D4 HdR) as D5.
      exact (chain_seq User (1 + 1 + 1 + 1 + 1) 1 mp0 mpR D5
               (chain_seq User (1 + 1 + 1 + 1) 1 mp0 mpQ D4
                  (chain_seq User (1 + 1 + 1) 1 mp0 mpB D3
                     (chain_seq User (1 + 1) 1 mp0 mpJ D2
                        (chain_seq User 1 1 mp0 mpA HdA HMA (chain_one User mpA (proj2 (proj2 RA))))
                        HMB)
                     (chain_one User mpB (proj2 (proj2 RB))))
                  (chain_one User mpQ (proj2 (proj2 RQ))))
               HMC).
    - subst lC. cbn [run_red fold_left red]. rewrite pc_adv, pc_setr, HpcR. rewrite zadd_zreg. reflexivity.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite getr_zero, zadd_zreg. reflexivity.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_other by lia. exact H1R.
    - exact (Rz_run_red lC sR HlC HzR).
    - assert (EJ : redR (Jalr 0 1 0) sA = sJ).
      { subst sJ. cbn [redR]. rewrite (jv_constC sA 0x3030 (or_introl eq_refl) H1A), H1A. reflexivity. }
      assert (EA : redR (Addi 10 11 0) s = sA) by reflexivity.
      assert (EB : redR (Addi 31 0 (-1)) sJ = sB) by reflexivity.
      assert (EQ : redR (Beq 10 31 20) sB = sQ).
      { subst sQ. cbn [redR]. rewrite Heq. reflexivity. }
      assert (ER : redR (Jal 1 40) sQ = sR) by reflexivity.
      assert (EC : redR (Addi 17 0 0) sR = run_red lC sR) by reflexivity.
      unfold fredR, Lcnm. cbn [fold_left]. rewrite EA, EJ, EB, EQ, ER, EC. reflexivity.
  Qed.

  Theorem segment_cons_back (b : RiscvMachine.RiscvMachine) c h mc
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP1)
    (Hpc : RiscvMachine.getPc b = pcZ 0x3078)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4))
    (H1 : getr (reduce b) 1 = ZToReg 0x304c) :
    exists mp' s', det_run interp_action_priv (runN 6) (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) tt mp' /\
      ModeChain User 6 (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) /\
      code_invC (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp' /\
      Rpm DomU (of_hw h) User (start s') mp' /\ pc s' = ZToReg 0x3064 /\ getr s' 17 = ZToReg 2 /\
      getr s' 10 = ZToReg 0 /\ getr s' 11 = ZToReg (-1) /\ getr s' 1 = ZToReg 0x3030 /\ Rz s' /\ s' = fredR Lcback (reduce b).
  Proof.
    set (mp0 := mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User).
    set (xa := RiscvMachine.getXAddrs b).
    pose proof HU as HU'. destruct HU' as (_ & _ & Hpmp & _).
    destruct (start_rm b c xa h HU) as (Rm0 & HRz0).
    assert (Hst : start (reduce b) = reduce b).
    { unfold start, reduce. cbn [pc]. rewrite <- Hnpc. reflexivity. }
    assert (Rp : Rpm DomU (of_hw h) User (start (reduce b)) mp0).
    { rewrite Hst. refine (conj Rm0 (conj eq_refl eq_refl)). }
    assert (Hpcs : pc (reduce b) = ZToReg 0x3078) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    assert (Hinv0 : code_invC (RiscvMachine.getMem b) xa mp0)
      by (split; [intros a _; reflexivity | intros a _ H; exact H]).
    set (s := reduce b) in *.
    (* Jalr 0 1 0 *)
    assert (Hal : Zmod.unsigned (getr s 1) mod 4 = 0).
    { rewrite H1, unsigned_zreg. rewrite (Z.mod_small 0x304c 4294967296) by lia. reflexivity. }
    destruct (jalr0_stepC DomU (of_hw h) User (RiscvMachine.getMem b) xa 1 0x3078 s mp0 ltac:(lia) ltac:(lia) ltac:(lia) Hpcs Rp Hinv0
                (uenv_cons_fetchok b c xa h HU Hc 30 (Jalr 0 1 0) eq_refl ltac:(lia)) Hal)
      as (mpJ & HdJ & HiJ & RJ).
    set (sJ := mkst (regs s) (getr s 1) (getr s 1)) in *.
    assert (HpcJ : pc sJ = ZToReg 0x304c) by (subst sJ; cbn [pc]; exact H1).
    assert (HzJ : Rz sJ) by (subst sJ; exact (Rz_mkst _ _ _ HRz0)).
    (* Jal 0 -36 *)
    assert (Hal2 : Zmod.unsigned (Utility.add (pc sJ) (ZToReg (-36))) mod 4 = 0).
    { rewrite HpcJ, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x304c + -36) 4294967296) by lia. reflexivity. }
    destruct (jal_stepC DomU (of_hw h) User (RiscvMachine.getMem b) xa 0 (-36) 0x304c sJ mpJ ltac:(lia) ltac:(lia) ltac:(lia) HpcJ RJ HiJ
                (uenv_cons_fetchok b c xa h HU Hc 19 (Jal 0 (-36)) eq_refl ltac:(lia)) Hal2)
      as (mpK & HdK & HiK & RK).
    set (sK := mkst (regs (setr sJ 0 (Utility.add (pc sJ) (ZToReg 4)))) (Utility.add (pc sJ) (ZToReg (-36))) (Utility.add (pc sJ) (ZToReg (-36)))) in *.
    assert (HpcK : pc sK = ZToReg 0x3028) by (subst sK; cbn [pc]; rewrite HpcJ, zadd_zreg; reflexivity).
    assert (HzK : Rz sK) by (subst sK; exact (Rz_mkst _ _ _ (Rz_setr _ 0 _ ltac:(lia) HzJ))).
    (* Addi 10 0 0 *)
    set (lA := [Addi 10 0 0]).
    assert (HlA : all_rf lA) by (cbn; repeat split; lia).
    destruct (straight_lineC DomU (of_hw h) User (RiscvMachine.getMem b) xa lA 0x3028 sK mpK HlA ltac:(lia) ltac:(cbn; lia) HpcK RK HiK
                (conj (uenv_cons_fetchok b c xa h HU Hc 10 (Addi 10 0 0) eq_refl ltac:(lia)) I))
      as (mpA & HdA & HiA & RA & HMA).
    set (sA := run_red lA sK) in *.
    assert (HpcA : pc sA = ZToReg 0x302c) by (subst sA lA; cbn [run_red fold_left red]; rewrite pc_adv, pc_setr, HpcK, zadd_zreg; reflexivity).
    assert (H10A : getr sA 10 = ZToReg 0).
    { subst sA lA. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite getr_zero, zadd_zreg. reflexivity. }
    assert (HzA : Rz sA) by (subst sA; exact (Rz_run_red lA sK HlA HzK)).
    (* Jal 1 48 *)
    assert (Hal3 : Zmod.unsigned (Utility.add (pc sA) (ZToReg 48)) mod 4 = 0).
    { rewrite HpcA, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x302c + 48) 4294967296) by lia. reflexivity. }
    destruct (jal_stepC DomU (of_hw h) User (RiscvMachine.getMem b) xa 1 48 0x302c sA mpA ltac:(lia) ltac:(lia) ltac:(lia) HpcA RA HiA
                (uenv_cons_fetchok b c xa h HU Hc 11 (Jal 1 48) eq_refl ltac:(lia)) Hal3)
      as (mpM & HdM & HiM & RM).
    set (sM := mkst (regs (setr sA 1 (Utility.add (pc sA) (ZToReg 4)))) (Utility.add (pc sA) (ZToReg 48)) (Utility.add (pc sA) (ZToReg 48))) in *.
    assert (HpcM : pc sM = ZToReg 0x305c) by (subst sM; cbn [pc]; rewrite HpcA, zadd_zreg; reflexivity).
    assert (H10M : getr sM 10 = ZToReg 0) by (subst sM; rewrite getr_mkstset_o by lia; exact H10A).
    assert (H1M : getr sM 1 = ZToReg 0x3030) by (subst sM; rewrite getr_mkstset_s by lia; rewrite HpcA, zadd_zreg; reflexivity).
    assert (HzM : Rz sM) by (subst sM; exact (Rz_mkst _ _ _ (Rz_setr _ 1 _ ltac:(lia) HzA))).
    (* Addi 11 0 -1 ; Addi 17 0 2 *)
    set (lC := [Addi 11 0 (-1); Addi 17 0 2]).
    assert (HlC : all_rf lC) by (cbn; repeat split; lia).
    destruct (straight_lineC DomU (of_hw h) User (RiscvMachine.getMem b) xa lC 0x305c sM mpM HlC ltac:(lia) ltac:(cbn; lia) HpcM RM HiM
                (conj (uenv_cons_fetchok b c xa h HU Hc 23 (Addi 11 0 (-1)) eq_refl ltac:(lia))
                   (conj (uenv_cons_fetchok b c xa h HU Hc 24 (Addi 17 0 2) eq_refl ltac:(lia)) I)))
      as (mpC & HdC & HiC & RC & HMC).
    exists mpC, (run_red lC sM).
    refine (conj _ (conj _ (conj HiC (conj RC (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ HdJ HdK) HdA) HdM) HdC).
    - pose proof (det_run_runN_app _ _ _ _ _ HdJ HdK) as D2.
      pose proof (det_run_runN_app _ _ _ _ _ D2 HdA) as D3.
      pose proof (det_run_runN_app _ _ _ _ _ D3 HdM) as D4.
      exact (chain_seq User (1 + 1 + 1 + 1) 2 mp0 mpM D4
               (chain_seq User (1 + 1 + 1) 1 mp0 mpA D3
                  (chain_seq User (1 + 1) 1 mp0 mpK D2
                     (chain_seq User 1 1 mp0 mpJ HdJ (chain_one User mp0 (proj2 (proj2 Rp))) (chain_one User mpJ (proj2 (proj2 RJ))))
                     HMA)
                  (chain_one User mpA (proj2 (proj2 RA))))
               HMC).
    - subst lC. cbn [run_red fold_left red]. rewrite pc_adv, pc_setr, pc_adv, pc_setr, HpcM. rewrite zadd_zreg, zadd_zreg. reflexivity.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite getr_zero, zadd_zreg. reflexivity.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_other by lia. rewrite gs_other by lia. exact H10M.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_other by lia. rewrite gs_same by lia. rewrite getr_zero, zadd_zreg. reflexivity.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_other by lia. rewrite gs_other by lia. exact H1M.
    - exact (Rz_run_red lC sM HlC HzM).
    - assert (EJ : redR (Jalr 0 1 0) s = sJ).
      { subst sJ. cbn [redR]. rewrite (jv_constC s 0x304c (or_intror eq_refl) H1), H1. reflexivity. }
      assert (EK : redR (Jal 0 (-36)) sJ = sK) by reflexivity.
      assert (EA : redR (Addi 10 0 0) sK = sA) by reflexivity.
      assert (EM : redR (Jal 1 48) sA = sM) by reflexivity.
      unfold fredR, Lcback. cbn [fold_left]. rewrite EJ, EK, EA, EM. subst lC. reflexivity.
  Qed.

  Lemma ufetchable_ecall_cons_yield (b : RiscvMachine.RiscvMachine) c h (mp : MPrivMachine)
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP1)
    (Hinv : code_invC (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp)
    (Hpc : RiscvMachine.getPc (getMachine (mpbase mp)) = ZToReg 0x3074) :
    ufetchable h (RiscvMachine.getPc (getMachine (mpbase mp))) (RiscvMachine.getMem (getMachine (mpbase mp)))
      (RiscvMachine.getXAddrs (getMachine (mpbase mp))) (CSRInstruction Ecall) /\
    Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp))) mod 4 = 0.
  Proof.
    pose proof HU as HU'. destruct HU' as (_ & _ & Hpmp & _ & _ & _ & HC & HX & _).
    destruct Hinv as [Hc1 Hc2].
    destruct (CodeAt_nth _ _ _ 29 (CSRInstruction Ecall) HC eq_refl) as (L & V).
    pose proof (XAt_nth _ _ _ 29 HX ltac:(lia)) as X.
    assert (E : processor.KernelSaves.adv (pcZ 0x3000) 29 = ZToReg 0x3074).
    { unfold pcZ. rewrite adv_zreg by lia. reflexivity. }
    rewrite E in L, X.
    assert (Hu : Zmod.unsigned (ZToReg 0x3074 : W) = 0x3074) by (rewrite unsigned_zreg; apply Z.mod_small; lia).
    rewrite Hpc. split; [|rewrite Hu; reflexivity].
    refine (conj (conj _ (conj _ V)) _).
    - unfold isXAddr4 in *. destruct X as (X0 & X1 & X2 & X3).
      refine (conj _ (conj _ (conj _ _))).
      + apply Hc2; [rewrite Hu; lia | exact X0].
      + apply Hc2; [ | exact X1]. rewrite (unsigned_add_small _ 1) by (try rewrite Hu; lia). rewrite Hu. lia.
      + apply Hc2; [ | exact X2]. rewrite (unsigned_add_small _ 2) by (try rewrite Hu; lia). rewrite Hu. lia.
      + apply Hc2; [ | exact X3]. rewrite (unsigned_add_small _ 3) by (try rewrite Hu; lia). rewrite Hu. lia.
    - rewrite (load_Z_ext (RiscvMachine.getMem (getMachine (mpbase mp))) (RiscvMachine.getMem b) (ZToReg 0x3074) 4); [exact L|].
      intros k Hk. apply Hc1. rewrite (unsigned_add_small _ (Z.of_nat k)) by (try rewrite Hu; lia). rewrite Hu. lia.
    - subst c. unfold pmp_fetchR. rewrite rtz_unsigned, Hu.
      exact (pmp_gate_code1 h 0x3074 4 Hpmp ltac:(lia) ltac:(lia) ltac:(lia)).
  Qed.
End ConsLoop.

Print Assumptions segment_cons_nm.
Print Assumptions segment_cons_back.
Print Assumptions ufetchable_ecall_cons_yield.
