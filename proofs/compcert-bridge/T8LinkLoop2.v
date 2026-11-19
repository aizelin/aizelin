(** * T8 : boucle du producteur, segments composés après la reprise de [sys_send] (de 0x2078 à l'[ecall] de [sys_yield])

    [ufetchable_ecall_yield] : l'[ecall] de [sys_yield] (mot 37 de [prod_prog], [pc] 0x2094) est lisible.
    [segment_loop_nz] : d'une machine réelle [b] au [pc] 0x2078 ([x1 = 0x2048], [x8 = k], [0 <= k < 19], octet [msg[k+1]] = [v]
    non nul), [UEnv c … h] ([c = cfgP0]), 10 pas déterministes ([loop_head] puis [loop_tail_nz]) mènent à l'[ecall] de
    [sys_yield] (0x2094) avec [x8 = k+1], [x1 = 0x206c], [x17 = 0].  [segment_loop_z] : [k = 19] (octet nul), 9 pas, [x8 = 0]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Utility.Encode.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.KernelUT processor.KernelSaves processor.KernelProg
  processor.PrivPlatform processor.PmpSpec processor.CsrSpec processor.KernelPmpProc.
Require Import t8.T8RoundSim t8.T8StepsRed t8.T8RzSeg t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8KernelSp t8.T8LinkPriv6 t8.T8LinkSegProd3 t8.T8LinkSegMain
  t8.T8LinkSegMain2 t8.T8LinkSegMain3 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9
  t8.T8LinkSegMain10 t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8LinkSegModes t8.T8Rz t8.T8LinkSegRz t8.T8LinkLoop1 t8.T8LinkStart3 t8.T8Kernel t8.T8Link t8.T8Producer t8.T8Ext t8.T8LinkPriv t8.T8LinkDet.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.


Section Loop2.
  Context {mmio_spec : MMIOSpec}.

  Lemma ufetchable_ecall_yield (b : RiscvMachine.RiscvMachine) c h (mp : MPrivMachine)
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP0)
    (Hinv : code_inv (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp)
    (Hpc : RiscvMachine.getPc (getMachine (mpbase mp)) = ZToReg 0x2094) :
    ufetchable h (RiscvMachine.getPc (getMachine (mpbase mp))) (RiscvMachine.getMem (getMachine (mpbase mp)))
      (RiscvMachine.getXAddrs (getMachine (mpbase mp))) (CSRInstruction Ecall) /\
    Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp))) mod 4 = 0.
  Proof.
    pose proof HU as HU'. destruct HU' as (HC & HX & Hpmp & _).
    destruct Hinv as [Hc1 Hc2].
    destruct (CodeAt_nth _ _ _ 37 (CSRInstruction Ecall) HC eq_refl) as (L & V).
    pose proof (XAt_nth _ _ _ 37 HX ltac:(lia)) as X.
    assert (E : processor.KernelSaves.adv (pcZ 0x2000) 37 = ZToReg 0x2094).
    { unfold pcZ. rewrite adv_zreg by lia. reflexivity. }
    rewrite E in L, X.
    assert (Hu : Zmod.unsigned (ZToReg 0x2094 : W) = 0x2094) by (rewrite unsigned_zreg; apply Z.mod_small; lia).
    rewrite Hpc. split; [|rewrite Hu; reflexivity].
    refine (conj (conj _ (conj _ V)) _).
    - unfold isXAddr4 in *. destruct X as (X0 & X1 & X2 & X3).
      refine (conj _ (conj _ (conj _ _))).
      + apply Hc2; [rewrite Hu; lia | exact X0].
      + apply Hc2; [ | exact X1]. rewrite (unsigned_add_small _ 1) by (try rewrite Hu; lia). rewrite Hu. lia.
      + apply Hc2; [ | exact X2]. rewrite (unsigned_add_small _ 2) by (try rewrite Hu; lia). rewrite Hu. lia.
      + apply Hc2; [ | exact X3]. rewrite (unsigned_add_small _ 3) by (try rewrite Hu; lia). rewrite Hu. lia.
    - rewrite (load_Z_ext (RiscvMachine.getMem (getMachine (mpbase mp))) (RiscvMachine.getMem b) (ZToReg 0x2094) 4); [exact L|].
      intros k Hk. apply Hc1. rewrite (unsigned_add_small _ (Z.of_nat k)) by (try rewrite Hu; lia). rewrite Hu. lia.
    - subst c. unfold pmp_fetchR. rewrite rtz_unsigned, Hu.
      exact (T8LinkSegProd3.pmp_gate_code0 h 0x2094 4 Hpmp ltac:(lia) ltac:(lia) ltac:(lia)).
  Qed.

  Lemma uenv_domu_msg (k : Z) : 0 <= k <= 20 -> DomU (ZToReg (0x20a0 + k)).
  Proof.
    intros H. unfold DomU. right. unfold CodeReg. right. right. exists k. split; [lia | reflexivity].
  Qed.



  Lemma loop_fetch_head (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hc : c = cfgP0) :
    FetchOK (of_hw h) User (RiscvMachine.getMem b) xa 0x2078 (Jalr 0 1 0) /\
    FetchAll (of_hw h) User (RiscvMachine.getMem b) xa 0x2048 [Auipc 12 0; Addi 12 12 88; Add 15 12 8] /\
    FetchOK (of_hw h) User (RiscvMachine.getMem b) xa 0x2054 (Lbu 14 15 1) /\
    FetchOK (of_hw h) User (RiscvMachine.getMem b) xa 0x2058 (Beq 14 0 12) /\
    FetchOK (of_hw h) User (RiscvMachine.getMem b) xa 0x2068 (Jal 1 40) /\
    FetchAll (of_hw h) User (RiscvMachine.getMem b) xa 0x2090 [Addi 17 0 0].
  Proof.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - exact (uenv_fetchok b c xa h HU Hc 30 (Jalr 0 1 0) eq_refl ltac:(lia)).
    - refine (conj _ (conj _ (conj _ I))).
      + exact (uenv_fetchok b c xa h HU Hc 18 (Auipc 12 0) eq_refl ltac:(lia)).
      + exact (uenv_fetchok b c xa h HU Hc 19 (Addi 12 12 88) eq_refl ltac:(lia)).
      + exact (uenv_fetchok b c xa h HU Hc 20 (Add 15 12 8) eq_refl ltac:(lia)).
    - exact (uenv_fetchok b c xa h HU Hc 21 (Lbu 14 15 1) eq_refl ltac:(lia)).
    - exact (uenv_fetchok b c xa h HU Hc 22 (Beq 14 0 12) eq_refl ltac:(lia)).
    - exact (uenv_fetchok b c xa h HU Hc 26 (Jal 1 40) eq_refl ltac:(lia)).
    - exact (conj (uenv_fetchok b c xa h HU Hc 36 (Addi 17 0 0) eq_refl ltac:(lia)) I).
  Qed.

  Theorem segment_loop_nz (b : RiscvMachine.RiscvMachine) c h mc (k v : Z)
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP0)
    (Hk : 0 <= k <= 18) (Hv : 0 < v < 256)
    (Hpc : RiscvMachine.getPc b = pcZ 0x2078)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4))
    (H1 : getr (reduce b) 1 = ZToReg 0x2048) (H8 : getr (reduce b) 8 = ZToReg k)
    (Hmsg : nth (Z.to_nat (k + 1)) T8Producer.bytes_msg 0 = v) :
    exists mp' s', det_run interp_action_priv (runN 10) (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) tt mp' /\
      ModeChain User 10 (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) /\
      code_inv (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp' /\
      Rpm DomU (of_hw h) User (start s') mp' /\ pc s' = ZToReg 0x2094 /\ getr s' 17 = ZToReg 0 /\
      getr s' 1 = ZToReg 0x206c /\ getr s' 8 = ZToReg (k + 1) /\ Rz s' /\
      s' = fredR (Lsr false) (reduce b).
  Proof.
    set (mp0 := mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User).
    pose proof HU as HU'. destruct HU' as (_ & _ & Hpmp & _).
    destruct (start_rm b c (RiscvMachine.getXAddrs b) h HU) as (Rm0 & HRz0).
    assert (Hst : start (reduce b) = reduce b).
    { unfold start, reduce. cbn [pc]. rewrite <- Hnpc. reflexivity. }
    assert (Rp : Rpm DomU (of_hw h) User (start (reduce b)) mp0).
    { rewrite Hst. refine (conj Rm0 (conj eq_refl eq_refl)). }
    assert (Hpcs : pc (reduce b) = ZToReg 0x2078) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    assert (Hinv0 : code_inv (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp0)
      by (split; [intros a _; reflexivity | intros a _ H; exact H]).
    destruct (loop_fetch_head b c (RiscvMachine.getXAddrs b) h HU Hc) as (FJ & FA & FL & FB & FY & FYA).
    assert (Hk19 : 0 <= k <= 19) by lia.
    assert (HD : DomU (ZToReg (0x20a0 + k + 1))).
    { replace (0x20a0 + k + 1) with (0x20a0 + (k + 1)) by lia. apply uenv_domu_msg. lia. }
    assert (HG : pmp_gate Execute (of_hw h) User (ld_access Execute) (0x20a0 + k + 1) 1 = true).
    { subst c. exact (pmp_load_code0 h (ld_access Execute) (0x20a0 + k + 1) 1 Hpmp (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia)). }
    assert (Hb : rdb (reduce b) (ZToReg (0x20a0 + k + 1)) = v).
    { replace (0x20a0 + k + 1) with (8352 + (k + 1)) by lia.
      rewrite (start_msg b c (RiscvMachine.getXAddrs b) h HU (k + 1) ltac:(lia)). exact Hmsg. }
    destruct (loop_head DomU (of_hw h) User (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) (reduce b) mp0 k v HD HG Hk19
                ltac:(lia) Hpcs H1 H8 Hb HRz0 Rp Hinv0 FJ FA FL)
      as (mpH & sH & HdH & HiH & RH & HpcH & H14 & H8H & H1H & HzH & HMH & EqH).
    destruct (loop_tail_nz DomU (of_hw h) User (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) sH mpH k v Hv HpcH H14 H8H HzH RH HiH
                FB (conj (uenv_fetchok b c (RiscvMachine.getXAddrs b) h HU Hc 23 (Addi 8 8 1) eq_refl ltac:(lia)) I)
                (uenv_fetchok b c (RiscvMachine.getXAddrs b) h HU Hc 24 (Jal 0 8) eq_refl ltac:(lia)) FY FYA)
      as (mpT & sT & HdT & HiT & RT & HpcT & H17T & H8T & H1T & HzT & HMT & EqT).
    exists mpT, sT. refine (conj _ (conj _ (conj HiT (conj RT (conj HpcT (conj H17T (conj H1T (conj H8T (conj HzT _))))))))).
    - exact (det_run_runN_app _ _ _ _ _ HdH HdT).
    - exact (chain_seq User 5 5 mp0 mpH HdH HMH HMT).
    - rewrite EqT, EqH.
      replace (Lsr false) with ([Jalr 0 1 0; Auipc 12 0; Addi 12 12 88; Add 15 12 8; Lbu 14 15 1] ++ [Beq 14 0 12; Addi 8 8 1; Jal 0 8; Jal 1 40; Addi 17 0 0]) by reflexivity.
      rewrite fredR_app. reflexivity.
  Qed.

  Theorem segment_loop_z (b : RiscvMachine.RiscvMachine) c h mc
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP0)
    (Hpc : RiscvMachine.getPc b = pcZ 0x2078)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4))
    (H1 : getr (reduce b) 1 = ZToReg 0x2048) (H8 : getr (reduce b) 8 = ZToReg 19)
    (Hmsg : nth (Z.to_nat 20) T8Producer.bytes_msg 0 = 0) :
    exists mp' s', det_run interp_action_priv (runN 9) (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) tt mp' /\
      ModeChain User 9 (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) /\
      code_inv (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp' /\
      Rpm DomU (of_hw h) User (start s') mp' /\ pc s' = ZToReg 0x2094 /\ getr s' 17 = ZToReg 0 /\
      getr s' 1 = ZToReg 0x206c /\ getr s' 8 = ZToReg 0 /\ Rz s' /\
      s' = fredR (Lsr true) (reduce b).
  Proof.
    set (mp0 := mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User).
    pose proof HU as HU'. destruct HU' as (_ & _ & Hpmp & _).
    destruct (start_rm b c (RiscvMachine.getXAddrs b) h HU) as (Rm0 & HRz0).
    assert (Hst : start (reduce b) = reduce b).
    { unfold start, reduce. cbn [pc]. rewrite <- Hnpc. reflexivity. }
    assert (Rp : Rpm DomU (of_hw h) User (start (reduce b)) mp0).
    { rewrite Hst. refine (conj Rm0 (conj eq_refl eq_refl)). }
    assert (Hpcs : pc (reduce b) = ZToReg 0x2078) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    assert (Hinv0 : code_inv (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp0)
      by (split; [intros a _; reflexivity | intros a _ H; exact H]).
    destruct (loop_fetch_head b c (RiscvMachine.getXAddrs b) h HU Hc) as (FJ & FA & FL & FB & FY & FYA).
    assert (HD : DomU (ZToReg (0x20a0 + 19 + 1))).
    { replace (0x20a0 + 19 + 1) with (0x20a0 + 20) by lia. apply uenv_domu_msg. lia. }
    assert (HG : pmp_gate Execute (of_hw h) User (ld_access Execute) (0x20a0 + 19 + 1) 1 = true).
    { subst c. exact (pmp_load_code0 h (ld_access Execute) (0x20a0 + 19 + 1) 1 Hpmp (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia)). }
    assert (Hb : rdb (reduce b) (ZToReg (0x20a0 + 19 + 1)) = 0).
    { replace (0x20a0 + 19 + 1) with (8352 + 20) by lia.
      rewrite (start_msg b c (RiscvMachine.getXAddrs b) h HU 20 ltac:(lia)). exact Hmsg. }
    destruct (loop_head DomU (of_hw h) User (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) (reduce b) mp0 19 0 HD HG
                ltac:(lia) ltac:(lia) Hpcs H1 H8 Hb HRz0 Rp Hinv0 FJ FA FL)
      as (mpH & sH & HdH & HiH & RH & HpcH & H14 & H8H & H1H & HzH & HMH & EqH).
    destruct (loop_tail_z DomU (of_hw h) User (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) sH mpH HpcH H14 HzH RH HiH
                FB (conj (uenv_fetchok b c (RiscvMachine.getXAddrs b) h HU Hc 25 (Addi 8 0 0) eq_refl ltac:(lia)) I) FY FYA)
      as (mpT & sT & HdT & HiT & RT & HpcT & H17T & H8T & H1T & HzT & HMT & EqT).
    exists mpT, sT. refine (conj _ (conj _ (conj HiT (conj RT (conj HpcT (conj H17T (conj H1T (conj H8T (conj HzT _))))))))).
    - exact (det_run_runN_app _ _ _ _ _ HdH HdT).
    - exact (chain_seq User 5 4 mp0 mpH HdH HMH HMT).
    - rewrite EqT, EqH.
      replace (Lsr true) with ([Jalr 0 1 0; Auipc 12 0; Addi 12 12 88; Add 15 12 8; Lbu 14 15 1] ++ [Beq 14 0 12; Addi 8 0 0; Jal 1 40; Addi 17 0 0]) by reflexivity.
      rewrite fredR_app. reflexivity.
  Qed.
End Loop2.

Print Assumptions ufetchable_ecall_yield.
Print Assumptions segment_loop_nz.
Print Assumptions segment_loop_z.
