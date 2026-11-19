(** * T8 : boucle du producteur, segment S2 (de la reprise du [yield] à l'[ecall] de [sys_send])

    [segment_yield_back] : d'une machine réelle [b] au [pc] 0x2098 (l'instruction qui suit l'[ecall] de [sys_yield] : [Jalr 0 1 0],
    [x1 = 0x206c], [x8 = k], [0 <= k <= 19]), [UEnv c … h] ([c = cfgP0]) : 9 pas déterministes ([Jalr], [Jal 0 -60], [Addi 10 0 0],
    [Auipc 11 0], [Addi 11 11 108], [Add 13 11 8], [Lbu 11 13 0] (octet [msg[k]]), [Jal 1 44], [Addi 17 0 1]) mènent à l'[ecall]
    de [sys_send] (0x2074) avec [x17 = 1], [x8 = k], [x1 = 0x2048]. *)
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
  t8.T8LinkSegMain10 t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8LinkSegModes t8.T8Rz t8.T8LinkSegRz t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8LinkCrt0 t8.T8LinkSegMain8 t8.T8LinkStart3 t8.T8Kernel t8.T8Link t8.T8Producer t8.T8Ext t8.T8LinkPriv t8.T8LinkDet.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.


Lemma getr_start_l s r : getr (start s) r = getr s r.
Proof. reflexivity. Qed.

Section Loop3.
  Context {mmio_spec : MMIOSpec}.

  Theorem segment_yield_back (b : RiscvMachine.RiscvMachine) c h mc (k : Z)
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP0) (Hk : 0 <= k <= 19)
    (Hpc : RiscvMachine.getPc b = pcZ 0x2098)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4))
    (H1 : getr (reduce b) 1 = ZToReg 0x206c) (H8 : getr (reduce b) 8 = ZToReg k) :
    exists mp' s', det_run interp_action_priv (runN 9) (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) tt mp' /\
      ModeChain User 9 (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) /\
      code_inv (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp' /\
      Rpm DomU (of_hw h) User (start s') mp' /\ pc s' = ZToReg 0x2074 /\ getr s' 17 = ZToReg 1 /\
      getr s' 8 = ZToReg k /\ getr s' 1 = ZToReg 0x2048 /\ Rz s' /\
      s' = fredR Lyr (reduce b).
  Proof.
    set (mp0 := mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User).
    set (xa := RiscvMachine.getXAddrs b).
    pose proof HU as HU'. destruct HU' as (_ & _ & Hpmp & _).
    destruct (start_rm b c xa h HU) as (Rm0 & HRz0).
    assert (Hst : start (reduce b) = reduce b).
    { unfold start, reduce. cbn [pc]. rewrite <- Hnpc. reflexivity. }
    assert (Rp : Rpm DomU (of_hw h) User (start (reduce b)) mp0).
    { rewrite Hst. refine (conj Rm0 (conj eq_refl eq_refl)). }
    assert (Hpcs : pc (reduce b) = ZToReg 0x2098) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    assert (Hinv0 : code_inv (RiscvMachine.getMem b) xa mp0)
      by (split; [intros a _; reflexivity | intros a _ H; exact H]).
    set (s := reduce b) in *.
    (* Jalr 0 1 0 *)
    assert (Hjv : jv s 1 = ZToReg 0x206c) by exact (jv_206c s H1).
    assert (Hal : Zmod.unsigned (jv s 1) mod 4 = 0).
    { rewrite Hjv, unsigned_zreg. rewrite (Z.mod_small 0x206c 4294967296) by lia. reflexivity. }
    destruct (jalr0_step_gen DomU (of_hw h) User (RiscvMachine.getMem b) xa 1 0x2098 s mp0 ltac:(lia) ltac:(lia) ltac:(lia) Hpcs Rp Hinv0
                (uenv_fetchok b c xa h HU Hc 38 (Jalr 0 1 0) eq_refl ltac:(lia)) Hal)
      as (mpJ & HdJ & HiJ & RJ).
    set (sJ := mkst (regs s) (jv s 1) (jv s 1)) in *.
    assert (HpcJ : pc sJ = ZToReg 0x206c) by (subst sJ; cbn [pc]; exact Hjv).
    assert (H8J : getr sJ 8 = ZToReg k) by (subst sJ; rewrite getr_mkst; exact H8).
    assert (HzJ : Rz sJ) by (subst sJ; exact (Rz_mkst _ _ _ HRz0)).
    (* Jal 0 (-60) *)
    assert (Hal2 : Zmod.unsigned (Utility.add (pc sJ) (ZToReg (-60))) mod 4 = 0).
    { rewrite HpcJ, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x206c + -60) 4294967296) by lia. reflexivity. }
    destruct (jal_step DomU (of_hw h) User (RiscvMachine.getMem b) xa 0 (-60) 0x206c sJ mpJ ltac:(lia) ltac:(lia) ltac:(lia) HpcJ RJ HiJ
                (uenv_fetchok b c xa h HU Hc 27 (Jal 0 (-60)) eq_refl ltac:(lia)) Hal2)
      as (mpK & HdK & HiK & RK).
    set (sK := mkst (regs (setr sJ 0 (Utility.add (pc sJ) (ZToReg 4)))) (Utility.add (pc sJ) (ZToReg (-60))) (Utility.add (pc sJ) (ZToReg (-60)))) in *.
    assert (HpcK : pc sK = ZToReg 0x2030) by (subst sK; cbn [pc]; rewrite HpcJ, zadd_zreg; reflexivity).
    assert (H8K : getr sK 8 = ZToReg k) by (subst sK; rewrite getr_mkst_setr0; exact H8J).
    assert (HzK : Rz sK) by (subst sK; exact (Rz_mkst _ _ _ (Rz_setr _ 0 _ ltac:(lia) HzJ))).
    (* Addi 10 0 0 *)
    set (lA := [Addi 10 0 0]).
    assert (HlA : all_rf lA) by (cbn; repeat split; lia).
    destruct (straight_line DomU (of_hw h) User (RiscvMachine.getMem b) xa lA 0x2030 sK mpK HlA ltac:(lia) ltac:(cbn; lia) HpcK RK HiK
                (conj (uenv_fetchok b c xa h HU Hc 12 (Addi 10 0 0) eq_refl ltac:(lia)) I))
      as (mpA & HdA & HiA & RA & HMA).
    set (sA := run_red lA sK) in *.
    assert (HpcA : pc sA = ZToReg 0x2034) by (subst sA lA; cbn [run_red fold_left red]; rewrite pc_adv, pc_setr, HpcK, zadd_zreg; reflexivity).
    assert (H8A : getr sA 8 = ZToReg k) by (subst sA lA; cbn [run_red fold_left red]; rewrite gs_other by lia; exact H8K).
    assert (HzA : Rz sA) by (subst sA; exact (Rz_run_red lA sK HlA HzK)).
    (* Auipc 11 0 ; Addi 11 11 108 ; Add 13 11 8 *)
    set (lB := [Auipc 11 0; Addi 11 11 108; Add 13 11 8]).
    assert (HlB : all_rf lB) by (cbn; repeat split; lia).
    destruct (straight_line DomU (of_hw h) User (RiscvMachine.getMem b) xa lB 0x2034 sA mpA HlB ltac:(lia) ltac:(cbn; lia) HpcA RA HiA
                (conj (uenv_fetchok b c xa h HU Hc 13 (Auipc 11 0) eq_refl ltac:(lia))
                   (conj (uenv_fetchok b c xa h HU Hc 14 (Addi 11 11 108) eq_refl ltac:(lia))
                      (conj (uenv_fetchok b c xa h HU Hc 15 (Add 13 11 8) eq_refl ltac:(lia)) I))))
      as (mpB & HdB & HiB & RB & HMB).
    set (sB := run_red lB sA) in *.
    assert (HpcB : pc sB = ZToReg 0x2040).
    { assert (E1 : pc (red (Auipc 11 0) sA) = ZToReg (0x2034 + 4)) by (apply red_pc; [cbn; lia | exact HpcA]).
      assert (E2 : pc (red (Addi 11 11 108) (red (Auipc 11 0) sA)) = ZToReg (0x2034 + 4 + 4)) by (apply red_pc; [cbn; lia | exact E1]).
      exact (red_pc (Add 13 11 8) _ _ ltac:(cbn; lia) E2). }
    assert (H13 : getr sB 13 = ZToReg (0x20a0 + k)).
    { subst sB lB. cbn [run_red fold_left red].
      repeat first [rewrite (gs_same _ 13) by lia | rewrite (gs_same _ 11) by lia | rewrite (gs_other _ 11 8) by lia].
      rewrite HpcA. rewrite H8A.
      rewrite zadd_zreg, zadd_zreg, zadd_zreg. f_equal; lia. }
    assert (H8B : getr sB 8 = ZToReg k).
    { subst sB lB. cbn [run_red fold_left red]. repeat rewrite gs_other by lia. exact H8A. }
    assert (HzB : Rz sB) by (subst sB; exact (Rz_run_red lB sA HlB HzA)).
    (* Lbu 11 13 0 *)
    assert (HDrd : DomU (ZToReg (0x20a0 + k))) by (apply uenv_domu_msg; lia).
    assert (HGrd : pmp_gate Execute (of_hw h) User (ld_access Execute) (0x20a0 + k) 1 = true).
    { subst c. exact (pmp_load_code0 h (ld_access Execute) (0x20a0 + k) 1 Hpmp (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia)). }
    assert (Hadr : Utility.add (getr (start sB) 13) (ZToReg 0) = ZToReg (0x20a0 + k)).
    { rewrite getr_start_l. rewrite H13. rewrite zadd_zreg. f_equal; lia. }
    destruct (lbu_step DomU (of_hw h) User (RiscvMachine.getMem b) xa 11 13 0 0x2040 sB mpB ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HpcB RB HiB
                (uenv_fetchok b c xa h HU Hc 16 (Lbu 11 13 0) eq_refl ltac:(lia))
                ltac:(rewrite Hadr; exact HDrd)
                ltac:(rewrite Hadr, rtz_unsigned, unsigned_zreg; rewrite Z.mod_small by lia; exact HGrd))
      as (mpL & HdL & HiL & RL).
    set (sL := adv (setr sB 11 (@Utility.uInt8ToReg W _ (Zmod.of_Z (2^8) (rdb sB (Utility.add (getr sB 13) (ZToReg 0))))))) in *.
    assert (HpcL : pc sL = ZToReg 0x2044) by (subst sL; exact (pc_adv_setr _ _ _ 0x2040 HpcB)).
    assert (H8L : getr sL 8 = ZToReg k) by (subst sL; rewrite gs_other by lia; exact H8B).
    assert (HzL : Rz sL) by (subst sL; exact (Rz_adv _ (Rz_setr _ 11 _ ltac:(lia) HzB))).
    (* Jal 1 44 *)
    assert (Hal3 : Zmod.unsigned (Utility.add (pc sL) (ZToReg 44)) mod 4 = 0).
    { rewrite HpcL, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x2044 + 44) 4294967296) by lia. reflexivity. }
    destruct (jal_step DomU (of_hw h) User (RiscvMachine.getMem b) xa 1 44 0x2044 sL mpL ltac:(lia) ltac:(lia) ltac:(lia) HpcL RL HiL
                (uenv_fetchok b c xa h HU Hc 17 (Jal 1 44) eq_refl ltac:(lia)) Hal3)
      as (mpM & HdM & HiM & RM).
    set (sM := mkst (regs (setr sL 1 (Utility.add (pc sL) (ZToReg 4)))) (Utility.add (pc sL) (ZToReg 44)) (Utility.add (pc sL) (ZToReg 44))) in *.
    assert (HpcM : pc sM = ZToReg 0x2070) by (subst sM; cbn [pc]; rewrite HpcL, zadd_zreg; reflexivity).
    assert (H8M : getr sM 8 = ZToReg k) by (subst sM; rewrite getr_mkstset_o by lia; exact H8L).
    assert (H1M : getr sM 1 = ZToReg 0x2048) by (subst sM; rewrite getr_mkstset_s by lia; rewrite HpcL, zadd_zreg; reflexivity).
    assert (HzM : Rz sM) by (subst sM; exact (Rz_mkst _ _ _ (Rz_setr _ 1 _ ltac:(lia) HzL))).
    (* Addi 17 0 1 *)
    set (lC := [Addi 17 0 1]).
    assert (HlC : all_rf lC) by (cbn; repeat split; lia).
    destruct (straight_line DomU (of_hw h) User (RiscvMachine.getMem b) xa lC 0x2070 sM mpM HlC ltac:(lia) ltac:(cbn; lia) HpcM RM HiM
                (conj (uenv_fetchok b c xa h HU Hc 28 (Addi 17 0 1) eq_refl ltac:(lia)) I))
      as (mpC & HdC & HiC & RC & HMC).
    exists mpC, (run_red lC sM).
    refine (conj _ (conj _ (conj HiC (conj RC (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _
               (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ HdJ HdK) HdA) HdB) HdL) HdM) HdC).
    - pose proof (det_run_runN_app _ _ _ _ _ HdJ HdK) as D2.
      pose proof (det_run_runN_app _ _ _ _ _ D2 HdA) as D3.
      pose proof (det_run_runN_app _ _ _ _ _ D3 HdB) as D4.
      pose proof (det_run_runN_app _ _ _ _ _ D4 HdL) as D5.
      pose proof (det_run_runN_app _ _ _ _ _ D5 HdM) as D6.
      exact (chain_seq User (1 + 1 + 1 + 3 + 1 + 1) 1 mp0 mpM D6
               (chain_seq User (1 + 1 + 1 + 3 + 1) 1 mp0 mpL D5
                  (chain_seq User (1 + 1 + 1 + 3) 1 mp0 mpB D4
                     (chain_seq User (1 + 1 + 1) 3 mp0 mpA D3
                        (chain_seq User (1 + 1) 1 mp0 mpK D2
                           (chain_seq User 1 1 mp0 mpJ HdJ (chain_one User mp0 (proj2 (proj2 Rp))) (chain_one User mpJ (proj2 (proj2 RJ))))
                           HMA)
                        HMB)
                     (chain_one User mpB (proj2 (proj2 RB))))
                  (chain_one User mpL (proj2 (proj2 RL))))
               (chain_one User mpM (proj2 (proj2 RM)))).
    - subst lC. cbn [run_red fold_left red]. rewrite pc_adv, pc_setr, HpcM. rewrite zadd_zreg. reflexivity.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite getr_zero, zadd_zreg. reflexivity.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_other by lia. exact H8M.
    - subst lC. cbn [run_red fold_left red]. rewrite gs_other by lia. exact H1M.
    - exact (Rz_run_red lC sM HlC HzM).
    - assert (E1 : redR (Jalr 0 1 0) s = sJ) by (reflexivity).
      assert (E2 : redR (Jal 0 (-60)) sJ = sK) by (reflexivity).
      assert (E3 : redR (Addi 10 0 0) sK = sA) by (reflexivity).
      assert (E4 : redR (Add 13 11 8) (redR (Addi 11 11 108) (redR (Auipc 11 0) sA)) = sB) by (reflexivity).
      assert (E5 : redR (Lbu 11 13 0) sB = sL) by (reflexivity).
      assert (E6 : redR (Jal 1 44) sL = sM) by (reflexivity).
      unfold fredR, Lyr. cbn [fold_left]. rewrite E1, E2, E3, E4, E5, E6. reflexivity.
  Qed.
End Loop3.

Print Assumptions segment_yield_back.
