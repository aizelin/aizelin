(** * T8 : [segment_main_cons], du reset utilisateur du consommateur à l'[ecall] de [sys_recv] (11 pas)

    [segment_main_cons] : pour [UEnv c … h] ([c = cfgP1]) au [pc] 0x3000 en début de cycle : 11 pas déterministes
    ([runN 11] : crt0 (3), prologue (4), reste (4)), tous les états intermédiaires en mode utilisateur ([ModeChain]), [code_invC]
    conservé, [Rpm DomU … s'] avec [pc s' = 0x3064], [a7 = 2], [Rz s'].
    [ufetchable_ecall_cons] : l'[ecall] du [pc] 0x3064 est lisible depuis [code_invC] et [UEnv]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Utility.Encode.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.KernelUT processor.KernelSaves processor.KernelProg
  processor.PrivPlatform processor.PmpSpec processor.CsrSpec processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8Rz t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkCrt0 t8.T8LinkStart3 t8.T8PmpStack t8.T8LinkSegProd3 t8.T8LinkSegCons t8.T8LinkSegMain t8.T8LinkSegMain2
  t8.T8LinkSegMain3 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegMain10
  t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8LinkSegModes t8.T8LinkSegRz t8.T8LinkConsB t8.T8LinkConsC1 t8.T8LinkConsC2 t8.T8StepsRed.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Arguments det_run : simpl never.

Lemma crt0_eq (u : st) :
  fold_left (fun s i => redS i s) [Auipc 2 20480; Addi 2 2 0; Jal 1 16] u =
  mkst (regs (setr (run_red [Auipc 2 20480; Addi 2 2 0] u) 1 (Utility.add (pc (run_red [Auipc 2 20480; Addi 2 2 0] u)) (ZToReg 4))))
       (Utility.add (pc (run_red [Auipc 2 20480; Addi 2 2 0] u)) (ZToReg 16)) (Utility.add (pc (run_red [Auipc 2 20480; Addi 2 2 0] u)) (ZToReg 16)).
Proof. reflexivity. Qed.

Section C3.
  Context {mmio_spec : MMIOSpec}.

  Theorem segment_main_cons (b : RiscvMachine.RiscvMachine) c h mc
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP1)
    (Hpc : RiscvMachine.getPc b = pcZ 0x3000)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4)) :
    exists mp' s', det_run interp_action_priv (runN 11)
        (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) tt mp' /\
      ModeChain User 11 (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) /\
      code_invC (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp' /\
      Rpm DomU (of_hw h) User (start s') mp' /\ pc s' = ZToReg 0x3064 /\ getr s' 17 = ZToReg 2 /\ Rz s' /\
      getr s' 1 = ZToReg 0x3030 /\ s' = fold_left (fun s i => redS i s) [Auipc 2 20480; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Addi 10 0 0; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2] (reduce b).
  Proof.
    set (mp0 := mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User).
    set (mem0 := RiscvMachine.getMem b). set (xa0 := RiscvMachine.getXAddrs b).
    pose proof HU as HU'. destruct HU' as (_ & _ & Hpmp & _).
    destruct (start_rm b c xa0 h HU) as (Rm0 & HRz0).
    assert (Hst : start (reduce b) = reduce b).
    { unfold start, reduce. cbn [pc]. rewrite <- Hnpc. reflexivity. }
    assert (Rp : Rpm DomU (of_hw h) User (start (reduce b)) mp0).
    { rewrite Hst. refine (conj Rm0 (conj eq_refl eq_refl)). }
    assert (Hpcs : pc (reduce b) = ZToReg 0x3000) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    assert (Hinv0 : code_invC mem0 xa0 mp0) by (split; [intros a _; reflexivity | intros a _ H; exact H]).
    (* crt0 : Auipc 2 20480 ; Addi 2 2 0 ; Jal 1 16 *)
    set (lA := [Auipc 2 20480; Addi 2 2 0]).
    assert (HlA : all_rf lA) by (cbn; repeat split; lia).
    assert (FA : FetchAll (of_hw h) User mem0 xa0 0x3000 lA).
    { split; [exact (uenv_cons_fetchok b c xa0 h HU Hc 0 (Auipc 2 20480) eq_refl ltac:(lia))|].
      split; [exact (uenv_cons_fetchok b c xa0 h HU Hc 1 (Addi 2 2 0) eq_refl ltac:(lia)) | exact I]. }
    destruct (straight_lineC DomU (of_hw h) User mem0 xa0 lA 0x3000 (reduce b) mp0 HlA ltac:(lia) ltac:(cbn; lia) Hpcs Rp Hinv0 FA)
      as (mpA & HdA & HiA & RA & HMA).
    set (sA := run_red lA (reduce b)) in *.
    assert (HpcA : pc sA = ZToReg 0x3008).
    { assert (E1 : pc (red (Auipc 2 20480) (reduce b)) = ZToReg (0x3000 + 4)) by (apply red_pc; [cbn; lia | exact Hpcs]).
      exact (red_pc (Addi 2 2 0) _ _ ltac:(cbn; lia) E1). }
    assert (HspA : getr sA 2 = ZToReg 0x8000).
    { subst sA lA. cbn [run_red fold_left red].
      rewrite gs_same by lia. rewrite gs_same by lia. rewrite Hpcs. rewrite zadd_zreg, zadd_zreg. reflexivity. }
    assert (Hal : Zmod.unsigned (Utility.add (pc sA) (ZToReg 16)) mod 4 = 0).
    { rewrite HpcA, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x3008 + 16) 4294967296) by lia. reflexivity. }
    destruct (jal_stepC DomU (of_hw h) User mem0 xa0 1 16 0x3008 sA mpA ltac:(lia) ltac:(lia) ltac:(lia) HpcA RA HiA
                (uenv_cons_fetchok b c xa0 h HU Hc 2 (Jal 1 16) eq_refl ltac:(lia)) Hal)
      as (mpJ & HdJ & HiJ & RJ).
    set (sJ := mkst (regs (setr sA 1 (Utility.add (pc sA) (ZToReg 4)))) (Utility.add (pc sA) (ZToReg 16)) (Utility.add (pc sA) (ZToReg 16))) in *.
    assert (HpcJ : pc sJ = ZToReg 0x3018) by (subst sJ; cbn [pc]; rewrite HpcA; rewrite zadd_zreg; reflexivity).
    assert (HspJ : getr sJ 2 = ZToReg 0x8000) by (subst sJ; rewrite getr_mkst_setr_other by lia; exact HspA).
    assert (HzA : Rz sA) by (subst sA; exact (Rz_run_red lA (reduce b) HlA HRz0)).
    assert (HzJ : Rz sJ) by (subst sJ; exact (Rz_mkst _ _ _ (Rz_setr _ 1 _ ltac:(lia) HzA))).
    (* gardes de la pile *)
    assert (HDst : forall x : W, 0x6000 <= Zmod.unsigned x < 0x8000 -> DomU x) by (intros x Hx; unfold DomU; left; lia).
    assert (HGst : forall addr, 0x6000 <= addr -> addr + 4 <= 0x8000 -> pmp_gate Execute (of_hw h) User Store addr 4 = true).
    { intros addr H1 H2. subst c. apply (pmp_gate_stack cfgP1 h Store addr 4 (or_intror eq_refl) Hpmp (or_intror eq_refl) ltac:(lia)).
      - intros E. exfalso. vm_compute in E. discriminate E.
      - intros _. split; lia. }
    (* prologue *)
    destruct (main_prefix_cons DomU (of_hw h) User mem0 xa0 sJ mpJ HDst HGst HpcJ HspJ HzJ RJ HiJ
                (conj (uenv_cons_fetchok b c xa0 h HU Hc 6 (Addi 30 2 0) eq_refl ltac:(lia))
                   (conj (uenv_cons_fetchok b c xa0 h HU Hc 7 (Addi 2 2 (-16)) eq_refl ltac:(lia)) I))
                (uenv_cons_fetchok b c xa0 h HU Hc 8 (Sw 2 30 0) eq_refl ltac:(lia))
                (uenv_cons_fetchok b c xa0 h HU Hc 9 (Sw 2 1 4) eq_refl ltac:(lia)))
      as (mp4 & s4 & Hd4 & Hi4 & R4 & Hpc4 & Hz4 & HM4 & Heq4).
    (* fin de main *)
    destruct (main_rest_cons DomU (of_hw h) User mem0 xa0 s4 mp4 Hpc4 Hz4 R4 Hi4
                (conj (uenv_cons_fetchok b c xa0 h HU Hc 10 (Addi 10 0 0) eq_refl ltac:(lia)) I)
                (uenv_cons_fetchok b c xa0 h HU Hc 11 (Jal 1 48) eq_refl ltac:(lia))
                (conj (uenv_cons_fetchok b c xa0 h HU Hc 23 (Addi 11 0 (-1)) eq_refl ltac:(lia))
                   (conj (uenv_cons_fetchok b c xa0 h HU Hc 24 (Addi 17 0 2) eq_refl ltac:(lia)) I)))
      as (mp8 & s8 & Hd8 & Hi8 & R8 & Hpc8 & Ha7 & Hz8 & HM8 & Hx1 & Heq8).
    exists mp8, s8. refine (conj _ (conj _ (conj Hi8 (conj R8 (conj Hpc8 (conj Ha7 (conj Hz8 (conj Hx1 _)))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ HdA HdJ) Hd4) Hd8).
    - pose proof (det_run_runN_app _ _ _ _ _ HdA HdJ) as Dc.
      pose proof (det_run_runN_app _ _ _ _ _ Dc Hd4) as Dp.
      exact (chain_seq User (2 + 1 + 4) 4 mp0 mp4 Dp
               (chain_seq User (2 + 1) 4 mp0 mpJ Dc
                  (chain_seq User 2 1 mp0 mpA HdA HMA (chain_one User mpA (proj2 (proj2 RA)))) HM4) HM8).
    - replace [Auipc 2 20480; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Addi 10 0 0; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2]
        with ([Auipc 2 20480; Addi 2 2 0; Jal 1 16] ++ [Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4] ++ [Addi 10 0 0; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2]) by reflexivity.
      rewrite !fold_left_app, Heq8, Heq4. rewrite (crt0_eq (reduce b)).
      reflexivity.
  Qed.

  Lemma ufetchable_ecall_cons (b : RiscvMachine.RiscvMachine) c h (mp : MPrivMachine)
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP1)
    (Hinv : code_invC (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp)
    (Hpc : RiscvMachine.getPc (getMachine (mpbase mp)) = ZToReg 0x3064) :
    ufetchable h (RiscvMachine.getPc (getMachine (mpbase mp))) (RiscvMachine.getMem (getMachine (mpbase mp)))
      (RiscvMachine.getXAddrs (getMachine (mpbase mp))) (CSRInstruction Ecall) /\
    Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp))) mod 4 = 0.
  Proof.
    pose proof HU as HU'. destruct HU' as (_ & _ & Hpmp & _ & _ & _ & HC & HX & _).
    destruct Hinv as [Hc1 Hc2].
    destruct (CodeAt_nth _ _ _ 25 (CSRInstruction Ecall) HC eq_refl) as (L & V).
    pose proof (XAt_nth _ _ _ 25 HX ltac:(lia)) as X.
    assert (E : processor.KernelSaves.adv (pcZ 0x3000) 25 = ZToReg 0x3064).
    { unfold pcZ. rewrite adv_zreg by lia. reflexivity. }
    rewrite E in L, X.
    assert (Hu : Zmod.unsigned (ZToReg 0x3064 : W) = 0x3064) by (rewrite unsigned_zreg; apply Z.mod_small; lia).
    rewrite Hpc. split; [|rewrite Hu; reflexivity].
    refine (conj (conj _ (conj _ V)) _).
    - unfold isXAddr4 in *. destruct X as (X0 & X1 & X2 & X3).
      refine (conj _ (conj _ (conj _ _))).
      + apply Hc2; [rewrite Hu; lia | exact X0].
      + apply Hc2; [ | exact X1]. rewrite (unsigned_add_small _ 1) by (try rewrite Hu; lia). rewrite Hu. lia.
      + apply Hc2; [ | exact X2]. rewrite (unsigned_add_small _ 2) by (try rewrite Hu; lia). rewrite Hu. lia.
      + apply Hc2; [ | exact X3]. rewrite (unsigned_add_small _ 3) by (try rewrite Hu; lia). rewrite Hu. lia.
    - rewrite (load_Z_ext (RiscvMachine.getMem (getMachine (mpbase mp))) (RiscvMachine.getMem b) (ZToReg 0x3064) 4); [exact L|].
      intros k Hk. apply Hc1. rewrite (unsigned_add_small _ (Z.of_nat k)) by (try rewrite Hu; lia). rewrite Hu. lia.
    - subst c. unfold pmp_fetchR. rewrite rtz_unsigned, Hu.
      exact (pmp_gate_code1 h 0x3064 4 Hpmp ltac:(lia) ltac:(lia) ltac:(lia)).
  Qed.
End C3.

Print Assumptions segment_main_cons.
Print Assumptions ufetchable_ecall_cons.
