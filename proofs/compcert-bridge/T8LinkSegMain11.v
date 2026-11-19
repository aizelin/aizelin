(** * T8 (point (c) d'EcallLink) : [segment_main_prod], du reset utilisateur à l'[ecall] de [sys_send] (16 pas)

    [segment_main_prod] : pour une machine réelle [b] d'environnement utilisateur [UEnv c (getMem b) xa h] ([c = cfgP0]) au
    [pc] 0x2000 en début de cycle, la machine privilégiée [mp0 = mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User]
    exécute de façon déterministe 16 pas ([runN 16] : crt0 (3), prologue de [main] (5), calcul de l'adresse, [lbu], [jal],
    [addi a7, 1] (8)) et arrive en [mp'] avec :
    - [ModeChain User 16 mp0] : tous les états intermédiaires sont en mode utilisateur ;
    - [code_inv (getMem b) (getXAddrs b) mp'] : les octets du code et leurs xaddrs sont inchangés ;
    - [Rpm DomU (of_hw h) User (start s') mp'] avec [pc s' = 0x2074] (l'[ecall] de [sys_send]) et [a7 = 1].
    [T8LinkSegModesC.modeRun_of_chain] et [T8LinkPriv10.detsteps_runN] en font les hypothèses d'[ecall_link_prod]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.MetricLogging riscv.Platform.Run riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.PrivPlatform processor.PmpSpec processor.CsrSpec
  processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkCrt0 t8.T8LinkStart3 t8.T8PmpStack t8.T8LinkSegMain t8.T8LinkSegMain2 t8.T8LinkSegMain3
  t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkSegModes t8.T8Rz t8.T8LinkSegRz.
Require Import t8.T8StepsRed.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Arguments det_run : simpl never.

Section Seg.
  Context {mmio_spec : MMIOSpec}.

  Lemma uenv_fetchok (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hc : c = cfgP0) k i
    (Hk : nth_error prod_prog k = Some (IInstruction i)) (Hlt : (k < 39)%nat) :
    FetchOK (of_hw h) User (RiscvMachine.getMem b) xa (0x2000 + 4 * Z.of_nat k) i.
  Proof.
    destruct (uenv_prod_fetch b c xa h HU Hc k (IInstruction i) Hk Hlt) as (w & D & L & X & G).
    exists w. refine (conj D (conj L (conj X _))).
    assert (Hr : 0 <= 0x2000 + 4 * Z.of_nat k < 4294967296) by lia.
    rewrite rtz_unsigned, unsigned_zreg, Z.mod_small by lia. exact G.
  Qed.

  Lemma getr_mkst_setr_other (s : st) r r' v p q : r <> 0 -> r' <> r ->
    getr (mkst (regs (setr s r v)) p q) r' = getr s r'.
  Proof.
    intros H H'. unfold getr, setr.
    replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact H).
    cbn [regs]. replace (r' =? r) with false by (symmetry; apply Z.eqb_neq; exact H'). reflexivity.
  Qed.

  Theorem segment_main_prod (b : RiscvMachine.RiscvMachine) c h mc
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP0)
    (Hpc : RiscvMachine.getPc b = pcZ 0x2000)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4)) :
    exists mp' s', det_run interp_action_priv (runN 16)
        (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) tt mp' /\
      ModeChain User 16 (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) /\
      code_inv (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp' /\
      Rpm DomU (of_hw h) User (start s') mp' /\ pc s' = ZToReg 0x2074 /\ getr s' 17 = ZToReg 1 /\ Rz s' /\
      getr s' 8 = ZToReg 0 /\ getr s' 1 = ZToReg 0x2048 /\
      s' = fold_left (fun s i => redS i s) prod16 (reduce b).
  Proof.
    set (mp0 := mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User).
    set (mem0 := RiscvMachine.getMem b). set (xa0 := RiscvMachine.getXAddrs b).
    pose proof HU as HU'. destruct HU' as (_ & _ & Hpmp & _).
    destruct (start_rm b c xa0 h HU) as (Rm0 & HRz0).
    assert (Hst : start (reduce b) = reduce b).
    { unfold start, reduce. cbn [pc]. rewrite <- Hnpc. reflexivity. }
    assert (Rp : Rpm DomU (of_hw h) User (start (reduce b)) mp0).
    { rewrite Hst. refine (conj Rm0 (conj eq_refl eq_refl)). }
    assert (Hpcs : pc (reduce b) = ZToReg 0x2000) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    assert (Hinv0 : code_inv mem0 xa0 mp0) by (split; [intros a _; reflexivity | intros a _ H; exact H]).
    (* crt0 : Auipc 2 16384 ; Addi 2 2 0 ; Jal 1 16 *)
    set (lA := [Auipc 2 16384; Addi 2 2 0]).
    assert (HlA : all_rf lA) by (cbn; repeat split; lia).
    assert (FA : FetchAll (of_hw h) User mem0 xa0 0x2000 lA).
    { split; [exact (uenv_fetchok b c xa0 h HU Hc 0 (Auipc 2 16384) eq_refl ltac:(lia))|].
      split; [exact (uenv_fetchok b c xa0 h HU Hc 1 (Addi 2 2 0) eq_refl ltac:(lia)) | exact I]. }
    destruct (straight_line DomU (of_hw h) User mem0 xa0 lA 0x2000 (reduce b) mp0 HlA ltac:(lia) ltac:(cbn; lia) Hpcs Rp Hinv0 FA)
      as (mpA & HdA & HiA & RA & HMA).
    set (sA := run_red lA (reduce b)) in *.
    assert (HpcA : pc sA = ZToReg 0x2008).
    { assert (E1 : pc (red (Auipc 2 16384) (reduce b)) = ZToReg (0x2000 + 4)) by (apply red_pc; [cbn; lia | exact Hpcs]).
      exact (red_pc (Addi 2 2 0) _ _ ltac:(cbn; lia) E1). }
    assert (HspA : getr sA 2 = ZToReg 0x6000).
    { subst sA lA. cbn [run_red fold_left red].
      rewrite gs_same by lia. rewrite gs_same by lia. rewrite Hpcs. rewrite zadd_zreg, zadd_zreg. reflexivity. }
    assert (Hal : Zmod.unsigned (Utility.add (pc sA) (ZToReg 16)) mod 4 = 0).
    { rewrite HpcA, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x2008 + 16) 4294967296) by lia. reflexivity. }
    destruct (jal_step DomU (of_hw h) User mem0 xa0 1 16 0x2008 sA mpA ltac:(lia) ltac:(lia) ltac:(lia) HpcA RA HiA
                (uenv_fetchok b c xa0 h HU Hc 2 (Jal 1 16) eq_refl ltac:(lia)) Hal)
      as (mpJ & HdJ & HiJ & RJ).
    set (sJ := mkst (regs (setr sA 1 (Utility.add (pc sA) (ZToReg 4)))) (Utility.add (pc sA) (ZToReg 16)) (Utility.add (pc sA) (ZToReg 16))) in *.
    assert (HpcJ : pc sJ = ZToReg 0x2018) by (subst sJ; cbn [pc]; rewrite HpcA; rewrite zadd_zreg; reflexivity).
    assert (HspJ : getr sJ 2 = ZToReg 0x6000) by (subst sJ; rewrite getr_mkst_setr_other by lia; exact HspA).
    assert (HzA : Rz sA) by (subst sA; exact (Rz_run_red lA (reduce b) HlA HRz0)).
    assert (HzJ : Rz sJ) by (subst sJ; exact (Rz_mkst _ _ _ (Rz_setr _ 1 _ ltac:(lia) HzA))).
    (* gardes de la pile et de l'octet lu *)
    assert (HDst : forall x : W, 0x4000 <= Zmod.unsigned x < 0x6000 -> DomU x) by (intros x Hx; unfold DomU; left; lia).
    assert (HGst : forall addr, 0x4000 <= addr -> addr + 4 <= 0x6000 -> pmp_gate Execute (of_hw h) User Store addr 4 = true).
    { intros addr H1 H2. subst c. apply (pmp_gate_stack cfgP0 h Store addr 4 (or_introl eq_refl) Hpmp (or_intror eq_refl) ltac:(lia)).
      - intros _. split; assumption.
      - intros E. exfalso. vm_compute in E. discriminate E. }
    assert (HDrd : DomU (ZToReg 0x20a0)).
    { unfold DomU. right. unfold CodeReg. right. right. exists 0. split; [lia | reflexivity]. }
    assert (HGrd : pmp_gate Execute (of_hw h) User (ld_access Execute) 0x20a0 1 = true).
    { subst c. exact (pmp_load_code0 h (ld_access Execute) 0x20a0 1 Hpmp (or_introl eq_refl) ltac:(lia) ltac:(lia) ltac:(lia)). }
    (* prologue *)
    destruct (main_prefix_prod DomU (of_hw h) User mem0 xa0 sJ mpJ HDst HGst HpcJ HspJ HzJ RJ HiJ
                ((conj (uenv_fetchok b c xa0 h HU Hc 6 (Addi 30 2 0) eq_refl ltac:(lia))
                   (conj (uenv_fetchok b c xa0 h HU Hc 7 (Addi 2 2 (-16)) eq_refl ltac:(lia)) I)))
                (uenv_fetchok b c xa0 h HU Hc 8 (Sw 2 30 0) eq_refl ltac:(lia))
                (uenv_fetchok b c xa0 h HU Hc 9 (Sw 2 1 4) eq_refl ltac:(lia))
                (uenv_fetchok b c xa0 h HU Hc 10 (Sw 2 8 8) eq_refl ltac:(lia)))
      as (mp5 & s5 & Hd5 & Hi5 & R5 & Hpc5 & _ & Hz5 & HM5 & Hs5).
    (* fin de main *)
    destruct (main_rest_prod DomU (of_hw h) User mem0 xa0 s5 mp5 HDrd HGrd Hpc5 Hz5 R5 Hi5
                (conj (uenv_fetchok b c xa0 h HU Hc 11 (Addi 8 0 0) eq_refl ltac:(lia))
                   (conj (uenv_fetchok b c xa0 h HU Hc 12 (Addi 10 0 0) eq_refl ltac:(lia)) I))
                (conj (uenv_fetchok b c xa0 h HU Hc 13 (Auipc 11 0) eq_refl ltac:(lia))
                   (conj (uenv_fetchok b c xa0 h HU Hc 14 (Addi 11 11 108) eq_refl ltac:(lia))
                      (conj (uenv_fetchok b c xa0 h HU Hc 15 (Add 13 11 8) eq_refl ltac:(lia)) I)))
                (uenv_fetchok b c xa0 h HU Hc 16 (Lbu 11 13 0) eq_refl ltac:(lia))
                (uenv_fetchok b c xa0 h HU Hc 17 (Jal 1 44) eq_refl ltac:(lia))
                (conj (uenv_fetchok b c xa0 h HU Hc 28 (Addi 17 0 1) eq_refl ltac:(lia)) I))
      as (mp8 & s8 & Hd8 & Hi8 & R8 & Hpc8 & Ha7 & Hz8 & HM8 & H8e & H1e & Hs8).
    exists mp8, s8. refine (conj _ (conj _ (conj Hi8 (conj R8 (conj Hpc8 (conj Ha7 (conj Hz8 (conj H8e (conj H1e _))))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ HdA HdJ) Hd5) Hd8).
    - pose proof (det_run_runN_app _ _ _ _ _ HdA HdJ) as Dc.
      pose proof (det_run_runN_app _ _ _ _ _ Dc Hd5) as Dp.
      exact (chain_seq User (2 + 1 + 5) 8 mp0 mp5 Dp
               (chain_seq User (2 + 1) 5 mp0 mpJ Dc
                  (chain_seq User 2 1 mp0 mpA HdA HMA (chain_one User mpA (proj2 (proj2 RA)))) HM5) HM8).
    - rewrite Hs8, Hs5. subst sJ. unfold prod16. cbn [fold_left redS run_red jalst]. reflexivity.
  Qed.
End Seg.

Print Assumptions segment_main_prod.
