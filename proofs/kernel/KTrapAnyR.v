(** * Interruptions, phase 2, lot L3 : conversion de l'arrivée d'une phase reprise en [TrapAnyG].

    [ut_resumeB] livre, à l'arrêt de la phase reprise [r], un état [t2] relié à un état de trap [t1] de la phase
    interrompue ([MRel cs0 t1 t1'], [C.RelS … t1' t2]).  [TrapAnyG_resume] en tire [TrapAnyG site (d ++ Lr) h_r t2] :
    l'état de trap de [h_r] (CSR de trap égaux à [of_hw (trap_hw_i h_r …)], par [C.CsrRelM] et les trois champs
    [mscratch], [mtie], [msie] de [r]), le site, la configuration PMP du pc, et l'environnement [UEnv] reconstruit
    par [UEnv_of_BC] depuis la conformité [BC K] de l'état d'arrêt à [r]. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7 KTrapG.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelConf processor.KernelConf2 processor.KernelUserNI processor.KernelPhase processor.KernelUser.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Utility.runsToNonDet riscv.Spec.Machine riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.Interface.
Require Import KChain8 KUCon KUtCsr KUtRel KUtRelC KDynBC KSiteExt.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

(** Deux CSR qui ont même image par [setscr _ 0] et mêmes [mscratch], [mtie], [msie] sont égaux. *)
Lemma csr_ext (a b : PrivRegs) : C.setscr a 0 = C.setscr b 0 -> C.tieOf a = C.tieOf b -> a = b.
Proof.
  destruct a, b; unfold C.setscr, C.tieOf; cbn. intros E T.
  inversion E; inversion T; subst; reflexivity.
Qed.

(** Deux HW de même [erase] : les CSR de leurs traps coïncident hors [mscratch], [mtie], [msie]. *)
Lemma setscr_trap (h h' : HW) md pc cause info :
  C.erase (of_hw h) = C.erase (of_hw h') ->
  C.setscr (of_hw (trap_hw_i h md pc cause info)) 0 = C.setscr (of_hw (trap_hw_i h' md pc cause info)) 0.
Proof.
  intros E.
  pose proof (f_equal r_mtvb E) as H1. pose proof (f_equal r_mtvm E) as H2. pose proof (f_equal r_mie E) as H3.
  pose proof (f_equal r_meie E) as H4. pose proof (f_equal r_msip E) as H5. pose proof (f_equal r_pmpcfg0 E) as H6.
  pose proof (f_equal r_pmpaddr0 E) as H7. pose proof (f_equal r_pmpaddr1 E) as H8. pose proof (f_equal r_pmpaddr2 E) as H9.
  pose proof (f_equal r_pmpaddr3 E) as H10. pose proof (f_equal r_tw E) as H11. pose proof (f_equal r_mprv E) as H12.
  cbn in H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12.
  unfold C.setscr, of_hw, trap_hw_i. cbn.
  rewrite H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12. reflexivity.
Qed.

Lemma tie_trap_hw (h : HW) md pc cause info :
  C.tieOf (of_hw (trap_hw_i h md pc cause info)) = C.tieOf (of_hw h).
Proof. reflexivity. Qed.

Lemma erase_trap_target (h h' : HW) : C.erase (of_hw h) = C.erase (of_hw h') -> trap_target h = trap_target h'.
Proof.
  intros E. pose proof (f_equal r_mtvb E) as H1. cbn in H1. unfold trap_target. cbn. rewrite H1. reflexivity.
Qed.

Lemma erase_pmpcfg0 (h h' : HW) : C.erase (of_hw h) = C.erase (of_hw h') -> h_pmpcfg0 h = h_pmpcfg0 h'.
Proof.
  intros E. exact (f_equal r_pmpcfg0 E).
Qed.

Section TrapAnyR.
  Context {UC : UCon} {SE : SiteExt UC}.

  Theorem TrapAnyG_resume P curp ctxs qs R m_r mc_r h_r h0 lg0 t1 t1' t2 (Lu Lr : list LogItem) cs0 X1 :
    Stat2 P -> Dyn P curp ctxs qs R m_r mc_r h_r -> UHi (RiscvMachine.getMem m_r) -> @hw_ok 32 h_r ->
    TrapAnyG (@site UC) lg0 h0 t1 -> MRel cs0 t1 t1' ->
    C.RelS X1 (C.tieOf (of_hw h_r)) Lu Lr t1' t2 ->
    C.erase (of_hw h0) = C.erase (of_hw h_r) ->
    BC (Kset_of P curp ctxs qs) m_r (getMachine (mpbase t2)) ->
    mpmode t2 = Machine /\ exists d, lg0 = (d ++ Lu)%list /\ TrapAnyG (@site UC) ((d ++ Lr)%list) h_r t2.
  Proof.
    intros HS HD Hhi Hok (m1 & mc1 & HTS1 & pcE & Hpc1 & Hsite1 & Hcfg1 & Henv1 & Hlog1) HMR HRel Her HBC.
    destruct HTS1 as (cause & info & mach1 & mcm1 & _ & _ & _ & Hc1 & Hi1 & Ht1 & Hp1 & Hn1 & Hr1 & Hm1 & Hx1 & Hl1).
    subst t1.
    destruct t1' as [ [b1' mc1'] csr1' md1' ]. destruct t2 as [ [b2 mc2] csr2 md2 ].
    cbn [mpbase mpcsrs mpmode getMachine getMetrics] in *.
    destruct HMR as (HM1 & HM2 & _ & _ & HM5).
    cbn [mpbase mpcsrs mpmode getMachine getMetrics] in HM1, HM2, HM5.
    destruct mach1 as [r1 p1 n1 mm1 x1 l1 tr1].
    destruct b1' as [r1' p1' n1' mm1' x1' l1' tr1'].
    cbn in HM5. destruct HM5 as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
    subst r1' p1' n1' x1' l1' tr1'.
    destruct HRel as (HB & HMd & HCR & HCM).
    cbn [mpbase mpcsrs mpmode getMachine getMetrics] in HB, HMd, HCR, HCM.
    destruct HCR as (HCRe & HCRt1 & HCRt2).
    cbn [mpbase mpcsrs mpmode getMachine getMetrics] in HCRt2.
    destruct b2 as [r2 p2 n2 mm2 x2 l2 tr2].
    destruct HB as (B1 & B2 & B3 & B4 & B5 & (d & B6 & B7)).
    cbn in B1, B2, B3, B4, B5, B6, B7.
    subst p2 n2 mm2.
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hp1, Hn1, Hr1, Hm1, Hx1, Hl1.
    assert (Hmd : md2 = Machine) by (rewrite <- HMd, <- HM2; reflexivity).
    subst md2.
    assert (Hcsr : csr2 = of_hw (trap_hw_i h_r User (regToZ_unsigned (RiscvMachine.getPc m1)) cause info)).
    { apply csr_ext.
      - rewrite <- (HCM (eq_sym HM2)). cbn. rewrite <- HM1.
        exact (setscr_trap h0 h_r User _ cause info Her).
      - rewrite HCRt2, tie_trap_hw. reflexivity. }
    split; [exact Hmd|].
    exists d. split.
    { rewrite <- Hlog1, <- Hl1. exact B6. }
    subst md1'.
    set (m2 := RiscvMachine.mkRiscvMachine r2 (RiscvMachine.getPc m1) (RiscvMachine.getNextPc m1) mm1' x2 l2 tr2).
    refine (ex_intro _ m2 (ex_intro _ mc2 (conj _ _))).
    - exists cause, info, (RiscvMachine.mkRiscvMachine r2 p1 n1 mm1' x2 l2 tr2), mc2.
      refine (conj Hok (conj eq_refl (conj eq_refl (conj Hc1 (conj Hi1 (conj _ (conj _ (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))))).
      + cbn [m2 RiscvMachine.getPc]. rewrite Hcsr. reflexivity.
      + rewrite Hp1. exact (erase_trap_target _ _ Her).
      + rewrite Hn1, (erase_trap_target _ _ Her). reflexivity.
    - exists pcE. cbn [m2 RiscvMachine.getPc RiscvMachine.getRegs RiscvMachine.getLog RiscvMachine.getMem RiscvMachine.getXAddrs].
      refine (conj Hpc1 (conj _ (conj _ (conj _ _)))).
      + rewrite Hr1 in B1. exact (site_agree pcE _ _ B1 Hsite1).
      + rewrite <- (erase_pmpcfg0 _ _ Her). exact Hcfg1.
      + exact (UEnv_of_BC P curp ctxs qs R m_r mc_r h_r _ HS HD Hhi HBC).
      + exact B7.
  Qed.
End TrapAnyR.

Print Assumptions TrapAnyG_resume.
