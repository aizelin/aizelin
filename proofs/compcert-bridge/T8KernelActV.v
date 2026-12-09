(** * T8 (relais) : [ecall_exec_actV], [ecall_exec_act] avec l automate [KOut.Auto] propagé d un bout à l autre du tour

    Copie de [T8KernelAct.ecall_exec_act] (inchangé) pour l image : [phaseSV] (qui exporte [TrapVal] et le journal) à la place de
    [phaseS], et [T8AutoNextW.auto_next_w] à chaque frontière de tranche : depuis un état [Auto k] au journal [outlog k]
    (début du tour), la sortie est un état [NextRoundAK] : [NextRoundA] plus [GoodOW k3] sur les mêmes témoins (journal
    [outlog k3] et [Auto k3]).  Le noyau est inchangé. *)
Require Import Coq.Lists.List.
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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.
Require Import KChain9 KChain10 KIsoMem.
Require Import coqutil.Word.LittleEndianList.
Require Import KHwInv KImageHex2 t8.T8Kernel processor.KernelPmpProc processor.KernelPmpSnip.
Require KOut KImageHex.
Require compcert.common.Memory compcert.common.Values compcert.common.AST compcert.lib.Integers.
Require Import t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Validate t8.T8Real.
Require Import t8.T8KernelSp.
Local Open Scope Z_scope.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Require Import t8.T8KernelAct t8.T8KernelSpV t8.T8AutoNextW.

(** [NextRoundA] plus l'automate de [KOut] sur les mêmes témoins : journal [outlog k3] et [Auto k3]. *)
Definition NextRoundAK (P : Params) (cs : CS) (curp : word) (ctxs : list word) (qs : list (list word * list word)) (regs : regsT)
  (s2 : MPrivMachine) (k3 : nat) : Prop :=
  exists curp2 ctxs2 qs2 R2 m2 mc2 h22,
    s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
    Dyn P curp2 ctxs2 qs2 R2 m2 mc2 h22 /\ PmpAny h22 /\ UHi (RiscvMachine.getMem m2) /\
    RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) /\
    USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8) /\
    CtxAll (pr_npn P) ctxs2 /\ PmpPc (RiscvMachine.getPc m2) h22 /\ AbsRun P cs (cs_of curp2 ctxs2 qs2) /\
    W2N curp2 = W2N curp /\ (DiffInv ctxs -> DiffInv ctxs2) /\
    MsgExtra P curp ctxs qs regs ctxs2 qs2 /\ GoodOW k3 curp2 ctxs2 qs2 m2.

Lemma NextRoundAK_NextRoundA P cs curp ctxs qs regs s2 k3 : NextRoundAK P cs curp ctxs qs regs s2 k3 -> NextRoundA P cs curp ctxs qs regs s2.
Proof.
  intros (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _).
  exists curp2, ctxs2, qs2, R2, m2, mc2, h22.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 H12))))))))))).
Qed.

Lemma NextRoundAK_NextRound P cs curp ctxs qs regs s2 k3 : NextRoundAK P cs curp ctxs qs regs s2 k3 -> NextRound P cs curp ctxs s2.
Proof. intros H. exact (NextRoundA_NextRound _ _ _ _ _ _ _ (NextRoundAK_NextRoundA _ _ _ _ _ _ _ _ H)). Qed.

(** Le journal de sortie grandit à chaque caractère. *)
Lemma outlog_S_ne k : KOut.outlog (S k) <> KOut.outlog k.
Proof.
  intro H. assert (E : length (KOut.outlog (S k)) = length (KOut.outlog k)) by (rewrite H; reflexivity).
  cbn [KOut.outlog] in E. unfold cons_out in E. rewrite KOut.msgw_ne_mod in E.
  cbv beta iota in E. cbn [length] in E. lia.
Qed.

(** Hors du consommateur, une reprise n'est jamais au pc 0x3068 : [phase_log] ne change pas le journal. *)
Lemma auto_nowrite_pc k curp ctxs qs m : KOut.Auto k curp ctxs qs m -> W2N curp <> 1%nat ->
  Utility.reg_eqb (RiscvMachine.getPc m) (pcZ 0x3068) = false.
Proof.
  intros HA Hne. unfold KOut.Auto in HA. cbv zeta in HA.
  destruct HA as [ H | [ H | [ H | [ H | [ H | [ H | [ H | [ H | [ H | [ H | H ] ] ] ] ] ] ] ] ] ];
    destruct H as (Hw & Hpc & _);
    first [ (exfalso; apply Hne; exact Hw) | (rewrite Hpc; vm_compute; reflexivity) ].
Qed.

(** Une tranche : de [GoodOW k] au début de la tranche, un [GoodOW k'] sur les témoins de [NextW] ; et si la tranche
    n'écrit rien ([phase_log] neutre), [k' = k]. *)
Lemma auto_next_k k curp ctxs qs R m0 mc0 h0 t s' b_in h' curp' ctxs' qs' R' m mc h2 :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> KOut.Auto k curp ctxs qs m0 -> RiscvMachine.getLog m0 = KOut.outlog k ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWB imgP curp ctxs qs t s' b_in h' curp' ctxs' qs' R' m mc h2 ->
  exists k', GoodOW k' curp' ctxs' qs' m /\
    (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (KOut.outlog k) = KOut.outlog k -> k' = k).
Proof.
  intros HD HA Hlg HTV HL HB. rewrite Hlg in HL.
  destruct (auto_next_w k curp ctxs qs R m0 mc0 h0 t s' b_in h' curp' ctxs' qs' R' m mc h2 HD HA HTV HL HB) as [(H & _) | H].
  - exists k. exact (conj H (fun _ => eq_refl)).
  - exists (S k). refine (conj H _). intros Hnw. exfalso.
    destruct HB as (_ & (Hs & _) & _).
    assert (E : logOf s' = RiscvMachine.getLog m) by (rewrite Hs; reflexivity).
    destruct H as (Hgl & _).
    apply (outlog_S_ne k). rewrite <- Hgl, <- E, HL. exact Hnw.
Qed.

Section ChainSTV.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Local Notation P := imgP.

  Theorem ecall_exec_actV (HS2 : Stat2 P) (HK : KSafeGWS P) (HnP : pr_npn P = 3%nat)
    k cs curp ctxs qs R m0 mc0 h0
    (Hlog0 : RiscvMachine.getLog m0 = KOut.outlog k) (HA0 : KOut.Auto k curp ctxs qs m0)
    (HD : Dyn P curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
    (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
    (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
    (Hctx : CtxAll (pr_npn P) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun P cs (cs_of curp ctxs qs))
    (Hdiff : Hd3 ctxs curp) :
    UT (G0 m0 mc0 h0)
      (fun t => mpmode t = Machine /\
         exists m mc pcE,
           TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
           RiscvMachine.getPc m = pcZ pcE /\ TrapSite pcE (RiscvMachine.getRegs m) /\
           Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\
           runsToNonDet.runsTo XS t
             (fun s2 => (exists c1, ExecOut P (h_pmpcfg0 h0) (W2N curp) qs m s2 c1) /\
                        exists k3, NextRoundAK P cs curp ctxs qs (RiscvMachine.getRegs m) s2 k3 /\
                          (W2N curp = 1%nat -> phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (KOut.outlog k) = KOut.outlog k -> k3 = k))).
  Proof.
    destruct Hdiff as (HDI0 & Hp2lt).
    pose proof (dyn_len imgP curp ctxs qs R m0 mc0 h0 HD) as (Hlen & Hcurlt).
    pose proof (phaseSV Hled imgP HS2 HK cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs) as U1.
    unfold UT. eapply runsToNonDet.runsTo_weaken; [exact U1|].
    intros t1 (Hmode1 & HTV1 & (lg & HTA1) & (m1x & mc1x & HTS1x & HRam1) & HRT1).
    refine (conj Hmode1 _).
    destruct HTA1 as (m & mc & HTS1 & pcE & Hpcm & Hsite & _).
    assert (Hal : Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\ Zmod.unsigned (RiscvMachine.getPc m) + 4 < 4294967296).
    { rewrite Hpcm. unfold pcZ.
      destruct Hsite as [ (E & _) | [ (E & _) | [ (E & _) | [ (E & _) | [ (E & _) | (E & _) ] ] ] ] ]; subst pcE;
        rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); split; reflexivity || lia. }
    exists m, mc, pcE. refine (conj HTS1 (conj Hpcm (conj Hsite (conj (proj1 Hal) _)))).
    refine (RT_XS _ _ _ HRT1 _).
    intros s1 (HLG1 & HG1 & HNW1 & HSP1 & HHI1 & HISO1).
    destruct HNW1 as (b_in1 & h1' & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & HB1).
    pose proof HB1 as HB1c.
    destruct HB1c as (Ht1 & (Hs1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1) & Hcur1 & (Hlq1 & Hag1) & Htrap1 & _).
    destruct (auto_next_k k curp ctxs qs R m0 mc0 h0 t1 s1 b_in1 h1' curp1 ctxs1 qs1 R1 m1 mc1 h21 HD HA0 Hlog0 HTV1 HLG1 HB1) as (k1 & (Hlog1 & HA1) & Hk1).
    pose proof (phaseSV Hled imgP HS2 HK cs curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 Hpa1 Huh1 Hnn1 Hus1 Hca1 Hpp1 (AbsRun_trans _ _ _ _ Habs Hab1)) as U2.
    rewrite Hs1.
    refine (UT_XS _ _ _ U2 _).
    intros t2 (_ & HTV2 & _ & (m2x & mc2x & HTS2x & _) & HRT2).
    refine (RT_XS _ _ _ HRT2 _).
    intros s2 (HLG2 & HG2 & HNW2 & HSP2 & HHI2 & HISO2).
    destruct HNW2 as (b_in2 & h2' & curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & HB2).
    pose proof HB2 as HB2c.
    destruct HB2c as (Ht2 & (Hs2 & HD2 & Hpa2 & Huh2 & Hnn2 & Hus2 & Hca2 & Hpp2 & Hab2) & Hcur2 & (Hlq2 & Hag2) & Htrap2 & _).
    destruct (auto_next_k k1 curp1 ctxs1 qs1 R1 m1 mc1 h21 t2 s2 b_in2 h2' curp2 ctxs2 qs2 R2 m2 mc2 h22 HD1 HA1 Hlog1 HTV2 HLG2 HB2) as (k2 & (Hlog2 & HA2) & Hk2).
    pose proof (phaseSV Hled imgP HS2 HK cs curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2 Hpa2 Huh2 Hnn2 Hus2 Hca2 Hpp2
                  (AbsRun_trans _ _ _ _ (AbsRun_trans _ _ _ _ Habs Hab1) Hab2)) as U3.
    rewrite Hs2.
    refine (UT_XS _ _ _ U3 _).
    intros t3 (_ & HTV3 & _ & (m3x & mc3x & HTS3x & _) & HRT3).
    refine (RT_XS _ _ _ HRT3 _).
    intros s3 (HLG3 & _ & HNW3 & HSP3 & HHI3 & HISO3).
    apply runsToNonDet.runsToDone.
    destruct HNW3 as (b_in3 & h3' & curp3 & ctxs3 & qs3 & R3 & m3 & mc3 & h23 & HB3).
    pose proof HB3 as HB3c.
    destruct HB3c as (Ht3 & (Hs3 & HD3 & Hpa3 & Huh3 & Hnn3 & Hus3 & Hca3 & Hpp3 & Hab3) & Hcur3 & (Hlq3 & Hag3) & Htrap3 & Hpc3 & Hregs3).
    destruct (auto_next_k k2 curp2 ctxs2 qs2 R2 m2 mc2 h22 t3 s3 b_in3 h3' curp3 ctxs3 qs3 R3 m3 mc3 h23 HD2 HA2 Hlog2 HTV3 HLG3 HB3) as (k3 & HGo3 & Hk3).
    pose proof (dyn_len imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1) as (Hlen1 & Hc1lt).
    pose proof (dyn_len imgP curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2) as (Hlen2 & Hc2lt).
    pose proof Hcur1 as Hcur1o. pose proof Hcur2 as Hcur2o.
    rewrite HnP in Hlen, Hlen1, Hlen2, Hcurlt, Hc1lt, Hc2lt, Hcur1, Hcur2, Hcur3. cbn in Hlen, Hlen1, Hlen2.
    assert (Hlen' : (Datatypes.length ctxs = 108)%nat) by exact Hlen.
    assert (Hlen1' : (Datatypes.length ctxs1 = 108)%nat) by exact Hlen1.
    assert (Hlen2' : (Datatypes.length ctxs2 = 108)%nat) by exact Hlen2.
    apply (ctxs_k_trap_of (W2N curp) (getRegs b_in1) h1' ctxs ctxs1 (lenok _ 3 _ _ Hlen eq_refl Hcurlt) (trapstate_nomci _ _ _ HTS1x b_in1 h1' Ht1)) in Htrap1.
    apply (ctxs_k_trap_of (W2N curp1) (getRegs b_in2) h2' ctxs1 ctxs2 (lenok _ 3 _ _ Hlen1 eq_refl Hc1lt) (trapstate_nomci _ _ _ HTS2x b_in2 h2' Ht2)) in Htrap2.
    apply (ctxs_k_trap_of (W2N curp2) (getRegs b_in3) h3' ctxs2 ctxs3 (lenok _ 3 _ _ Hlen2 eq_refl Hc2lt) (trapstate_nomci _ _ _ HTS3x b_in3 h3' Ht3)) in Htrap3.
    pose proof Hag1 as Hag1k. pose proof Hag2 as Hag2k. pose proof Hag3 as Hag3k.
    rewrite (decode_k_sync _ _ _ (irq_of_entry (W2N curp) (getRegs b_in1) h1' ctxs (lenok _ 3 _ _ Hlen eq_refl Hcurlt) (trapstate_nomci _ _ _ HTS1x b_in1 h1' Ht1))) in Hag1.
    rewrite (decode_k_sync _ _ _ (irq_of_entry (W2N curp1) (getRegs b_in2) h2' ctxs1 (lenok _ 3 _ _ Hlen1 eq_refl Hc1lt) (trapstate_nomci _ _ _ HTS2x b_in2 h2' Ht2))) in Hag2.
    rewrite (decode_k_sync _ _ _ (irq_of_entry (W2N curp2) (getRegs b_in3) h3' ctxs2 (lenok _ 3 _ _ Hlen2 eq_refl Hc2lt) (trapstate_nomci _ _ _ HTS3x b_in3 h3' Ht3))) in Hag3.
    pose proof (cur3_facts (W2N curp) (W2N curp1) (W2N curp2) (W2N curp3) Hcurlt Hcur1 Hcur2 Hcur3) as Hall.
    destruct Hall as (Hq & Hr & Hpq & Hpr & Hp3).
    assert (HDI1 : DiffInv ctxs1) by exact (diff_step (W2N curp) _ _ ctxs ctxs1 Hcurlt Hlen Htrap1 HDI0).
    assert (HDI2 : DiffInv ctxs2) by exact (diff_step (W2N curp1) _ _ ctxs1 ctxs2 Hc1lt Hlen1 Htrap2 HDI1).
    refine (conj _ _).
    2: { (* l'etat du tour suivant *)
      assert (Hbr : getRegs b_in1 = RiscvMachine.getRegs m).
      { pose proof HTS1 as HTS1b.
        destruct HTS1b as (cause0 & info0 & mach0 & mc0' & _ & _ & _ & _ & _ & Ht0 & _ & _ & Hregs0 & _).
        cbn [mpbase getMachine] in Hregs0.
        rewrite Ht0 in Ht1.
        pose proof (f_equal mpbase Ht1) as Hb0. cbn in Hb0. rewrite <- Hb0. cbn. exact Hregs0. }
      exists k3. refine (conj _ _).
      2: { intros Hw1 Hnw.
           assert (E1 : k1 = k) by exact (Hk1 Hnw). subst k1.
           assert (Hc1 : W2N curp1 = 2%nat) by (rewrite Hcur1, Hw1; reflexivity).
           assert (Hc2 : W2N curp2 = 0%nat) by (rewrite Hcur2, Hc1; reflexivity).
           assert (E2 : k2 = k).
           { apply Hk2. apply KOut.phase_log_not. exact (auto_nowrite_pc _ _ _ _ _ HA1 ltac:(rewrite Hc1; discriminate)). }
           subst k2.
           apply Hk3. apply KOut.phase_log_not. exact (auto_nowrite_pc _ _ _ _ _ HA2 ltac:(rewrite Hc2; discriminate)). }
      exists curp3, ctxs3, qs3, R3, m3, mc3, h23.
      refine (conj Hs3 (conj HD3 (conj Hpa3 (conj Huh3 (conj Hnn3 (conj Hus3 (conj Hca3 (conj Hpp3 (conj _ (conj Hp3 (conj _ (conj _ HGo3)))))))))))).
      - exact (AbsRun_trans _ _ _ _ (AbsRun_trans _ _ _ _ (AbsRun_trans _ _ _ _ Habs Hab1) Hab2) Hab3).
      - intro D. refine (diff_step (W2N curp2) _ _ ctxs2 ctxs3 Hc2lt Hlen2 Htrap3 _).
        refine (diff_step (W2N curp1) _ _ ctxs1 ctxs2 Hc1lt Hlen1 Htrap2 _).
        exact (diff_step (W2N curp) _ _ ctxs ctxs1 Hcurlt Hlen Htrap1 D).
      - exists h1', ctxs1, qs1, curp1, (getRegs b_in2), h2', ctxs2, qs2, curp2, (getRegs b_in3), h3'.
        refine (conj Hcur1o (conj Hcur2o (conj _ (conj _ (conj _ _))))).
        + unfold PhaseAg. rewrite <- Hbr. exact Hag1k.
        + unfold PhaseAg. exact Hag2k.
        + unfold PhaseAg. exact Hag3k.
        + rewrite <- Hbr. exact (irq_of_entry (W2N curp) (getRegs b_in1) h1' ctxs (lenok _ 3 _ _ Hlen eq_refl Hcurlt) (trapstate_nomci _ _ _ HTS1x b_in1 h1' Ht1)). }
    exists (c1_of (W2N curp)).
    exists m3, mc3, h23. refine (conj Hs3 _).
    (* le trap du premier cycle *)
    pose proof HTS1 as HTS1c.
    destruct HTS1c as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & Hregs' & Hmem' & _).
    cbn [mpbase getMachine] in Hregs', Hmem'.
    rewrite Ht in Ht1.
    pose proof (f_equal mpbase Ht1) as Hb. pose proof (f_equal mpcsrs Ht1) as Hcs.
    cbn in Hb, Hcs. subst b_in1.
    assert (Hmepc : h_mepc h1' = Zmod.unsigned (RiscvMachine.getPc m)).
    { pose proof (f_equal r_mepc Hcs) as E. cbn in E. cbv [trap_hw_i] in E. cbn [h_mepc] in E.
      unfold regToZ_unsigned in E. rewrite <- E. apply t8.T8Kernel.land_m4. exact (proj1 Hal). }
    pose proof (ctxs_roundtrip3 (W2N curp) (W2N curp1) (W2N curp2) 3 (RiscvMachine.getRegs mach') h1' ctxs ctxs1 (getRegs b_in2) h2' ctxs2
                  (getRegs b_in3) h3' ctxs3 Hpq Hpr Hcurlt Hq Hr Hlen Htrap1 Htrap2 Htrap3) as (RR & RP).
    destruct (own_c1 (W2N curp) (W2N curp1) (W2N curp2) Hp2lt Hcur1 Hcur2) as (Hoc1 & Hoc2).
    pose proof (dyn_cfgI P curp ctxs qs R m0 mc0 h0 HD HDI0 Hcurlt) as Hc0.
    pose proof (dyn_cfgI P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 HDI1 Hq) as Hc1.
    pose proof (dyn_cfgI P curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2 HDI2 Hr) as Hc2.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
    - intros r0 Hr0 N11. rewrite (Hregs3 r0 Hr0), Hp3.
      exact (eq_trans (RR r0 Hr0 N11) (f_equal (fun rr => MinimalMMIO.getReg rr r0) Hregs')).
    - rewrite Hs3 in HSP3. unfold SpResume in HSP3. cbn [mpbase getMachine] in HSP3.
      rewrite HnP, <- Hcur3, Hp3 in HSP3. rewrite HSP3.
      rewrite (ctxs_other_trap (W2N curp) (W2N curp1) 2 3 (getRegs b_in2) h2' ctxs1 ctxs2 Hpq Hcurlt Hq Hlen1 ltac:(lia) ltac:(lia) Htrap2).
      destruct Htrap1 as (Htl & Htu & Htp).
      assert (Hbound : (36 * W2N curp + 35 <= Datatypes.length ctxs)%nat) by lia.
      assert (Hle : length (entry_ctxs (W2N curp) (RiscvMachine.getRegs mach') h1' ctxs) = length ctxs) by (apply length_entry_ctxs; exact Hbound).
      rewrite (Htu (36 * W2N curp + 2)%nat).
      + rewrite (nth_entry_2 (W2N curp) _ h1' ctxs Hbound).
        exact (f_equal (fun rr => MinimalMMIO.getReg rr 2) Hregs').
      + refine (Nat.lt_le_trans _ (Datatypes.length ctxs) _ _ (Nat.eq_le_incl _ _ (eq_sym Hle))); lia.
      + rewrite mod36 by lia. discriminate.
      + lia.
    - refine (eq_trans Hpc3 _). rewrite Hp3, RP, Hmepc. exact (pc_plus4 _ (proj1 Hal) (proj2 Hal)).
    - intros x Hx Hown.
      destruct (Hoc1 x (KOwnHi.notOwnStH _ _ Hown)) as (Hnq & Hnr).
      pose proof (HISO3 x Hx ltac:(change (~ KOwnHi.OwnStH (h_pmpcfg0 h22) x); rewrite Hc2; exact (nOH _ _ _ Hown Hnr))) as H3. rewrite Hs3 in H3. cbn [mpbase getMachine] in H3.
      pose proof (HISO2 x Hx ltac:(change (~ KOwnHi.OwnStH (h_pmpcfg0 h21) x); rewrite Hc1; exact (nOH _ _ _ Hown Hnq))) as H2. rewrite Hs2 in H2. cbn [mpbase getMachine] in H2.
      pose proof (HHI1 x Hx) as H1. rewrite Hs1, Ht in H1. cbn [mpbase getMachine] in H1.
      exact (eq_trans H3 (eq_trans H2 (eq_trans H1 (f_equal (fun mm => map.get mm x) Hmem')))).
    - intros x Hx.
      pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as E0.
      pose proof (UEnv_of_Dyn P curp3 ctxs3 qs3 R3 m3 mc3 h23 HS2 HD3 Huh3) as E3.
      pose proof (UEnv_code_same _ _ _ _ _ _ _ _ E3 E0 x Hx) as Hc.
      assert (HmemEq : RiscvMachine.getMem m = RiscvMachine.getMem m1x).
      { destruct HTS1x as (c2' & i2 & mb & mcb & _ & _ & _ & _ & _ & Htb & _ & _ & _ & Hmb & _).
        cbn [mpbase getMachine] in Hmb.
        pose proof (f_equal (fun y => RiscvMachine.getMem (getMachine (mpbase y))) (eq_trans (eq_sym Ht) Htb)) as E.
        cbn in E. rewrite Hmem' in E. rewrite E. exact Hmb. }
      rewrite Hc, HmemEq.
      exact (eq_sym (proj1 (proj2 HRam1) x (CodeReg_low x Hx))).
    - (* les regions du processus et de l'autre processus qui possede de la memoire sont disjointes *)
      rewrite Hc0. exact Hoc2.
    - (* domaine : RAM utilisateur, code et rodata sont en memoire dans [m] et [m3] *)
      intros x Hx.
      pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as E0.
      pose proof (UEnv_of_Dyn P curp3 ctxs3 qs3 R3 m3 mc3 h23 HS2 HD3 Huh3) as E3.
      assert (HmemEq : RiscvMachine.getMem m = RiscvMachine.getMem m1x).
      { destruct HTS1x as (c2' & i2 & mb & mcb & _ & _ & _ & _ & _ & Htb & _ & _ & _ & Hmb & _).
        cbn [mpbase getMachine] in Hmb.
        pose proof (f_equal (fun y => RiscvMachine.getMem (getMachine (mpbase y))) (eq_trans (eq_sym Ht) Htb)) as E.
        cbn in E. rewrite Hmem' in E. rewrite E. exact Hmb. }
      destruct Hx as [Hram | Hcode].
      + split.
        * rewrite HmemEq.
          destruct E0 as (_ & _ & _ & _ & _ & Ram0 & _).
          pose proof (Ram0 x Hram) as N0.
          destruct (map.get (RiscvMachine.getMem m0) x) as [v|] eqn:Ev; [|exfalso; apply N0; reflexivity].
          destruct ((proj1 (proj1 HRam1)) x v Ev) as (v2 & H2). rewrite H2. discriminate.
        * destruct E3 as (_ & _ & _ & _ & _ & Ram3 & _). exact (Ram3 x Hram).
      + split.
        * rewrite HmemEq.
          rewrite (proj1 (proj2 HRam1) x (CodeReg_low x Hcode)).
          exact (UEnv_code_mapped _ _ _ _ E0 x Hcode).
        * exact (UEnv_code_mapped _ _ _ _ E3 x Hcode).
    - (* la valeur reprise dans a1 : tete de la file de l'endpoint pour une reception *)
      assert (Hnpn : (W2N curp < pr_npn P)%nat) by (rewrite HnP; exact Hcurlt).
      assert (Hbound : (36 * W2N curp + 35 <= Datatypes.length ctxs)%nat) by lia.
      assert (Hbound1 : (36 * W2N curp1 + 35 <= Datatypes.length ctxs1)%nat) by lia.
      assert (Hbound2 : (36 * W2N curp2 + 35 <= Datatypes.length ctxs2)%nat) by lia.
      assert (In11 : In 11 save_regs) by exact (in_save_regs 11 ltac:(lia) ltac:(discriminate)).
      assert (In17 : In 17 save_regs) by exact (in_save_regs 17 ltac:(lia) ltac:(discriminate)).
      assert (In10 : In 10 save_regs) by exact (in_save_regs 10 ltac:(lia) ltac:(discriminate)).
      pose proof (proj1 Hag3 (W2N curp) Hnpn) as A3.
      pose proof (proj1 Hag2 (W2N curp) Hnpn) as A2.
      pose proof (proj1 Hag1 (W2N curp) Hnpn) as A1.
      rewrite (Hregs3 11 In11), Hp3. change (Z.to_nat 11) with 11%nat.
      transitivity (AbsKernel.locals (absOf ctxs2 qs2) (W2N curp)).
      + change (nth (36 * W2N curp + 11) ctxs3 (bits.of_Z 32 0)) with (AbsKernel.locals (absOf ctxs3 qs3) (W2N curp)).
        rewrite A3.
        rewrite (step_other_locals _ _ _ _ _ _ _ (ltac:(rewrite decode_actor; intro E; apply Hpr; symmetry; exact E))).
        cbn [absOf AbsKernel.locals].
        exact (nth_entry_other (W2N curp2) (W2N curp) 11 (getRegs b_in3) h3' ctxs2 Hbound2 (not_eq_sym Hpr) ltac:(lia)).
      + transitivity (AbsKernel.locals (absOf ctxs1 qs1) (W2N curp)).
        * rewrite A2.
          rewrite (step_other_locals _ _ _ _ _ _ _ (ltac:(rewrite decode_actor; intro E; apply Hpq; symmetry; exact E))).
          cbn [absOf AbsKernel.locals].
          exact (nth_entry_other (W2N curp1) (W2N curp) 11 (getRegs b_in2) h2' ctxs1 Hbound1 (not_eq_sym Hpq) ltac:(lia)).
        * rewrite A1, abs_local_wspec.
          rewrite (nth_entry_saved (W2N curp) _ h1' ctxs 11 Hbound In11), (nth_entry_saved (W2N curp) _ h1' ctxs 17 Hbound In17),
                  (nth_entry_saved (W2N curp) _ h1' ctxs 10 Hbound In10).
          cbn [RiscvMachine.getRegs MetricRiscvMachine.getMachine].
          rewrite Hregs'. reflexivity.
  Qed.
End ChainSTV.

Theorem ecall_exec_actV_img : forall k cs curp ctxs qs R m0 mc0 h0,
  RiscvMachine.getLog m0 = KOut.outlog k -> KOut.Auto k curp ctxs qs m0 ->
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
  RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
  USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
  CtxAll (pr_npn imgP) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> AbsRun imgP cs (cs_of curp ctxs qs) ->
  Hd3 ctxs curp ->
  UT (G0 m0 mc0 h0)
    (fun t => mpmode t = Machine /\
       exists m mc pcE,
         TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
         RiscvMachine.getPc m = pcZ pcE /\ TrapSite pcE (RiscvMachine.getRegs m) /\
         Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\
         runsToNonDet.runsTo XS t
           (fun s2 => (exists c1, ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs m s2 c1) /\
                      exists k3, NextRoundAK imgP cs curp ctxs qs (RiscvMachine.getRegs m) s2 k3 /\
                        (W2N curp = 1%nat -> phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (KOut.outlog k) = KOut.outlog k -> k3 = k))).
Proof.
  intros k cs curp ctxs qs R m0 mc0 h0 Hlg HA H H0 H1 H2 H3 H4 H5 H6 H7.
  refine (ecall_exec_actV Hled_img (stat2_img E_pcode_ex) ksafeGWS_img _ k cs curp ctxs qs R m0 mc0 h0 Hlg HA H H0 H1 H2 H3 H4 H5 H6 H7).
  vm_compute. reflexivity.
Qed.

Print Assumptions ecall_exec_actV_img.
