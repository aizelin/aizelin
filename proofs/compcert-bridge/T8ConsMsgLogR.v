(** * T8 : conservation du journal par un tour [ecall] (deux phases, deux cycles du noyau), jusqu'a [round_seg_consqL]

    Copies de [T8KernelSp.phaseS], [T8KernelSpU.ecall_exec_t] (et son instance [_img]), [T8RoundGen.round_gen] et
    [T8ConsQ.round_seg_consq], dont la conclusion gagne le conjoint [logOf s = getLog m] : le journal de la machine ne change pas
    (la phase du processus courant n'ecrit pas sur le port tant que son pc n'est pas 0x3068 : [KOut.phase_log_not] ; le noyau
    conserve le journal : premier conjoint de [KSafeGWS] ; la seconde phase est celle de l'autre processus, dont le pc n'est pas
    0x3068 car sa configuration PMP differe de [cfgP1]).  Hypotheses ajoutees : [reg_eqb (getPc m) (pcZ 0x3068) = false] et
    [h_pmpcfg0 h = cfgP1] pour la machine de depart (le consommateur a 0x3000).  Les originaux sont inchanges. *)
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
Require Import t8.T8RoundSim t8.T8RoundSimC.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3 t8.T8LinkSegCons.
Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8LinkSegModes t8.T8LinkSegModesC
  t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkConsB t8.T8LinkConsC3 t8.T8LinkConsLoop t8.T8RoundGen t8.T8EcallFirstRegs t8.T8LinkPriv8
  t8.T8Rz t8.T8LinkSegRz t8.T8TrapEntry t8.T8EcallStep t8.T8Link.
Require Import t8.T8EcallFirstProdBootEnv t8.T8EcallFirstProd t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain9 t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8ExecOutCongr t8.T8EcallLinkAsm.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Require Import t8.T8ConsRound t8.T8KernelSp KTwoRun t8.T8StepsRed.
Require Import t8.T8KernelQ.
Require KHwOutCore.
Local Notation word := (bits 32).

Definition ECONW (qs : list (list word * list word)) (e x1 : Z) (sE : st) (s2 : MPrivMachine) : Prop :=
  exists m2 mc2 h22 me, s2 = sP m2 mc2 (of_hw h22) User /\ EcallLink sE me /\ pc sE = ZToReg e /\ getr sE 1 = ZToReg x1 /\
    getReg (RiscvMachine.getRegs m2) 11 =
      Wspec imgP 1%nat qs (getReg (RiscvMachine.getRegs me) 11) (getReg (RiscvMachine.getRegs me) 17) (getReg (RiscvMachine.getRegs me) 10).

Require Import t8.T8KernelSp t8.T8KernelSpU t8.T8RoundGen t8.T8ConsQ t8.T8KernelQ.

Section PhaseSL.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem phaseSL (P : Params) : Stat2 P -> KSafeGWS P ->
    forall cs curp ctxs qs R m0 mc0 h0, Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
      CtxAll (pr_npn P) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> AbsRun P cs (cs_of curp ctxs qs) ->
      UT (G0 m0 mc0 h0) (fun t => t.(mpmode) = Machine /\
        (exists lg, TrapAny lg h0 t) /\
        (exists m mc, TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
           RamOnly (h_pmpcfg0 h0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) (RiscvMachine.getMem m) (RiscvMachine.getXAddrs m)) /\
        RT t (fun s2 => Good2L P cs s2 /\ NextW P curp ctxs qs t s2 /\ SpResume P curp ctxs s2 /\ HighSame P t s2 /\ PhaseIso P (G0 m0 mc0 h0) s2 /\
          logOf s2 = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0))).
  Proof.
    intros HS2 HKS cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs.
    pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof HD as HD0. pose proof HS2 as HS2c.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & _).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_UTR Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu s0 _).
      refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    pose proof (UT_RM s0 _ HUT) as HUT'.
    unfold UT in HUT' |- *. eapply runsToNonDet.runsTo_weaken; [exact HUT'|].
    intros t ((HTA & (m & mc & HTS & HR)) & HRM).
    pose proof HTS as HTS0.
    refine (conj (TrapAny_mode _ _ _ HTA) (conj (ex_intro (fun lg => TrapAny lg h0 t) _ HTA)
              (conj (ex_intro _ m (ex_intro _ mc (conj HTS0 HR))) _))).
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & Hregs' & Hmem' & _).
    assert (Hlow : forall x, Kset pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                     cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn x -> Low x).
    { intros x Hk. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x Hk). unfold Low. lia. }
    assert (HPC : PC (Kset_of (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                    curp ctxs qs) s0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User)).
    { refine (conj _ (conj eq_refl eq_refl)).
      destruct HR as (R1 & R2 & R3 & R4 & _).
      cbv [Kset_of]. cbn [mpbase getMachine].
      refine (conj R1 (conj _ (conj R3 (conj _ _)))).
      - intros x Hk. exact (R2 x (Hlow x Hk)).
      - intros x Hk Hin. exact (R4 x (Hlow x Hk) Hin).
      - intros r Hr. pose proof (HRM r Hr) as Hd. rewrite Ht in Hd. cbn [mpbase getMachine] in Hd, Hregs'.
        rewrite Hregs' in Hd. exact Hd. }
    eapply runsToNonDet.runsTo_weaken; [exact (HKS curp ctxs qs R m0 mc0 h0 _ _ t HD0 Hpmp Hctx HPC HTS0 HTA)|].
    intros s' (Hlgk & HNW & HSP & HHI).
    pose proof HNW as HNW0.
    destruct HNW0 as (b_in & h' & curp' & ctxs' & qs' & R' & mf & mcf & h2 & Ht' & (Hs' & HDn & Hpa & Huh & Hnn & Hus & Hcn & Hpp & Hab') & _).
    refine (conj _ (conj HNW (conj HSP (conj HHI (conj _ Hlgk))))).
    - exists curp', ctxs', qs', R', mf, mcf, h2.
      refine (conj Hs' (conj HDn (conj Hpa (conj Huh (conj Hnn (conj Hus (conj Hcn (conj Hpp _)))))))).
      exact (AbsRun_trans _ _ _ _ Habs Hab').
    - intros x Hx Hown. rewrite (HHI x Hx), Ht. cbn [mpbase getMachine]. rewrite Hmem'. cbn [mpbase getMachine].
      exact (proj2 (proj2 (proj2 (proj2 HR))) x (KOwnHi.notOwnStH _ _ Hown)).
  Qed.
End PhaseSL.

Section ChainL.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem ecall_exec_tL (P : Params) (HS2 : Stat2 P) (HK : KSafeGWS P) (HnP : pr_npn P = 3%nat)
    cs curp ctxs qs R m0 mc0 h0
    (HD : Dyn P curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
    (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
    (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
    (Hctx : CtxAll (pr_npn P) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun P cs (cs_of curp ctxs qs))
    (Hdiff : Hd3 ctxs curp)
    (Hpc0 : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false) (Hcfg0 : h_pmpcfg0 h0 = cfgP1) :
    UT (G0 m0 mc0 h0)
      (fun t => mpmode t = Machine /\
         exists m mc pcE,
           TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
           RiscvMachine.getPc m = pcZ pcE /\ TrapSite pcE (RiscvMachine.getRegs m) /\
           Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\
           runsToNonDet.runsTo XS t
             (fun s2 => (exists c1, ExecOut P (h_pmpcfg0 h0) (W2N curp) qs m s2 c1) /\
                        NextRound P cs curp ctxs s2 /\ logOf s2 = RiscvMachine.getLog m0)).
  Proof.
    destruct Hdiff as (HDI0 & Hp2lt).
    pose proof (dyn_len P curp ctxs qs R m0 mc0 h0 HD) as (Hlen & Hcurlt).
    pose proof (phaseSL Hled P HS2 HK cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs) as U1.
    unfold UT. eapply runsToNonDet.runsTo_weaken; [exact U1|].
    intros t1 (Hmode1 & (lg & HTA1) & (m1x & mc1x & HTS1x & HRam1) & HRT1).
    refine (conj Hmode1 _).
    destruct HTA1 as (m & mc & HTS1 & pcE & Hpcm & Hsite & _).
    assert (Hal : Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\ Zmod.unsigned (RiscvMachine.getPc m) + 4 < 4294967296).
    { rewrite Hpcm. unfold pcZ.
      destruct Hsite as [ (E & _) | [ (E & _) | [ (E & _) | [ (E & _) | [ (E & _) | (E & _) ] ] ] ] ]; subst pcE;
        rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); split; reflexivity || lia. }
    exists m, mc, pcE. refine (conj HTS1 (conj Hpcm (conj Hsite (conj (proj1 Hal) _)))).
    refine (RT_XS _ _ _ HRT1 _).
    intros s1 (HG1 & HNW1 & HSP1 & HHI1 & HISO1 & Hlg1).
    pose proof HNW1 as HNW1c.
    destruct HNW1c as (b_in1 & h1' & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Ht1 & (Hs1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1) & Hcur1 & (Hlq1 & Hag1) & Htrap1 & _).
    pose proof (phaseSL Hled P HS2 HK cs curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 Hpa1 Huh1 Hnn1 Hus1 Hca1 Hpp1 (AbsRun_trans _ _ _ _ Habs Hab1)) as U2.
    rewrite Hs1.
    refine (UT_XS _ _ _ U2 _).
    intros t2 (_ & _ & (m2x & mc2x & HTS2x & _) & HRT2).
    refine (RT_XS _ _ _ HRT2 _).
    intros s2 (HG2 & HNW2 & HSP2 & HHI2 & HISO2 & Hlg2).
    pose proof HNW2 as HNW2c.
    destruct HNW2c as (b_in2 & h2' & curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & Ht2 & (Hs2 & HD2 & Hpa2 & Huh2 & Hnn2 & Hus2 & Hca2 & Hpp2 & Hab2) & Hcur2 & (Hlq2 & Hag2) & Htrap2 & _).
    pose proof (phaseSL Hled P HS2 HK cs curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2 Hpa2 Huh2 Hnn2 Hus2 Hca2 Hpp2
                  (AbsRun_trans _ _ _ _ (AbsRun_trans _ _ _ _ Habs Hab1) Hab2)) as U3.
    rewrite Hs2.
    refine (UT_XS _ _ _ U3 _).
    intros t3 (_ & _ & (m3x & mc3x & HTS3x & _) & HRT3).
    refine (RT_XS _ _ _ HRT3 _).
    intros s3 (_ & HNW3 & HSP3 & HHI3 & HISO3 & Hlg3).
    apply runsToNonDet.runsToDone.
    destruct HNW3 as (b_in3 & h3' & curp3 & ctxs3 & qs3 & R3 & m3 & mc3 & h23 & Ht3 & (Hs3 & HD3 & Hpa3 & Huh3 & Hnn3 & Hus3 & Hca3 & Hpp3 & Hab3) & Hcur3 & (Hlq3 & Hag3) & Htrap3 & Hpc3 & Hregs3).
    pose proof (dyn_len P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1) as (Hlen1 & Hc1lt).
    pose proof (dyn_len P curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2) as (Hlen2 & Hc2lt).
    rewrite HnP in Hlen, Hlen1, Hlen2, Hcurlt, Hc1lt, Hc2lt, Hcur1, Hcur2, Hcur3. cbn in Hlen, Hlen1, Hlen2.
    assert (Hlen' : (Datatypes.length ctxs = 108)%nat) by exact Hlen.
    assert (Hlen1' : (Datatypes.length ctxs1 = 108)%nat) by exact Hlen1.
    assert (Hlen2' : (Datatypes.length ctxs2 = 108)%nat) by exact Hlen2.
    apply (ctxs_k_trap_of (W2N curp) (getRegs b_in1) h1' ctxs ctxs1 (lenok _ 3 _ _ Hlen eq_refl Hcurlt) (trapstate_nomci _ _ _ HTS1x b_in1 h1' Ht1)) in Htrap1.
    apply (ctxs_k_trap_of (W2N curp1) (getRegs b_in2) h2' ctxs1 ctxs2 (lenok _ 3 _ _ Hlen1 eq_refl Hc1lt) (trapstate_nomci _ _ _ HTS2x b_in2 h2' Ht2)) in Htrap2.
    apply (ctxs_k_trap_of (W2N curp2) (getRegs b_in3) h3' ctxs2 ctxs3 (lenok _ 3 _ _ Hlen2 eq_refl Hc2lt) (trapstate_nomci _ _ _ HTS3x b_in3 h3' Ht3)) in Htrap3.
    rewrite (decode_k_sync _ _ _ (irq_of_entry (W2N curp) (getRegs b_in1) h1' ctxs (lenok _ 3 _ _ Hlen eq_refl Hcurlt) (trapstate_nomci _ _ _ HTS1x b_in1 h1' Ht1))) in Hag1.
    rewrite (decode_k_sync _ _ _ (irq_of_entry (W2N curp1) (getRegs b_in2) h2' ctxs1 (lenok _ 3 _ _ Hlen1 eq_refl Hc1lt) (trapstate_nomci _ _ _ HTS2x b_in2 h2' Ht2))) in Hag2.
    rewrite (decode_k_sync _ _ _ (irq_of_entry (W2N curp2) (getRegs b_in3) h3' ctxs2 (lenok _ 3 _ _ Hlen2 eq_refl Hc2lt) (trapstate_nomci _ _ _ HTS3x b_in3 h3' Ht3))) in Hag3.
    pose proof (cur3_facts (W2N curp) (W2N curp1) (W2N curp2) (W2N curp3) Hcurlt Hcur1 Hcur2 Hcur3) as Hall.
    destruct Hall as (Hq & Hr & Hpq & Hpr & Hp3).
    assert (HDI1 : DiffInv ctxs1) by exact (diff_step (W2N curp) _ _ ctxs ctxs1 Hcurlt Hlen Htrap1 HDI0).
    assert (HDI2 : DiffInv ctxs2) by exact (diff_step (W2N curp1) _ _ ctxs1 ctxs2 Hc1lt Hlen1 Htrap2 HDI1).
    refine (conj _ (conj _ _)).
    3: { (* le journal est conserve *)
      pose proof (dyn_cfgI P curp ctxs qs R m0 mc0 h0 HD HDI0 Hcurlt) as Hc0.
      pose proof (dyn_cfgI P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 HDI1 Hq) as Hc1.
      pose proof (dyn_cfgI P curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2 HDI2 Hr) as Hc2.
      assert (Hp1 : W2N curp = 1%nat).
      { rewrite Hc0 in Hcfg0.
        assert (E : W2N curp = 0%nat \/ W2N curp = 1%nat \/ W2N curp = 2%nat) by lia.
        destruct E as [E | [E | E] ].
        - rewrite E in Hcfg0. cbn in Hcfg0. unfold cfgP0, cfgP1 in Hcfg0. discriminate.
        - exact E.
        - rewrite E in Hcfg0. cbn in Hcfg0. unfold cfgP2, cfgP1 in Hcfg0. discriminate. }
      rewrite Hp1 in Hcur1. cbn in Hcur1. rewrite Hcur1 in Hcur2. cbn in Hcur2.
      rewrite Hcur1 in Hc1. rewrite Hcur2 in Hc2. cbn in Hc1, Hc2.
      assert (Hpne : forall pc h, PmpPc pc h -> h_pmpcfg0 h <> cfgP1 -> Utility.reg_eqb pc (pcZ 0x3068) = false).
      { intros pc h Hpp Hne. destruct (Utility.reg_eqb pc (pcZ 0x3068)) eqn:E; [exfalso|reflexivity].
        cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN] in E.
        apply (proj1 (Zmod.eqb_eq _ _)) in E.
        pose proof (f_equal Zmod.unsigned E) as Eu. unfold pcZ in Eu. rewrite unsigned_zreg in Eu.
        apply Hne. apply (proj2 (proj2 Hpp)). rewrite Eu. vm_compute. first [lia | (intro H; discriminate H)]. }
      assert (Hs1l : RiscvMachine.getLog m1 = RiscvMachine.getLog m0).
      { rewrite Hs1 in Hlg1. unfold logOf in Hlg1. cbn [mpbase getMachine] in Hlg1.
        rewrite (KOut.phase_log_not _ _ _ Hpc0) in Hlg1. exact Hlg1. }
      assert (Hs2l : RiscvMachine.getLog m2 = RiscvMachine.getLog m1).
      { rewrite Hs2 in Hlg2. unfold logOf in Hlg2. cbn [mpbase getMachine] in Hlg2.
        rewrite (KOut.phase_log_not _ _ _ (Hpne _ _ Hpp1 ltac:(rewrite Hc1; unfold cfgP2, cfgP1; discriminate))) in Hlg2. exact Hlg2. }
      rewrite Hlg3, (KOut.phase_log_not _ _ _ (Hpne _ _ Hpp2 ltac:(rewrite Hc2; unfold cfgP0, cfgP1; discriminate))).
      rewrite Hs2l. exact Hs1l. }
    2: { (* l'etat du tour suivant *)
      exists curp3, ctxs3, qs3, R3, m3, mc3, h23.
      refine (conj Hs3 (conj HD3 (conj Hpa3 (conj Huh3 (conj Hnn3 (conj Hus3 (conj Hca3 (conj Hpp3 (conj _ (conj Hp3 _)))))))))).
      - exact (AbsRun_trans _ _ _ _ (AbsRun_trans _ _ _ _ (AbsRun_trans _ _ _ _ Habs Hab1) Hab2) Hab3).
      - intro D. refine (diff_step (W2N curp2) _ _ ctxs2 ctxs3 Hc2lt Hlen2 Htrap3 _).
        refine (diff_step (W2N curp1) _ _ ctxs1 ctxs2 Hc1lt Hlen1 Htrap2 _).
        exact (diff_step (W2N curp) _ _ ctxs ctxs1 Hcurlt Hlen Htrap1 D). }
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
End ChainL.

Theorem ecall_exec_tL_img : forall cs curp ctxs qs R m0 mc0 h0, Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
  RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
  USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
  CtxAll (pr_npn imgP) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> AbsRun imgP cs (cs_of curp ctxs qs) ->
  Hd3 ctxs curp ->
  Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false -> h_pmpcfg0 h0 = cfgP1 ->
  UT (G0 m0 mc0 h0)
    (fun t => mpmode t = Machine /\
       exists m mc pcE,
         TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
         RiscvMachine.getPc m = pcZ pcE /\ TrapSite pcE (RiscvMachine.getRegs m) /\
         Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\
         runsToNonDet.runsTo XS t
           (fun s2 => (exists c1, ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs m s2 c1) /\
                      NextRound imgP cs curp ctxs s2 /\ logOf s2 = RiscvMachine.getLog m0)).
Proof.
  intros. refine (ecall_exec_tL Hled_img imgP (stat2_img E_pcode_ex) ksafeGWS_img _ cs curp ctxs qs R m0 mc0 h0 H H0 H1 H2 H3 H4 H5 H6 H7 H8 H9).
  vm_compute. reflexivity.
Qed.

Theorem round_genL cs curp ctxs qs R m0 mc0 h0
  (HD : Dyn imgP curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
  (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
  (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
  (Hctx : CtxAll (pr_npn imgP) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun imgP cs (cs_of curp ctxs qs))
  (Hdiff : Hd3 ctxs curp)
  (Hpc0 : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false) (Hcfg0 : h_pmpcfg0 h0 = cfgP1)
  (Hok : @hw_ok 32 h0) (s : st) n (mu : RiscvMachine.RiscvMachine) mcu
  (HDet : DetSteps KHwInv.XS n (G0 m0 mc0 h0) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h0) User))
  (HU : forall k m, (k < n)%nat -> DetSteps KHwInv.XS k (G0 m0 mc0 h0) m -> mpmode m = User)
  (HR : Rpm DomU (of_hw h0) User (start s) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h0) User))
  (Hf : ufetchable h0 (RiscvMachine.getPc mu) (RiscvMachine.getMem mu) (RiscvMachine.getXAddrs mu) (CSRInstruction Ecall))
  (Hal : Zmod.unsigned (RiscvMachine.getPc mu) mod 4 = 0) (HRz : Rz s) :
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s2 => exists (me : RiscvMachine.RiscvMachine) (mce : Platform.MetricLogging.MetricLog), EcallLink s me /\ (exists c1, ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs me s2 c1) /\
               NextRound imgP cs curp ctxs s2 /\ logOf s2 = RiscvMachine.getLog m0).
Proof.
  pose proof (ecall_exec_tL_img cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs Hdiff Hpc0 Hcfg0) as UT0.
  destruct (ecall_step (width := 32) (Hw := eq_refl) mu mcu h0 Hok Hf) as (t & Hstep & TSu).
  pose proof (ustep_of_xs n _ _ HDet HU) as DU.
  assert (HUs : forall post, UStep (sP mu mcu (of_hw h0) User) post <-> post t).
  { intros post. exact (ustep_of_xs_det (sP mu mcu (of_hw h0) User) t post eq_refl Hstep). }
  assert (Hmt : mpmode t = Machine).
  { destruct TSu as (c0 & i0 & m1 & mc1 & _ & _ & _ & _ & _ & Ht & _). rewrite Ht. reflexivity. }
  pose proof (trap_entry_phase _ n (G0 m0 mc0 h0) _ t UT0 DU HUs Hmt (fun v Hv => proj1 Hv)) as Qt.
  destruct Qt as (_ & me & mce & pcE & TSe & _ & _ & Hale & Hrun).
  assert (Hl : EcallLink s me).
  { refine (conj _ HRz).
    exact (ecall_link_trap DomU (of_hw h0) h0 s _ (sP me mce (of_hw h0) User) t TSu TSe Hal Hale HR). }
  refine (runsTo_det_then XS n (G0 m0 mc0 h0) _ t _ HDet Hstep _).
  eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
  intros s2 (Hex & HN & Hlg). exists me, mce. exact (conj Hl (conj Hex (conj HN Hlg))).
Qed.

Theorem round_seg_consqL cs curp ctxs qs R m2 mc2 h22
  (HD : Dyn imgP curp ctxs qs R m2 mc2 h22) (Hpa : PmpAny h22) (Huh : UHi (RiscvMachine.getMem m2))
  (Hnpc : RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4))
  (Hus : USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8))
  (Hca : CtxAll (pr_npn imgP) ctxs) (Hpp : PmpPc (RiscvMachine.getPc m2) h22) (Hab : AbsRun imgP cs (cs_of curp ctxs qs))
  (HDI : DiffInv ctxs) (Hw0 : W2N curp = 1%nat)
  (Hcfg : h_pmpcfg0 h22 = cfgP1) (Hpc0 : Utility.reg_eqb (RiscvMachine.getPc m2) (pcZ 0x3068) = false)
  n mp' (s'' : st) e x1
  (Hd : det_run interp_action_priv (runN n) (sP m2 mc2 (of_hw h22) User) tt mp')
  (HMC : ModeChain User n (sP m2 mc2 (of_hw h22) User))
  (Hinv : code_invC (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp')
  (R' : Rpm DomU (of_hw h22) User (start s'') mp') (Hz : Rz s'')
  (Hpc' : pc s'' = ZToReg e) (H1 : getr s'' 1 = ZToReg x1)
  (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg e ->
            code_invC (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp0 ->
            ufetchable h22 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0) :
  runsToNonDet.runsTo XS (sP m2 mc2 (of_hw h22) User) (fun s3 => PRSC cs (e + 4) x1 s3 /\ ECONC e x1 s'' s3 /\ ECONW qs e x1 s'' s3 /\ logOf s3 = RiscvMachine.getLog m2).
Proof.
  assert (Hok2 : @hw_ok 32 h22) by exact (dyn_hw_ok _ _ _ _ _ _ _ _ HD).
  pose proof (dyn_len imgP curp ctxs qs R m2 mc2 h22 HD) as (_ & Hlt).
  assert (Hlt2 : (W2N curp < 2)%nat) by (first [lia | (vm_compute; lia)]).
  assert (Hdiff := diff_inv_hdiff _ curp ctxs eq_refl Hlt2 HDI).
  pose proof R' as R''.
  destruct (mp_as_sP DomU h22 _ mp' R') as (mu & mcu & Hmp). subst mp'.
  pose proof (detsteps_runN n _ _ Hd) as DS.
  pose proof (modeRun_of_chain User n _ _ Hd HMC) as HUm.
  assert (Hpcm : RiscvMachine.getPc (getMachine (mpbase (sP mu mcu (of_hw h22) User))) = ZToReg e).
  { destruct R'' as (Rm0 & _). destruct Rm0 as (_ & Hpp0 & _). cbn [pc start] in Hpp0. exact (eq_trans (eq_sym Hpp0) Hpc'). }
  destruct (Hfet _ Hpcm Hinv) as (Hf & Hal). cbn in Hf, Hal.
  pose proof (round_genL cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab Hdiff Hpc0 Hcfg Hok2 s'' n mu mcu DS HUm R'' Hf Hal Hz) as RG.
  eapply runsToNonDet.runsTo_weaken; [exact RG|].
  intros s3 (me & mce & Hl & (c1 & Hex) & HN & Hlg).
  pose proof (round_close_cons cs curp ctxs qs R m2 mc2 h22 s'' me s3 c1 e x1 Hl Hex HN HDI Hw0 Hpc' H1 Hcfg) as RC.
  exact (conj (proj1 RC) (conj (proj2 RC) (conj (econw_of qs curp h22 s'' me s3 c1 e x1 Hl Hex Hw0 Hpc' H1) Hlg))).
Qed.

Print Assumptions round_seg_consqL.
