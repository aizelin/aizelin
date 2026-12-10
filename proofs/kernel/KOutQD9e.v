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
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys processor.KernelUIdle.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR processor.KernelPmpProc coqutil.Byte riscv.Utility.runsToNonDet.

Require Import processor.KernelPmpProc processor.KernelUSysR processor.KernelProg processor.KernelAnd.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KUConNodeP KOutP KOutQ KStepIF KGoodIB KHwInvI.

Require Import KLoopI KSafeGI KCfgInj KExitCsr KIrqCycle KGood2I KNodeInv KUserAl KNodeInvA KSafeGOI KStepIA KTrapG KChain6. 
Require Import KSiteExt KCfgInj KUserPC.
Require Import KImageHex KImageHex2 KReset KFinalC KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KStepIB KStepIC KSiteExtImg KIrqMem KIrqPend KMemU KNodeInvL KResumeB KFrameL4c KStepID KStepIBn KStepIF KStepIG KIsoMem KMemHi KHiNone KFrameL4 KSafeO KSafeGI KSafeGOI KGoodIB KNodeInv KNodeInvA KUserAl KXProg KStepIGH KLogU KXsProg KTrapG KStepI KStepIA KGood2I KLoopI KHwInvI KHwMem KHwMie KIrqPhase KIrqDrive.
Require Import processor.KernelUnch processor.KernelUserNI processor.KernelPmpSnip.
Require Import KOutQW.
Require Import KOutQS KOutQT KOutQI KOutQI2 KOutQI3 KOutQK.
Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Require Import KUConProl KUConProlQI KOutQJ KOutQN KHwOutD KOutQD KOutQL.
Open Scope Z_scope. Close Scope ilist_scope. Close Scope string_scope.
Local Notation word := (bits 32).
Require Import KOutQD2 KOutQD3 KOutQO KHwOutQ KOutQD7.
Require Import KOutQD6.
Require Import KChain10 KOutQM KOutQD4 KOutQD5 KOutQD8 KOutQD9.
Require Import KOutQD9a KOutQD9b.
Require Import KOutQD9a KOutQD9b KOutQD9c.

(** * Lot D, khw-d21 : cas [GoodIOLF] de [KOutQD9c.axs_relay_okC] (état de départ [GoodIBnLF]/[GoodIBrLF], non [Good2L]).
    Départ au consommateur 2 ([AXst 2]) : [goodIBrLF_curp0] exclut [GoodIBrLF] ; [GoodIBnLF] : [goodIBnL_preXIF0] rend un tour de trap
    vers [GoodIBnLF \/ GoodIBrLF] avec [QInfoXT 0 (0,false,cp,false,0x1C10,..)] ; [QQLF] en découle ; la disjonction [QInfoAX]/[QInfoI 0]
    vient de la branche 5 de [QIfldX] (cf. [relay_conv], dont la version [Good2L] ne s'applique pas ici). *)
Definition PmpCfg0P (s : MPrivMachine) : Prop :=
  forall curp ctxs qs R m0 mc0 h0, s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User ->
    Dyn imgP curp ctxs qs R m0 mc0 h0 -> h_pmpcfg0 h0 = cfgP0.

Lemma ArmedS_of_C s : ArmedC s -> PmpCfg0P s -> ArmedS s.
Proof.
  intros HC HP curp ctxs qs R m0 mc0 h0 Hs HD. destruct (HC curp ctxs qs R m0 mc0 h0 Hs HD) as (A & B & C).
  exact (conj (conj (HP curp ctxs qs R m0 mc0 h0 Hs HD) (conj A B)) C).
Qed.

(** [relay_conv] pour un état [GoodIBrLF] (producteur repris, hors [Good2L]) : [CtxAll] vient de [CtxAllS], pas de l'état. *)
Theorem relay_conv_IB cp s' : GoodIBrLF imgP cs_img s' -> CtxAllS s' -> QInfoXT 0%nat (0%nat, false, cp, false, 0x1C10, false, 0%nat, 0%nat) s' ->
  QInfoAX cs_img s' \/ QInfoI 0%nat s'.
Proof.
  intros HG HCA HX.
  destruct HG as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & _ & _ & Habs & _).
  destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & _).
  pose proof (HCA curp ctxs qs R m0 mc0 h0 Hs HD) as Hctx.
  destruct HX as (curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h1 & Hs1 & HD1 & Hlog & Ht & HR & HQ).
  rewrite Hs in Hs1. injection Hs1 as Hm Hmc Hh. subst m1 mc1.
  destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD1) as (E1 & E2 & E3). subst curp1 ctxs1 qs1.
  pose proof (relay_Rch cp HR) as HRc.
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  assert (Hc0 : W2N curp = 0%nat) by (symmetry; exact Ht).
  assert (Hq0 : q0cont 0%nat false 0%nat false 0%nat = []) by (vm_compute; reflexivity).
  assert (Hq1 : q1w 0%nat false 0%nat = []) by (vm_compute; reflexivity).
  destruct (Q5 Hc0) as [ (n & j & Hp & Hpo & Hpr & Hsi & Hpx) | (n & regs & Hpc & Hpp & Hrg & Hsv & Hr2) ].
  - right. exists curp, ctxs, qs, R, m0, mc0, h0. refine (conj Hs (conj HD (conj Hlog _))).
    exists false, cp, false, 0x1C10, false, 0%nat, 0%nat. rewrite <- Ht. refine (conj HRc _).
    refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj _ (conj _ (conj Q7 Q8))))))).
    + intros _. exists n, j. exact (conj Hp (conj Hpo (conj Hpr (conj Hsi Hpx)))).
    + intros Hz. exfalso. apply Hz. exact Hc0.
  - left. exists curp, ctxs, qs, R, m0, mc0, h0, n, cp, 0x1C10.
    refine (conj Hs (conj HD (conj Hpmp (conj Hhi (conj Hnpc (conj Hctx (conj Habs (conj Hlog (conj Hc0 (conj Hpp (conj Hpc (conj _ (conj _ _))))))))))))).
    + destruct Hrg as [Ha Hb]. unfold ProlRegs. rewrite <- Hr2. exact (conj Ha Hb).
    + left. exact HRc.
    + rewrite Hq0 in Q7. rewrite Hq1 in Q8.
      refine (conj (fun H => Q2 H) (conj (fun H => Q4 H) (conj Q7 Q8))).
Qed.

Section StepQD9e.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** Variante de [goodIBnL_after_cycleF] pour un processus courant qui revient à [p0 = 0] : [GoodIBrLF] seul, avec [ArmedC], [PmpCfg0P], [CtxAllS]. *)
  Lemma IB_after_cycle cs curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0 (t sf u : MPrivMachine) cs0 hu :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) ->
    CfgInj (pr_npn imgP) ctxs -> PendingB 0%nat ctxs m0 u cs0 hu -> W2N curp = 2%nat ->
    CsrKeep (of_hw hu) (of_hw h0) -> r_meie (of_hw h0) = 0 -> r_mtvm (of_hw h0) = 0 -> CtxAll (pr_npn imgP) ctxs ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI imgP 0%nat curp ctxs qs (Mm t) sf ->
    CsrKeepN (of_hw h0) (mpcsrs sf) -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp sf ->
    h_pmpcfg0 hu = cfgP0 -> AbsRun imgP cs (cs_of curp ctxs qs) ->
    GoodIBrLF imgP cs sf /\ ArmedC sf /\ PmpCfg0P sf /\ CtxAllS sf.
  Proof.
    intros HS2 HD Hhi Hcfg Hpend Hc2 HCK0 Hmeie0 Hmtvm0 HCtx0 HT HC HCKN HX2 Hf Hab0.
    assert (Hp0 : (0 < pr_npn imgP)%nat) by (rewrite img_npn; lia).
    assert (Hne : W2N curp <> 0%nat) by (rewrite Hc2; discriminate).
    pose proof HC as HC0.
    destruct HC as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hsf & HD' & Hpmp' & Hhi' & Hnpc' & Hust' & Hctx' & HCall
                    & HPc' & Hslots & Habs & Hcur' & Hpc' & Hregs' & Hf1 & Hf2 & HW0).
    subst sf.
    assert (Heq : W2N curp' = 0%nat) by (rewrite Hcur', Hc2, img_npn; reflexivity).
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    pose proof (Hslots Hne) as Hsl.
    assert (HPend' : PendingB 0%nat ctxs' m u cs0 hu).
    { refine (conj Hu (conj Hcsu (conj HUTu (conj Hsm (conj _ (conj _ (conj Hnpcu (conj Hxa (conj _ (conj _ _)))))))))).
      - rewrite (Hsl 32%nat ltac:(lia)). exact Hpcu.
      - intros r Hr. rewrite (Hregu r Hr). rewrite <- (Hsl (Z.to_nat r) (save_regs_lt r Hr)). reflexivity.
      - exact (pendingB_mem_step 0%nat curp ctxs qs R m0 mc0 h0 t _ u hu cs0 HS2 HD Hhi Hcfg Hp0 Hne Hpmpu HT HC0 Hcsu Hsm HM).
      - pose proof (Hsl 0%nat ltac:(lia)) as E. rewrite Nat.add_0_r in E. rewrite E. exact Hpmpu.
      - refine (eq_trans Hx2u _). exact (eq_sym (Hsl 2%nat ltac:(lia))). }
    cbn [mpcsrs] in HCKN.
    assert (HCK' : CsrKeep (of_hw hu) (of_hw h2)) by exact (CsrKeep_cycle _ _ _ HCK0 Hmeie0 HCKN).
    assert (Hmeie' : r_meie (of_hw h2) = 0) by exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HCKN)))))).
    assert (Hmtvm' : r_mtvm (of_hw h2) = 0) by (rewrite (proj1 (proj2 HCKN)); exact Hmtvm0).
    assert (HCfg' : CfgInj (pr_npn imgP) ctxs') by exact (CfgInj_W0Same _ ctxs ctxs' HW0 Hcfg).
    assert (HIB : IBBody imgP (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User) 0%nat curp' ctxs' qs' R' m mc h2 u cs0 hu).
    { refine (conj eq_refl (conj HD' (conj Hpmp' (conj Hhi' (conj Hnpc' (conj Hp0 (conj Hctx' (conj HCfg' (conj HPend' (conj HCK' Hmeie')))))))))). }
    assert (HRes : ResumeRelB u (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User)).
    { exact (resumeB_of_cycle imgP 0%nat curp curp' ctxs' qs' R' m mc h2 u cs0 hu HD' Hp0 Heq Hcur' HPend' HCK' Hpc' Hnpc' Hregs' HX2). }
    assert (HCtxAll' : CtxAll (pr_npn imgP) ctxs').
    { refine (CtxAllI_CtxAll _ 0%nat ctxs' Hctx' Hp0 _).
      unfold slot. rewrite (Hsl 32%nat ltac:(lia)), (Hsl 1%nat ltac:(lia)), (Hsl 8%nat ltac:(lia)).
      exact (proj1 HCtx0 0%nat Hp0). }
    refine (conj _ (conj _ (conj _ _))).
    - exists 0%nat, curp', ctxs', qs', R', m, mc, h2, u, cs0, hu.
      exact (conj HIB (conj Heq (conj HRes (conj (AbsRun_trans _ _ _ _ Hab0 Habs) Hf)))).
    - intros curp2 ctxs2 qs2 R2 m2 mc2 h3 Hs2 HD2. pose proof (f_equal mpcsrs Hs2) as Hof. cbn in Hof. injection Hs2 as Hm Hmc Hh. subst m2 mc2.
      destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
      rewrite <- Hof. exact (conj Hmeie' (conj Hmtvm' HCfg')).
    - intros curp2 ctxs2 qs2 R2 m2 mc2 h3 Hs2 HD2. pose proof (f_equal mpcsrs Hs2) as Hof. cbn in Hof. injection Hs2 as Hm Hmc Hh. subst m2 mc2.
      destruct HRes as (_ & Hers & _).
      pose proof (f_equal r_pmpcfg0 Hers) as Ep. unfold C.erase in Ep. cbn in Ep.
      assert (E5 : h_pmpcfg0 h3 = h_pmpcfg0 h2) by exact (f_equal r_pmpcfg0 (eq_sym Hof)).
      rewrite Hcsu in Ep. cbn in Ep. rewrite E5, <- Ep. exact Hf.
    - intros curp2 ctxs2 qs2 R2 m2 mc2 h3 Hs2 HD2. pose proof (f_equal mpcsrs Hs2) as Hof. cbn in Hof. injection Hs2 as Hm Hmc Hh. subst m2 mc2.
      destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
      exact HCtxAll'.
  Qed.

  Lemma IB_relay_step s cp rp : GoodIBnLF imgP cs_img s -> QInfoXT 0%nat (2%nat, false, cp, false, rp, false, 0%nat, 0%nat) s ->
    Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> CtxAllS s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => (((GoodIBrLF imgP cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                   ((ArmedC s' /\ PmpCfg0P s') /\ CtxAllS s' /\ HiNone s')) /\
                                  QInfoXT 0%nat (0%nat, false, cp, false, 0x1C10, false, 0%nat, 0%nat) s')).
  Proof. intros Hg HQI HU HO HArm HCS Hhn.
    set (a := (2%nat, false, cp, false, rp, false, 0%nat, 0%nat)) in *.
    assert (Hhv : tt_hv a = false) by reflexivity.
    assert (Hna : nxt a = (0%nat, false, cp, false, 0x1C10, false, 0%nat, 0%nat)) by (subst a; cbn [nxt]; rewrite Bool.andb_false_r; reflexivity).
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hne & Hust & Hpcc & Habs & Hf).
    destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & Hp0 & Hctx & Hcfg & Hpend & HCKb & Hmeie).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    assert (Hp03 : (p0 < 3)%nat) by (rewrite img_npn in Hp0; exact Hp0).
    pose proof Hpend as Hpend0.
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    assert (Hp00 : p0 = 0%nat).
    { refine (p0_zero_nX 0%nat curp ctxs qs m0 p0 hu (AutoXT_AutoXI _ _ _ _ _ _ HA) Hp03 Hne Hf Hpmpu _).
      exact (proj2 Hctx p0 Hp0). }
    subst p0.
    assert (Hc2 : W2N curp = 2%nat) by (destruct HA as (Ht & _); cbn in Ht; lia).
    destruct (HArm curp ctxs qs R m0 mc0 h0 eq_refl HD) as (Hmeie0 & Hmtvm0 & _).
    pose proof (HCS curp ctxs qs R m0 mc0 h0 eq_refl HD) as HCtx0.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                  TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
    { refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (Hne0 : (W2N curp <> 0)%nat) by exact Hne.
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
    - intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      destruct (IB_after_cycle cs_img curp ctxs qs R m0 mc0 h0 t t' u cs0 hu HS2 HD Hhi Hcfg Hpend0 Hc2 HCKb Hmeie Hmtvm0 HCtx0
                  (proj1 (proj2 HPt)) HC HCKN HX2 Hf Habs) as (HG & HAr & HPm & HCt).
      assert (HPI : PhaseIso imgP s0 t')
        by exact (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)).
      pose proof (cons_nextXT0 0%nat curp ctxs qs R m0 mc0 h0 t t' a HD Hne0 HA Hhv Hlog (proj2 (proj2 HPt)) Hl HNW HX2) as Hg.
      rewrite Hna in Hg.
      refine (conj (conj (conj (conj HG (conj HUt' Hoff)) HPI) (conj (conj HAr HPm) (conj HCt (hinone_phase _ _ Hhn HPI)))) _).
      exact (GoodXbaseT_QInfoXT _ _ _ Hg).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.

  Theorem axs_relay_okC_IB s : GoodIOLF cs_img s -> AXst 2%nat s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> CtxAllS s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => (((QQLF cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\
                                    ((ArmedS s' /\ HiNone s' /\ QInfoAX cs_img s') \/ (ArmedC s' /\ QInfoI 0 s'))) /\ PhaseIso imgP s s'))).
  Proof.
    intros Hio HAX HU HO Harm Hctx Hhn.
    destruct (AXst_QInfoXT 2%nat s HAX) as (cp & rp & HQ).
    destruct Hio as ([Hg | Hg] & _ & _).
    - eapply pre_weaken; [ | exact (IB_relay_step s cp rp Hg HQ HU HO Harm Hctx Hhn)].
      intros t ((((Hg' & HU' & HO') & HP) & ((HAC & HPc) & HCt & HHn)) & HQ').
      refine (conj (conj (conj (or_intror (conj (or_intror Hg') (conj HU' HO'))) (conj HU' HO')) _) HP).
      destruct (relay_conv_IB cp t Hg' HCt HQ') as [HA | HI].
      + left. exact (conj (ArmedS_of_C t HAC HPc) (conj HHn HA)).
      + right. exact (conj HAC HI).
    - exfalso. exact (goodIBrLF_curp0 cs_img 0%nat _ s Hg HQ HU HO Hhn ltac:(cbn; discriminate)).
  Qed.
End StepQD9e.
