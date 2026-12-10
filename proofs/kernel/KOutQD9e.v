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

(** POINT BLOQUANT (isolé) : [goodIBnL_preXIF0] (KOutQD8) avec les conclusions manquantes. Le tour du consommateur 2 depuis [GoodIBnLF]
    (producteur [p0 = 0] interrompu) rend [GoodIBrLF] (le processus courant redevient 0 = [p0], donc [GoodIBnLF] est exclu) et
    [QInfoXT 0 (nxt a)] ; il faut en plus : [HiNone] (par [hinone_phase] depuis [PhaseIso]), [ArmedC s'] (CsrKeepN + [CfgInj_W0Same],
    [meie] et [mtvm] gardés ; [GoodIBrLF] porte déjà [CfgInj]), [CtxAllS s'] (ctx 0 inchangé, ctx 2 réécrit par la sauvegarde, comme
    [good2L_of_nextX] l. 116-118 ; [CtxAll] à l'état de départ vient de [CtxAllS s]) et [pmpcfg0 = cfgP0] (champ [h_pmpcfg0 hu = cfgP0]
    de [GoodIBrLF] + [ResumeRelB] : [C.erase] égal). À démontrer en recopiant le squelette de [goodIBnL_preXIF0] (KOutQD8 l. 236-293). *)
Lemma IB_relay_step s cp rp : GoodIBnLF imgP cs_img s -> QInfoXT 0%nat (2%nat, false, cp, false, rp, false, 0%nat, 0%nat) s ->
  Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> CtxAllS s -> HiNone s ->
  runsTo XSI s (PreM (fun s' => (((GoodIBrLF imgP cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                 ((ArmedC s' /\ PmpCfg0P s') /\ CtxAllS s' /\ HiNone s')) /\
                                QInfoXT 0%nat (0%nat, false, cp, false, 0x1C10, false, 0%nat, 0%nat) s')).
Proof. Admitted.

Section StepQD9e.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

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
