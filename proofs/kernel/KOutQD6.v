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
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

(** * Lot D, étape 3 : les lemmes de pas de [SysInvQOD] (session khw-d12).
    Conception (Passation 11) : après une interruption prise dans le prologue le système est SANS interruption (MTIE = MSIE = 0, [IrqOffI]) :
    [AXs] (consommateur/relais courant, producteur sauvé dans le prologue) n'est donc jamais interrompu ; le relais rend la main au
    producteur DANS le prologue ([QInfoAX], sans interruption), et [KUConProlQI.prolA_preQIFX] mène alors à [QOfin].  L'alternative [AX0]
    de la cadrage §6 est superflue dans [QOfinD] : l'état initial (armé) n'apparaît que comme but de [prolA_QOD]. *)
Definition QOfinD (s : MPrivMachine) : Prop := QOfin s \/ AXs s.
Definition SysInvQOD (s : MPrivMachine) : Prop := runsTo XSI s QOfinD.

(** [AXs] avec le numéro du processus courant. *)
Definition AXst (t : nat) (s : MPrivMachine) : Prop :=
  AXs s /\ exists curp ctxs qs R m0 mc0 h0, s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\
    Dyn imgP curp ctxs qs R m0 mc0 h0 /\ W2N curp = t.

Lemma axs_split s : AXs s -> AXst 1%nat s \/ AXst 2%nat s.
Proof.
  intros H. pose proof H as (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & cp & rp & Hs & HD & _ & Hc & _).
  destruct Hc as [Hc | Hc]; [left | right]; (refine (conj H _); exists curp, ctxs, qs, R, m0, mc0, h0; exact (conj Hs (conj HD Hc))).
Qed.

(** Un [runsTo XSI] vers un [PreM P] depuis un état utilisateur donne un pas [XSI] vers [runsTo _ P]. *)
Lemma pre_step_XSI s P : mpmode s = User -> runsTo XSI s (PreM P) -> XSI s (fun t => runsTo XSI t P).
Proof.
  intros Hm H. destruct H as [HP | mid Hs Hmid].
  - exfalso. destruct HP as [Hm' _]. rewrite Hm in Hm'. discriminate Hm'.
  - refine (XSI_weaken s mid _ Hs _). intros t Ht. exact (pre_done t P (Hmid t Ht)).
Qed.

Section StepQD6.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** (a1) Tour du consommateur depuis [AXs] : le résultat est [AXs] au relais (multiplet [nxt] dans [RLX0]).
      Le champ [sp] du processus repris s'obtient par [KOutQD7.x2fact_sp] (garde [X2Fact] de [ksafeGWI2_img] + [W2N curp' = (W2N curp + 1) mod 3]). *)
  Theorem axs_cons s : AXst 1%nat s ->
    runsTo XSI s (PreM (fun s' => AXst 2%nat s' /\ PhaseIso imgP s s')).
  Proof. Admitted.

  (** (a2) Tour du relais depuis [AXs] : le producteur reprend DANS le prologue ([QInfoAX]), sans interruption ([IrqOffI]). *)
  Theorem axs_relay s : AXst 2%nat s ->
    runsTo XSI s (PreM (fun s' => (((Good2L imgP cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ ArmedS s' /\ HiNone s') /\
                                   QInfoAX cs_img s') /\ PhaseIso imgP s s')).
  Proof. Admitted.

  (** (b1) Reprise du producteur depuis le prologue sans interruption : on atteint [QOfin]. *)
  Theorem axs_prol s : Unch img_mem xs_img2 s -> IrqOffI s -> ArmedS s -> HiNone s -> QInfoAX cs_img s ->
    runsTo XSI s QOfin.
  Proof.
    intros HU HO Harm Hhn HQ.
    eapply runsToNonDet.runsTo_weaken; [exact (pre_done s _ (prolA_preQIFX cs_img s HQ HU Harm HO Hhn))|].
    intros s' (((H1 & H2 & H3) & HP) & HQ'). exists 0%nat.
    exact (conj (qqiF_of _ s' (or_introl (conj H1 (conj H2 H3))) (hinone_phase s s' Hhn HP)) HQ').
  Qed.

  (** (b2) L'état initial armé (producteur au prologue, interruption possible) : [SysInvQOD], sans [H_prol_irqoff] ([irq_AX0] fournit
      la branche interruption, [prolA_QO] le reste). *)
  Theorem prolA_QOD : forall s, QInfoAX cs_img s -> Unch img_mem xs_img2 s -> ArmedS s -> HiNone s -> SysInvQOD s.
  Proof. Admitted.

  (** (c) Le pas de l'invariant. *)
  Theorem sysinvQOD_step s : SysInvQOD s -> XSI s SysInvQOD.
  Proof.
    intros H. destruct H as [HP | mid Hs Hmid].
    - destruct HP as [HQ | HA].
      + assert (HQ' : SysInvQO s) by (apply runsToNonDet.runsToDone; exact HQ).
        refine (XSI_weaken s _ _ (sysinvQO_step s HQ') _). intros t Ht.
        eapply runsToNonDet.runsTo_weaken; [exact Ht|]. intros t' H'. left. exact H'.
      + assert (Hm : mpmode s = User).
        { destruct HA as (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & cp & rp & Hs0 & _). rewrite Hs0. reflexivity. }
        destruct (axs_split s HA) as [H1 | H2].
        * refine (XSI_weaken s _ _ (pre_step_XSI s _ Hm (axs_cons s H1)) _). intros t Ht.
          eapply runsToNonDet.runsTo_weaken; [exact Ht|]. intros t' (H' & _). right. exact (proj1 H').
        * refine (XSI_weaken s _ _ (pre_step_XSI s _ Hm (axs_relay s H2)) _). intros t Ht.
          eapply runsToNonDet.runsTo_trans; [exact Ht|]. intros t' ((((_ & HU & HO) & Harm & Hhn) & HQA) & _).
          eapply runsToNonDet.runsTo_weaken; [exact (axs_prol t' HU HO Harm Hhn HQA)|]. intros t'' H'. left. exact H'.
    - exact (XSI_weaken s mid _ Hs Hmid).
  Qed.

End StepQD6.

(** Le journal de tout état [SysInvQOD] est [outlog j] ([AXs] : journal [outlog 0]). *)
Theorem sysinvQOD_log s : SysInvQOD s -> exists j, logOf s = outlog j.
Proof.
  intros H. destruct (runsTo_existsI s _ (runsTo_LEI s _ H)) as (t & [(k & (_ & HQ)) | HA] & Hle).
  - destruct HQ as (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & _ & Hlog & _).
    assert (Hle' : LogExt (logOf s) (outlog k)) by (rewrite <- Hlog; exact Hle).
    exact (outlog_suffix k _ Hle').
  - destruct HA as (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & cp & rp & -> & _ & Hlog & _).
    assert (Hle' : LogExt (logOf s) (outlog 0)) by (rewrite <- Hlog; exact Hle).
    exact (outlog_suffix 0%nat _ Hle').
Qed.

Print Assumptions axs_split.
Print Assumptions pre_step_XSI.
