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
Require Import processor.KernelPmpProc processor.KernelUSysR processor.KernelProg processor.KernelAnd processor.KernelConf2 processor.KernelPhase processor.KernelUT.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KOutP KOutQ KHwInvI.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope. Open Scope bool_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.


Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation M := (free action result).
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

Require Import KUConNodeP.
Require Import KStepI KGood2I KSafeGOI KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB KNodeInv KUserAl KNodeInvA KXProg
  KCfgInj KFrameL4c KSiteExt KExitCsr KResumeB KStepIBn KSafeGI KIrqMem KIrqPhase KIrqPend KNodeInvL KMemU KXsProg KHwInvI KSafeImg KImageStat KSafeO KStepIB KStepIC KSiteExtImg KHwInv KStepID
  KStepIF KIsoMem KMemHi KHiNone KFrameL4 KStepIGH KLogU KStepIA KStepIG KUserPC.
Require Import processor.KernelUnch processor.KernelUserNI processor.KernelPmpSnip processor.KernelUSysR riscv.Utility.runsToNonDet coqutil.Map.Interface.
Require Import KStepIAA.
Require Import KChain8 KLayout KExist KImageMem KImageLayout KImageBoot KImageEx KRTEmbed KRTEmbedQ KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KUConNodeP KOutP KOutQ KGoodIB KLoopI KExitCsr KIrqCycle KNodeInv KTrapG KSiteExt KImageHex KReset KFinalC KIrqPend KResumeB KFrameL4c KIsoMem.
Require Import KOutQW KOutQS KOutQT KOutQI KOutQI2 KOutQI3 KOutQK KChain10 KOutQL KOutQM KOutQJ KOutQN.
Require Import processor.KernelBoot processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelProt processor.KernelPhase processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUSys
  processor.KernelUnch processor.KernelPmpProc.
Require Import riscv.Platform.Run riscv.Platform.MinimalMMIO.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Require Import KOutQL KOutQO.

Open Scope Z_scope.

Section StepQP.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** Variante [Good2LAr] (état déjà armé : [ArmedHW] et [CfgInj] dans l'état) de [good2L_pre_armedQIFI]. *)
  Lemma Good2LAr_Good2L cs s : Good2LAr cs imgP s -> Good2L imgP cs s.
  Proof.
    intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & H1 & H2 & H3 & H4 & H5 & H6 & _ & _ & H7).
    exists curp, ctxs, qs, R, m0, mc0, h0.
    exact (conj Hs (conj HD (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 H7)))))))).
  Qed.

  Lemma Good2LAr_ArmedS cs s : Good2LAr cs imgP s -> ArmedS s.
  Proof.
    intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & H1 & H2 & H3 & H4 & H5 & H6 & HA & HC & H7).
    intros curp' ctxs' qs' R' m0' mc0' h0' Hs' HD'.
    rewrite Hs in Hs'. injection Hs' as Em Emc Eh. subst m0' mc0'.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD') as (E1 & E2 & E3). subst curp' ctxs' qs'.
    split; [ | exact HC].
    destruct HA as (A1 & A2 & A3).
    unfold ArmedHW. cbn [of_hw r_meie r_mtvm] in *.
    refine (conj _ (conj _ _)); congruence.
  Qed.

  Theorem good2L_pre_armedQIFI_Ar (cs : CS) k : forall s, Good2LAr cs imgP s -> QInfoI k s -> Unch img_mem xs_img2 s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => (QQLF cs s' /\ PhaseIso imgP s s') /\ (QInfoI k s' \/ QInfoI (S k) s'))).
  Proof.
    intros s Hg HQ HU Hh.
    exact (good2L_pre_armedQIFI Hled cs k s (Good2LAr_Good2L _ _ Hg) HQ HU (Good2LAr_ArmedS _ _ Hg) Hh).
  Qed.
End StepQP.

Print Assumptions good2L_pre_armedQIFI_Ar.
