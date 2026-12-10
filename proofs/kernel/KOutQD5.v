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
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).
Require Import KOutQD4.

(** * Lot D, étape 2 (fin) : le pas de [goodIBnL_preQIF]/[goodIBL_res_preQIF] sur [QInfoX].
    La branche irq est exclue par [IrqOffI] (comme dans KOutQL). *)

Definition QInfoX (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    RiscvMachine.getLog m0 = outlog k /\ AutoXI k curp ctxs qs m0.

Lemma GoodXbase_QInfoX k s : GoodXbase k s -> QInfoX k s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & _ & _ & _ & _ & _ & _ & Hl & HA).
  exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj HD (conj Hl HA))).
Qed.

Section P0X.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).

  Lemma p0_zero_nX k curp ctxs qs m0 p0 hu :
    AutoXI k curp ctxs qs m0 -> (p0 < 3)%nat -> W2N curp <> p0 -> h_pmpcfg0 hu = cfgP0 ->
    PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0)))) hu ->
    PcCfg (nth (36 * p0) ctxs (bits.of_Z 32 0)) (nth (36 * p0 + 32) ctxs (bits.of_Z 32 0)) -> p0 = 0%nat.
  Proof. Admitted.
End P0X.

Section StepQD5.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem goodIBnL_preXIF (cs : CS) k : forall s, GoodIBnLF imgP cs s -> QInfoX k s -> Unch img_mem xs_img2 s -> IrqOffI s ->
    runsTo XSI s (PreM (fun s' => (((GoodIBnLF imgP cs s' \/ GoodIBrLF imgP cs s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  (QInfoX k s' \/ QInfoX (S k) s'))).
  Proof. Admitted.

  #[local] Existing Instance Words32Naive.
  Theorem goodIBL_res_preXIF (cs : CS) k : forall s, GoodIBrLF imgP cs s -> QInfoX k s -> Unch img_mem xs_img2 s -> IrqOffI s ->
    runsTo XSI s (PreM (fun s' => ((Good2L imgP cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  (QInfoX k s' \/ QInfoX (S k) s'))).
  Proof. Admitted.
End StepQD5.
