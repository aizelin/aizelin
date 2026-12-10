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
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).
Require Import KOutQD4 KOutQD5 KOutQD6.

(** * Lot D, étape 3 (khw-d14) : [axs_cons_ok] (tour du consommateur depuis [AXs]).
    Les lemmes de tour de KOutQD4/5 concluent [k \/ S k] (et [GoodXweak] pour le producteur) ; depuis [AXs] (consommateur, [hv = false])
    on veut le même [k], d'où des variantes « exactes » [cons_nextXT0] et [good2L_pre_offXIF0]/[goodIBnL_preXIF0]. *)

Definition tt_t (a : TT) : nat := match a with (t, _, _, _, _, _, _, _) => t end.
Definition tt_hv (a : TT) : bool := match a with (_, _, _, hv, _, _, _, _) => hv end.

(** [AXst] ⇒ [QInfoXT 0] au multiplet [(t, f, cp, f, rp, f, 0, 0)]. *)
Lemma AXst_QInfoXT t s : AXst t s -> exists cp rp, QInfoXT 0%nat (t, false, cp, false, rp, false, 0%nat, 0%nat) s.
Proof. Admitted.

(** Réciproque pour le relais. *)
Lemma QInfoXT_AXsInfo cp rp s : QInfoXT 0%nat (2%nat, false, cp, false, rp, false, 0%nat, 0%nat) s -> AXsInfo s.
Proof. Admitted.

Lemma cons_nextXT0 k curp ctxs qs R m0 mc0 h0 t s' a :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> (W2N curp <> 0)%nat -> AutoXT k curp ctxs qs m0 a -> tt_hv a = false -> RiscvMachine.getLog m0 = outlog k ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp s' -> GoodXbaseT k (nxt a) s'.
Proof. Admitted.

Section StepQD8.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** Analogue de [KHwOutQ.good2L_pre_offQIF] sur [QInfoXT], branche consommateur ([tt_t a <> 0], [hv = false]) ; [k] exact. *)
  Theorem good2L_pre_offXIF (cs : CS) k a : forall s, Good2L imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s ->
    tt_t a <> 0%nat -> tt_hv a = false ->
    runsTo XSI s (PreM (fun s' => ((Good2L imgP cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\ QInfoXT k (nxt a) s')).
  Proof. Admitted.

  Theorem goodIBnL_preXIF0 (cs : CS) k a : forall s, GoodIBnLF imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s ->
    tt_hv a = false ->
    runsTo XSI s (PreM (fun s' => (((GoodIBnLF imgP cs s' \/ GoodIBrLF imgP cs s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  QInfoXT k (nxt a) s')).
  Proof. Admitted.

  (** [GoodIBrLF] avec un processus courant non nul est impossible. *)
  Lemma goodIBrLF_curp0 (cs : CS) k a s : GoodIBrLF imgP cs s -> QInfoXT k a s -> tt_t a <> 0%nat -> False.
  Proof. Admitted.

  Theorem axs_cons_ok s : AXst 1%nat s ->
    runsTo XSI s (PreM (fun s' => AXst 2%nat s' /\ PhaseIso imgP s s')).
  Proof. Admitted.
End StepQD8.
