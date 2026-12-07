(** * (b2) : fermeture de [QInfoW] sous interruption (c2, point (4)) : contre-scénario formel. *)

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
Require Import KOutQW.
Require Import KOutQS KOutQT.
Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

(** * Un producteur sauvé par interruption à un pc de [psite 0x2094] casse l'état D de [AutoQW0]

    [PendingB_PCtxW_entry] (KUConProl) donne, pour un producteur interrompu au pc [n], [PCtxW ctxs n j] : le contexte sauvé
    est à ce pc, quel qu'il soit.  L'état D de [AutoQW0] (processus 1 en 0x3068, [q0 = []]) demande [PSavedBeforeW],
    c'est-à-dire [psite n = 0x2074].  Or un producteur interrompu en état C ([AutoPCW], premier cas) a [psite n = 0x2094] :
    [PSavedAfterW] et [PSavedBeforeW] sont incompatibles (le pc sauvé est unique). *)

Lemma PCtxW_pc_uniq ctxs n j n' j' : PCtxW ctxs n j -> PCtxW ctxs n' j' -> n = n'.
Proof.
  intros H H'. pose proof (PCtxW_range _ _ _ H) as (R1 & _). pose proof (PCtxW_range _ _ _ H') as (R2 & _).
  destruct H as (E & _). destruct H' as (E' & _).
  refine (pcZ_inj n n' _ _ (eq_trans (eq_sym E) E')); lia.
Qed.

Lemma PSavedAfterW_not_Before ctxs j x : PSavedAfterW ctxs j -> ~ PSavedBeforeW ctxs x.
Proof.
  intros (n & Hn & Hs) (n' & j' & Hn' & Hs' & _).
  pose proof (PCtxW_pc_uniq _ _ _ _ _ Hn Hn') as ->. rewrite Hs in Hs'. discriminate Hs'.
Qed.

(** L'état D de [AutoQW0] est donc impossible dès que le contexte sauvé du producteur est de site 0x2094. *)
Lemma autoQW0_D_not_after k curp ctxs qs m0 j :
  PSavedAfterW ctxs j ->
  ~ (W2N curp = 1%nat /\ RiscvMachine.getPc m0 = pcZ 0x3068 /\ q0of qs = [] /\ PSavedBeforeW ctxs (nextz (ic k)) /\
     ctxw ctxs 2 32 = pcZ 0x1C08).
Proof. intros H (_ & _ & _ & HB & _). exact (PSavedAfterW_not_Before _ _ _ H HB). Qed.

Print Assumptions autoQW0_D_not_after.
