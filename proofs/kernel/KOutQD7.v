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

(** * Lot D, fait [nextwi_sp] (session khw-d10).
    [NextWI] ne livre pas [sp] ; [ksafeGWI2_img] (KOutQK) le livre sous la forme [X2Fact] (lu dans le slot 2 du contexte du
    processus suivant, après le dernier [lw sp, 8(sp)] de [trap_exit_correct]).  On le convertit ici en
    [getReg regs 2 = ctxw ctxs' (W2N curp') 2], à partir de [Dyn] (lecture d'un mot de contexte, [Dyn_ctx_load]). *)

Lemma x2fact_sp curp curp' ctxs' qs' R' m mc h2 :
  Dyn imgP curp' ctxs' qs' R' m mc h2 -> W2N curp' = ((W2N curp + 1) mod 3)%nat ->
  X2Fact (pr_cbase imgP) (pr_npn imgP) curp (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User) ->
  getReg (RiscvMachine.getRegs m) 2 = ctxw ctxs' (W2N curp') 2.
Proof.
  intros HD Hw HX. destruct HX as (z8 & Hl & Hsp). cbv [mpbase getMachine] in Hl, Hsp.
  assert (Hq : (W2N curp' < pr_npn imgP)%nat).
  { rewrite img_npn, Hw. apply Nat.mod_upper_bound. lia. }
  pose proof (Dyn_ctx_load imgP curp' ctxs' qs' R' m mc h2 (W2N curp') 2 HD Hq ltac:(lia)) as Hd.
  rewrite img_npn in Hl. rewrite <- Hw in Hl.
  change (4 * Z.of_nat 2) with 8 in Hd.
  pose proof (eq_trans (eq_sym Hl) Hd) as E. injection E as ->.
  rewrite Hsp. apply Zmod.unsigned_inj.
  rewrite (unsigned_int32ToReg (Hw := eq_refl)).
  - reflexivity.
  - pose proof (Zmod.unsigned_range (nth (36 * W2N curp' + 2) ctxs' (bits.of_Z 32 0))) as Hr.
    first [exact Hr | (cbn in Hr; exact Hr) | (cbn in Hr |- *; lia)].
Qed.
