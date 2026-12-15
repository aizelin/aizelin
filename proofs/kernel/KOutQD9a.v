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
Require Import KChain10 KOutQM KOutQD4 KOutQD5 KOutQD6.

(** * Lot D, khw-d18 : [relay_conv], conversion du tour du relais.
    Au multiplet [(0, false, cp, false, 0x1C10, false, 0, 0)] (producteur courant, relais en [0x1C10]) : [RLX0] est exclu
    ([rp <> 0x1C00]), donc [Rch] ; la branche 5 de [QIfldX] donne soit [QInfoI 0] (producteur hors prologue), soit [QInfoAX]
    (producteur dans le prologue, avec [Good2L] pour [PmpAny], [UHi], [NextPc], [CtxAll], [AbsRun]). *)

Lemma relay_Rch cp : RchX 0%nat false cp false 0x1C10 false 0%nat 0%nat -> Rch 0%nat false cp false 0x1C10 false 0%nat 0%nat.
Proof.
  intros [H | H]; [ exact H | exfalso ].
  unfold RLX0 in H. cbn [In] in H.
  repeat (destruct H as [E | H]; [ inversion E | ]). contradiction.
Qed.

Theorem relay_conv cp s' : Good2L imgP cs_img s' -> QInfoXT 0%nat (0%nat, false, cp, false, 0x1C10, false, 0%nat, 0%nat) s' ->
  QInfoAX cs_img s' \/ QInfoI 0%nat s'.
Proof.
  intros HG HX.
  destruct HG as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & _ & Hctx & _ & Habs).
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
