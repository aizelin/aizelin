(** * (b2-ii) : branche d interruption de l automate [AutoQI] (c2, point (4)). *)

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
Require Import KOutQI.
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



(** * Tour perdu par interruption : fermeture de [Rch] *)
Lemma Rch_irq py cp hv rp rv q0n q1n : Rch 0%nat py cp hv rp rv q0n q1n -> Rch 1%nat py cp hv rp rv q0n q1n.
Proof.
  unfold Rch, RL. intro H. cbn [In] in H.
  repeat (destruct H as [E | H]; [ inversion E; subst; rch | ]). contradiction.
Qed.

(** * Interruption du producteur : [AutoQI] passe au consommateur

    Contrat de l'entrée d'interruption suivie du cycle du noyau (hypothèses, à fournir par un [KSafeGI] raffiné :
    [IrqPostG] ne livre ni l'égalité des contextes 1 et 2, ni celle de [q0], ni le pc et a1 repris du contexte 1) :
    le contexte 0 est l'état interrompu, les contextes 1 et 2 et la file sont inchangés, le nouvel état reprend le contexte 1. *)
Theorem autoQI_irq k curp ctxs qs m0 curp' ctxs' qs' m :
  AutoQI k curp ctxs qs m0 -> W2N curp = 0%nat -> W2N curp' = 1%nat ->
  ctxw ctxs' 0 32 = RiscvMachine.getPc m0 ->
  (forall r, In r save_regs -> getReg (RiscvMachine.getRegs m0) r = ctxw ctxs' 0 (Z.to_nat r)) ->
  ctxw ctxs' 1 32 = ctxw ctxs 1 32 -> ctxw ctxs' 1 11 = ctxw ctxs 1 11 -> ctxw ctxs' 2 32 = ctxw ctxs 2 32 ->
  q0of qs' = q0of qs -> q1of qs' = q1of qs -> ctxw ctxs' 2 11 = ctxw ctxs 2 11 ->
  RiscvMachine.getPc m = ctxw ctxs' 1 32 -> getReg (RiscvMachine.getRegs m) 11 = ctxw ctxs' 1 11 ->
  AutoQI k curp' ctxs' qs' m.
Proof.
  intros HA H0 H1 Hs0 Hr0 Hs1 Hs11 Hs2 Hq Hq1 Hs211 Hpc Hr11.
  destruct HA as (py & cp & hv & rp & rv & q0n & q1n & HR & HQ).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q5 H0) as (n & j & Hpc0 & HOK & HRW & Hsite & Hpx).
  destruct (Q2 ltac:(lia)) as (Q2a & Q2b). destruct (Q4 ltac:(lia)) as (Q4a & Q4b).
  exists py, cp, hv, rp, rv, q0n, q1n. rewrite H1. rewrite H0 in HR.
  split; [ exact (Rch_irq _ _ _ _ _ _ _ HR) | ].
  refine (QI_c1 k curp' ctxs' qs' m py cp hv rp rv q0n q1n H1 _ _ _ _ _ _ _).
  - rewrite Hpc, Hs1. exact Q2a.
  - intros E. rewrite Hr11, Hs11. exact (Q2b E).
  - rewrite Hs2. exact Q4a.
  - intros E. rewrite Hs211. exact (Q4b E).
  - exists n, j. refine (conj _ (conj Hsite Hpx)).
    refine (conj _ (ex_intro _ (RiscvMachine.getRegs m0) (conj Hr0 (conj HOK HRW)))).
    rewrite Hs0. exact Hpc0.
  - rewrite Hq. exact Q7.
  - rewrite Hq1. exact Q8.
Qed.

Print Assumptions Rch_irq.
Print Assumptions autoQI_irq.
