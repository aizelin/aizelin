(** * Deux exécutions : les actions abstraites d'une phase ne dépendent que des registres à la trap.

    [phase_acts_congr] : [KChain8.phase_acts] (l'action [Compute] portant le mot a1 sauvegardé, puis l'action décodée) ne lit
    que les cases a0, a1 et a7 du bloc du processus courant, que [entry_ctxs] remplit avec les registres à la trap :
    elle ne dépend ni du reste des contextes (donc pas de ceux des autres processus) ni de la mémoire. *)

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
Require Import KSend KRecv KArr Kernel KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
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
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR processor.KernelPmpProc coqutil.Byte riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
Require Import KChain9.
Section TwoRun.
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
  Lemma In_save_regs_10 : In 10 save_regs.
  Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.
  Lemma In_save_regs_11 : In 11 save_regs.
  Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.
  Lemma In_save_regs_17 : In 17 save_regs.
  Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.

  Lemma phase_acts_congr p (regs : regsT) (h : HW) (ctxs1 ctxs2 : list word) nen :
    (36 * p + 35 <= length ctxs1)%nat -> (36 * p + 35 <= length ctxs2)%nat ->
    phase_acts p regs h ctxs1 nen = phase_acts p regs h ctxs2 nen.
  Proof.
    intros H1 H2. unfold phase_acts, decode.
    pose proof (nth_entry_saved p regs h ctxs1 11 H1 In_save_regs_11) as A1.
    pose proof (nth_entry_saved p regs h ctxs2 11 H2 In_save_regs_11) as A2.
    pose proof (nth_entry_saved p regs h ctxs1 10 H1 In_save_regs_10) as B1.
    pose proof (nth_entry_saved p regs h ctxs2 10 H2 In_save_regs_10) as B2.
    pose proof (nth_entry_saved p regs h ctxs1 17 H1 In_save_regs_17) as C1.
    pose proof (nth_entry_saved p regs h ctxs2 17 H2 In_save_regs_17) as C2.
    change (Z.to_nat 11) with 11%nat in A1, A2. change (Z.to_nat 10) with 10%nat in B1, B2.
    change (Z.to_nat 17) with 17%nat in C1, C2.
    rewrite A1, A2, B1, B2, C1, C2. reflexivity.
  Qed.
End TwoRun.
