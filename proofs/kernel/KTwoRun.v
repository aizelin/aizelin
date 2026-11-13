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

Section TwoRunVals.
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).

  (** Les registres a0, a1, a7 à la trap d'un des six points de reprise : le numéro d'appel est fixé par le point de
      reprise, a1 par a1 (ou s0) au départ de la phase, et a0 pour les appels qui le lisent. *)
  Lemma valsat_regs (pc : word) (regs1 regs2 : regsT) pcE1 pcE2 (r1 r2 : regsT) :
    (pc = pcZ 0x2000 \/ pc = pcZ 0x2078 \/ pc = pcZ 0x2098 \/ pc = pcZ 0x3000 \/ pc = pcZ 0x3068 \/ pc = pcZ 0x3078) ->
    getReg regs1 8 = getReg regs2 8 -> getReg regs1 11 = getReg regs2 11 ->
    ValsAt pc regs1 pcE1 r1 -> ValsAt pc regs2 pcE2 r2 ->
    getReg r1 17 = getReg r2 17 /\ getReg r1 11 = getReg r2 11 /\
    (Zmod.unsigned (getReg r1 17) = 1 \/ Zmod.unsigned (getReg r1 17) = 2 -> getReg r1 10 = getReg r2 10).
  Proof.
    intros Hpc H8 H11 V1 V2.
    destruct V1 as (a1 & b1 & c1 & d1 & e1). destruct V2 as (a2 & b2 & c2 & d2 & e2).
    destruct Hpc as [E | [E | [E | [E | [E | E] ] ] ] ].
    - destruct (a1 E) as (_ & (R17a & _) & (_ & R10a & R11a)). destruct (a2 E) as (_ & (R17b & _) & (_ & R10b & R11b)).
      refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
    - destruct (b1 E) as (_ & (R17a & _) & (_ & R11a)). destruct (b2 E) as (_ & (R17b & _) & (_ & R11b)).
      refine (conj _ (conj _ _)); [congruence | congruence | ].
      intros [H | H]; rewrite R17a in H; vm_compute in H; discriminate H.
    - destruct (c1 E) as (_ & (R17a & _) & (R8a & R10a & R11a)). destruct (c2 E) as (_ & (R17b & _) & (R8b & R10b & R11b)).
      rewrite H8 in R11a. refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
    - destruct (d1 (or_introl E)) as (_ & (R17a & _) & (R10a & R11a)). destruct (d2 (or_introl E)) as (_ & (R17b & _) & (R10b & R11b)).
      refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
    - destruct (e1 E) as (_ & (R17a & _) & R11a). destruct (e2 E) as (_ & (R17b & _) & R11b).
      refine (conj _ (conj _ _)); [congruence | congruence | ].
      intros [H | H]; rewrite R17a in H; vm_compute in H; discriminate H.
    - destruct (d1 (or_intror E)) as (_ & (R17a & _) & (R10a & R11a)). destruct (d2 (or_intror E)) as (_ & (R17b & _) & (R10b & R11b)).
      refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
  Qed.

  (** Les actions de la phase ne dépendent que de a1, a7 et, pour les appels, de a0 aux registres de la trap. *)
  Lemma phase_acts_regs p (regs1 regs2 : regsT) (h1 h2 : HW) (ctxs1 ctxs2 : list word) nen :
    (36 * p + 35 <= length ctxs1)%nat -> (36 * p + 35 <= length ctxs2)%nat ->
    getReg regs1 11 = getReg regs2 11 -> getReg regs1 17 = getReg regs2 17 ->
    (Zmod.unsigned (getReg regs1 17) = 1 \/ Zmod.unsigned (getReg regs1 17) = 2 -> getReg regs1 10 = getReg regs2 10) ->
    phase_acts p regs1 h1 ctxs1 nen = phase_acts p regs2 h2 ctxs2 nen.
  Proof.
    intros L1 L2 E11 E17 E10. unfold phase_acts, decode.
    pose proof (nth_entry_saved p regs1 h1 ctxs1 11 L1 In_save_regs_11) as A1.
    pose proof (nth_entry_saved p regs2 h2 ctxs2 11 L2 In_save_regs_11) as A2.
    pose proof (nth_entry_saved p regs1 h1 ctxs1 10 L1 In_save_regs_10) as B1.
    pose proof (nth_entry_saved p regs2 h2 ctxs2 10 L2 In_save_regs_10) as B2.
    pose proof (nth_entry_saved p regs1 h1 ctxs1 17 L1 In_save_regs_17) as C1.
    pose proof (nth_entry_saved p regs2 h2 ctxs2 17 L2 In_save_regs_17) as C2.
    change (Z.to_nat 11) with 11%nat in A1, A2. change (Z.to_nat 10) with 10%nat in B1, B2.
    change (Z.to_nat 17) with 17%nat in C1, C2.
    rewrite A1, A2, B1, B2, C1, C2. rewrite <- E17, <- E11.
    destruct (Z.eqb (Zmod.unsigned (getReg regs1 17)) 1) eqn:Ea.
    - apply Z.eqb_eq in Ea. rewrite <- (E10 (or_introl Ea)). reflexivity.
    - destruct (Z.eqb (Zmod.unsigned (getReg regs1 17)) 2) eqn:Eb.
      + apply Z.eqb_eq in Eb. rewrite <- (E10 (or_intror Eb)). reflexivity.
      + reflexivity.
  Qed.
End TwoRunVals.
