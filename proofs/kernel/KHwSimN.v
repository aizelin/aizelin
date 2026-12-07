(** * T14 lot 5.3 (compilé contre ~/final-main3-kb) : la machine ombre avec compte.

    [liveI_evN] : jumeau compté de [KHwProg.liveI_ev] : une exécution de la machine ombre sans interruptions, en au plus
    [n] pas [XS], se transporte en au plus [n] pas [pstep] (interruptions comprises) de toute machine [s] au-dessus
    d'elle ([XLeM]), vers une machine au-dessus d'un état de la postcondition. *)

Require Import Coq.Lists.List Coq.micromega.Lia.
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
Require compiler.SeparationLogic compiler.regs_initialized compiler.GoFlatToRiscv.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.OfListWord coqutil.Word.LittleEndianList coqutil.Lift1Prop coqutil.Datatypes.PropSet.
Require Import KImageLayout KImageStat KChain8 KImageBoot KLayout KExist KImageMem KImageEx.
Require Import KImageWords KImageHex KImageHex2 KSafeImg KFinal.
Require Import processor.KernelMT processor.KernelBootRT.
Require Import KReset KRTEmbedQ KChain9.

Open Scope Z_scope.
Local Open Scope list_scope.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Platform.FE310ExtSpec riscv.Platform.MetricLogging riscv.Platform.RiscvMachine.
Require Import Kami.Syntax Kami.Semantics.
Require Import processor.KamiRiscv processor.KamiPrivEnd processor.Consistency.
Require Import processor.KernelXLe processor.KernelUnch processor.KernelIrq processor.KernelIrqRun.
Require Import processor.KernelUSysR.
Require Import KHwInv KHwMem KHwIrq KHw KChain10 KOut KHwOut KLive KHwLive.
Require processor.KamiHwProg.

Require Import processor.KernelCount.

Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Lemma liveI_evN (Q0 : MPrivMachine -> Prop) : forall n s0, runsToN XS n s0 Q0 ->
  forall s, XLeM s0 s -> Unch img_mem xs_img2 s0 -> IrqOff s0 ->
  runsToN (fun (s1 : MPrivMachine) (P1 : MPrivMachine -> Prop) => KamiPrivEnd.pstep s1 P1) n s (fun u => exists u0, XLeM u0 u /\ Q0 u0).
Proof.
  intros n s0 H. induction H as [n s0 P HP | n s0 P mid Hstep Hmid IH]; intros s Hl HU HI.
  - apply rtnDone. exists s0. exact (conj Hl HP).
  - refine (rtnStep _ _ _ _ (fun s' => exists t0, XLeM t0 s' /\ mid t0 /\ Unch img_mem xs_img2 t0 /\ IrqOff t0) _ _).
    + intros b.
      assert (H0 : sat_step_irq b (run1 RV32IM : M unit) s0 (fun t => mid t /\ Unch img_mem xs_img2 t /\ IrqOff t)).
      { split; [ intros Ht; exfalso; exact (irq_off_not_taken b s0 HI Ht) | ].
        unfold XS, sat_step in Hstep.
        pose proof (sat_unch (Hw := eq_refl) img_mem xs_img2 _ s0 _ _ HU Hstep) as H2.
        pose proof (run1_irq s0 _ (fetchok_of_unch s0 HU) H2) as H3.
        unfold sat_step in *. eapply sat_weaken; [ | | exact H3 ].
        - intros r t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2].
          split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ]
                 | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
        - intros t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2].
          split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ]
                 | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ]. }
      exact (step_irq_xle b _ s0 s _ Hl H0).
    + intros s' (t0 & Hl0 & Hm & HU0 & HI0). exact (IH t0 Hm s' Hl0 HU0 HI0).
Qed.
