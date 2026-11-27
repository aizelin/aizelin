(** T14, lot 3a : borne d'instructions du noyau compilé, sous la forme de [KChain.kernel_trap_compiled_log]
    (trace de fuite de départ quelconque, journal inchangé), puis en pas comptés.

    [kernel_trap_compiled_log_cost] : comme [kernel_trap_compiled_log], plus
    [instructions(final) <= instructions(initial) + KERNEL_COST_B capn] ; [kernel_trap_compiled_log_N] :
    la même chose en [runsToN KernelCountRun.cstep (KERNEL_COST_B capn)].  Preuve : comme celle de
    [kernel_trap_compiled_log] à partir de [KKernelCost.kernel_trap_compiled_cost] ; l'oubli de la trace
    ([forget]) et [settr] ne changent pas les métriques. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KKernelCost.
Require Import processor.KernelForget.
Require processor.KernelCountRun processor.KernelCount.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Existing Instance KCompile.mem32.
Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32.
Existing Instance KCompile.localsL32_ok.
Local Instance localsH32: map.map string (bits 32) := SortedListString.map (bits 32).
Existing Instance KCompile.localsH32_ok.
Local Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.

Section LogCost.
  Local Notation word := (bits 32).
  Local Notation RiscvMachine := MetricRiscvMachine.
  Local Notation instr := riscv.Platform.MetricLogging.instructions.

  Lemma forget_metrics m : getMetrics (forget m) = getMetrics m.
  Proof. destruct m as [ [r p n me x l t0] mc ]. reflexivity. Qed.
  Lemma settr_metrics m t : getMetrics (settr m t) = getMetrics m.
  Proof. destruct m as [ [r p n me x l t0] mc ]. reflexivity. Qed.

  Theorem kernel_trap_compiled_log_cost :
    forall p_funcs stack_hi ret_addr,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) (mH : mem32) stack_lo Rdata Rexec (initial : RiscvMachine),
      (Separation.sep (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
          (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
          (KArrs cbase qbase tdom tsrc tdst capn ctxs qs doms srcs dsts)) R) mH ->
      ne = N2W nen -> cap = N2W capn ->
      (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> length qs = nen ->
      length doms = npn -> length srcs = nen -> length dsts = nen ->
      (W2N curp < npn)%nat ->
      (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) ->
      Z.of_nat (npn + nen + capn)%nat < 2 ^ 20 ->
      req_stack_size_kernel <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word ->
      Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word = 0 ->
      getPc initial = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
      Zmod.unsigned ret_addr mod 4 = 0 ->
      LowerPipeline.arg_regs_contain (getRegs initial) [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] ->
      LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH Rdata Rexec initial ->
      FlatToRiscvCommon.runsTo initial
        (fun final => (KPostM p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs
           doms srcs dsts npn nen capn R final /\ getLog final = getLog initial) /\
           instr (getMetrics final) <= instr (getMetrics initial) + KERNEL_COST_B capn).
  Proof.
    intros p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R mH stack_lo Rdata Rexec initial HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok.
    destruct (getTrace initial) as [kL|] eqn:Et.
    - destruct (kernel_trap_compiled_cost p_funcs stack_hi ret_addr kL) as [f Hf].
      pose proof (Hf cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn R mH stack_lo Rdata
        Rexec initial HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Et Hra Hra4 Hargs Hmok) as Hrun.
      eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
      intros final (Hfin & Hc). split; [|exact Hc]. split; [exact (KPost_to_M Hfin)|].
      destruct Hfin as (mH' & kH' & nc & ctxs' & qs' & _ & Hlog & _). exact Hlog.
    - destruct (kernel_trap_compiled_cost p_funcs stack_hi ret_addr []) as [f Hf].
      pose proof (Hf cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn R mH stack_lo Rdata
        Rexec (settr initial (Some [])) HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
        ltac:(rewrite settr_pc; exact Hpc) (settr_trace _ _)
        ltac:(rewrite settr_regs; exact Hra) Hra4
        ltac:(rewrite settr_regs; exact Hargs) (machine_ok_settr _ _ _ _ _ _ _ _ Hmok)) as Hrun.
      pose proof (runsTo_forget _ _ Hrun) as Hfg.
      rewrite (forget_settr_none _ Et) in Hfg.
      eapply runsToNonDet.runsTo_weaken; [exact Hfg|].
      intros final (m0 & (Hm0 & Hc) & ->).
      split; [|rewrite forget_metrics; rewrite settr_metrics in Hc; exact Hc].
      split; [apply KPostM_forget; exact (KPost_to_M Hm0)|].
      rewrite forget_log. destruct Hm0 as (mH' & kH' & nc & ctxs' & qs' & _ & Hlog & _).
      rewrite Hlog, settr_log. reflexivity.
  Qed.

  Theorem kernel_trap_compiled_log_N :
    forall p_funcs stack_hi ret_addr,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) (mH : mem32) stack_lo Rdata Rexec (initial : RiscvMachine),
      (Separation.sep (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
          (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
          (KArrs cbase qbase tdom tsrc tdst capn ctxs qs doms srcs dsts)) R) mH ->
      ne = N2W nen -> cap = N2W capn ->
      (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> length qs = nen ->
      length doms = npn -> length srcs = nen -> length dsts = nen ->
      (W2N curp < npn)%nat ->
      (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) ->
      Z.of_nat (npn + nen + capn)%nat < 2 ^ 20 ->
      req_stack_size_kernel <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word ->
      Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word = 0 ->
      getPc initial = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
      Zmod.unsigned ret_addr mod 4 = 0 ->
      LowerPipeline.arg_regs_contain (getRegs initial) [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] ->
      LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH Rdata Rexec initial ->
      processor.KernelCount.runsToN KernelCountRun.cstep (Z.to_nat (KERNEL_COST_B capn)) initial
        (fun final => KPostM p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs
           doms srcs dsts npn nen capn R final /\ getLog final = getLog initial).
  Proof.
    intros p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R mH stack_lo Rdata Rexec initial HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok.
    pose proof (kernel_trap_compiled_log_cost p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs
      doms srcs dsts npn nen capn R mH stack_lo Rdata Rexec initial
      HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok) as H.
    destruct Hmok as (_ & _ & _ & _ & _ & _ & Hvalid).
    exact (KernelCountRun.runsTo_bound_N (Hw := eq_refl) (Mem_ok := mem32_ok) initial _ (KERNEL_COST_B capn) Hvalid H).
  Qed.
End LogCost.
