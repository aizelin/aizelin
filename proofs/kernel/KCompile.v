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
Require Import KSend KRecv Kernel KTrapIrq.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Local Existing Instance coqutil.Map.SortedListString.map.
Local Existing Instance coqutil.Map.SortedListString.ok.
Local Instance mem32 : map.map (bits 32) Init.Byte.byte := SortedListWord.map 32 byte.
Local Instance mem32_ok : map.ok mem32 := SortedListWord.ok 32 byte.
Local Instance localsL32 : map.map Z (bits 32) := SortedListZ.map (bits 32).
Local Instance localsL32_ok : map.ok localsL32 := SortedListZ.ok _.
Local Instance localsH32: map.map string (bits 32) := SortedListString.map (bits 32).
Local Instance localsH32_ok : map.ok localsH32 := SortedListString.ok _.
Local Instance RV32I_bitwidth: FlatToRiscvCommon.bitwidth_iset 32 RV32IM := eq_refl.

Definition fs_kernel := &[,kernel_trap_i; syscall; send; recv].
Definition ok_of {A} (r : Result.result A) := match r with Success _ => true | _ => false end.

Definition instrs_kernel :=
  match (compile compile_ext_call fs_kernel) with Success (instrs, _, _) => instrs | _ => nil end.
Definition finfo_kernel :=
  match (compile compile_ext_call fs_kernel) with Success (_, finfo, _) => finfo | _ => nil end.
Definition req_stack_size_kernel :=
  match (compile compile_ext_call fs_kernel) with Success (_, _, r) => r | _ => 0 end.
Definition fname_kernel := "kernel_trap_i".
Definition f_rel_pos_kernel := 848.

Section Compiled.
  Local Notation word := (bits 32).

  Lemma kernel_specs (pick_sp : LeakageSemantics.PickSp) : spec_of_kernel_trap_i (mem := mem32) (map.of_list fs_kernel).
  Proof.
    pose proof (@send_ok mem32 mem32_ok pick_sp) as Hs.
    pose proof (@recv_ok mem32 mem32_ok pick_sp) as Hr.
    pose proof (@syscall_ok mem32 mem32_ok pick_sp) as Hy.
    pose proof (@kernel_trap_i_ok mem32 mem32_ok pick_sp) as Hk.
    cbv [LeakageProgramLogic.program_logic_goal_for] in Hs, Hr, Hy, Hk.
    specialize (Hs (map.of_list fs_kernel) ltac:(vm_compute; reflexivity)).
    specialize (Hr (map.of_list fs_kernel) ltac:(vm_compute; reflexivity)).
    specialize (Hy (map.of_list fs_kernel) ltac:(vm_compute; reflexivity) Hs Hr).
    exact (Hk (map.of_list fs_kernel) ltac:(vm_compute; reflexivity) Hy).
  Qed.
End Compiled.

Section Compiled2.
  Local Notation word := (bits 32).
  Local Notation RiscvMachine := MetricRiscvMachine.

  (** Le noyau compilé : depuis une machine dont la mémoire satisfait la précondition de [kernel_trap_i],
      l'exécution atteint [ret_addr] avec la postcondition de [kernel_trap_i] sur la mémoire. *)
  Theorem kernel_trap_compiled :
    forall p_funcs stack_hi ret_addr (kL : list LeakageEvent),
    exists f : LeakageSemantics.leakage -> list LeakageEvent,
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
      initial.(getTrace) = Some kL ->
      map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
      Zmod.unsigned ret_addr mod 4 = 0 ->
      LowerPipeline.arg_regs_contain (getRegs initial) [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] ->
      LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH Rdata Rexec initial ->
      FlatToRiscvCommon.runsTo initial
        (fun final : RiscvMachine =>
           exists mH' kH' nextctx ctxs' qs',
             LowerPipeline.arg_regs_contain (getRegs final) [nextctx] /\
             getLog final = getLog initial /\
             final.(getTrace) = Some (f kH') /\
             map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
             getPc final = ret_addr /\
             (Separation.sep (Separation.sep (Separation.sep
                (Scalars.scalar32 cur (N2W ((W2N curp + 1) mod npn)%nat))
                (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
                (KArrs cbase qbase tdom tsrc tdst capn ctxs' qs' doms srcs dsts)) R) mH' /\
             nextctx = Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)) /\
             ctxs_k (W2N curp) ctxs ctxs' /\ length qs' = nen /\
             (forall uf, In uf qs' -> (length (fst uf) + length (snd uf) = capn)%nat) /\
             agree_abs npn nen (absOf ctxs' qs')
                    (AbsKernel.step (fun p => W2N (nth p doms (bits.of_Z 32 0)))
                          (fun e => W2N (nth e srcs (bits.of_Z 32 0)))
                          (fun e => W2N (nth e dsts (bits.of_Z 32 0))) capn
                          (absOf ctxs qs) (decode_k ctxs (W2N curp) nen)) /\
             LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH' Rdata Rexec final).
  Proof.
    intros p_funcs stack_hi ret_addr kL.
    edestruct (@compiler_correct_wp _ _ mem32 _ leakage_ext_spec _ _ leakage_ext_spec_ok _ _ _ _ _ _ _ RV32IM _ compile_ext_call leak_ext_call compile_ext_call_correct ltac:(reflexivity) fs_kernel instrs_kernel finfo_kernel req_stack_size_kernel fname_kernel p_funcs stack_hi ret_addr f_rel_pos_kernel ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) [] kL) as [f_ [pick_sp_ H] ].
    exists f_. intros cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn R mH stack_lo Rdata Rexec initial.
    intros HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Htr Hra Hra4 Hargs Hmok.
    pose proof (kernel_specs pick_sp_) as spec.
    cbv [spec_of_kernel_trap_i] in spec.
    specialize (spec cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn R).
    pose (POST := fun (k_ : LeakageSemantics.leakage) (t_ : trace) (m_ : mem32) (r_ : list word) (mc : MetricLog) =>
       exists nextctx ctxs' qs', r_ = [nextctx] /\ t_ = getLog initial /\
         (Separation.sep (Separation.sep (Separation.sep
                (Scalars.scalar32 cur (N2W ((W2N curp + 1) mod npn)%nat))
                (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
                (KArrs cbase qbase tdom tsrc tdst capn ctxs' qs' doms srcs dsts)) R) m_ /\
             nextctx = Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)) /\
             ctxs_k (W2N curp) ctxs ctxs' /\ length qs' = nen /\
             (forall uf, In uf qs' -> (length (fst uf) + length (snd uf) = capn)%nat) /\
             agree_abs npn nen (absOf ctxs' qs')
                    (AbsKernel.step (fun p => W2N (nth p doms (bits.of_Z 32 0)))
                          (fun e => W2N (nth e srcs (bits.of_Z 32 0)))
                          (fun e => W2N (nth e dsts (bits.of_Z 32 0))) capn
                          (absOf ctxs qs) (decode_k ctxs (W2N curp) nen))).
    eapply runsToNonDet.runsTo_weaken.
    1: refine (H (getLog initial) mH [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] EmptyMetricLog _ POST
                 stack_lo Rdata Rexec initial ?[nodup] ?[call] ?[fpos] Hstk1 Hstk2 Hpc Hra Hra4 Hargs eq_refl Htr eq_refl Hmok).
    [nodup]: { vm_compute. repeat constructor; cbn; intuition discriminate. }
    [fpos]: { vm_compute. reflexivity. }
    [call]: {
      subst ne cap.
      specialize (spec [] (getLog initial) mH (conj HM (conj eq_refl (conj eq_refl (conj Hnp (conj Hl1 (conj Hl2 (conj Hl3 (conj Hl4 (conj Hl5 (conj Hcur (conj Hinv Hbig)))))))))))).
      eapply MetricLeakageSemantics.weaken_call.
      { eapply SemanticsRelations.metricleakage_to_leakage_call. exact spec. }
      cbv beta. intros k_ t_ m_ r_ mc_ (nc & -> & Ht & _ & ctxs' & qs' & Hm & Hn & Hl1' & Hl2' & Hi' & Hag).
      subst POST. cbv beta. exists nc, ctxs', qs'. repeat first [exact Hag | assumption | reflexivity | split]. }
    cbv beta. intros final (kH' & mH' & retvals & Hr & (mc' & _ & Hp) & Htr' & Hod & Hpc' & Hmok').
    destruct Hp as (nextctx & ctxs' & qs' & -> & Ht' & Hm' & Hnx & Hl1' & Hl2' & Hinv' & Hag).
    exists mH', kH', nextctx, ctxs', qs'. intuition eauto.
  Qed.
End Compiled2.
