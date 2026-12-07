(** * J6 : la chaîne tremplin → noyau compilé → [trap_exit], avec oubli de la trace de fuite.

    [KEnd.kernel_roundtrip] suppose que la trace de fuite de la machine au début du noyau est
    [Some _], ce qui est faux derrière [trap_entry] (les instructions CSR rendent la trace [None],
    voir [KernelForget.v]).  Ici on applique [kernel_trap_compiled] avec une trace [Some []] fabriquée
    puis on oublie la trace ([runsTo_forget]).  Le résultat est une postcondition [KPostM] qui ne dit
    rien de la trace ni des registres de départ.  [tramp_kernel_exit] enchaîne ensuite [tramp_correct]
    (le tremplin), le noyau compilé et [trap_exit] à partir d'une machine arrivée au tremplin. *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd.
Require Import processor.KernelPmpProc processor.KernelPmpSnip.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Section Chain.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation RiscvMachine := MetricRiscvMachine.

  (** Même machine, autre trace. *)
  Definition settr (m : RiscvMachine) (t : option (list LeakageEvent)) : RiscvMachine :=
    let 'mkMetricRiscvMachine (mkRiscvMachine r p n me x l _) mc := m in
    mkMetricRiscvMachine (mkRiscvMachine r p n me x l t) mc.

  Lemma machine_ok_settr p_funcs ss se (mH : mem32) Rdata Rexec m t :
    LowerPipeline.machine_ok p_funcs ss se instrs_kernel mH Rdata Rexec m ->
    LowerPipeline.machine_ok p_funcs ss se instrs_kernel mH Rdata Rexec (settr m t).
  Proof. destruct m as [ [r p n me x l t0] mc ]. cbn. intros H. exact H. Qed.

  Lemma machine_ok_forget p_funcs ss se (mH : mem32) Rdata Rexec m :
    LowerPipeline.machine_ok p_funcs ss se instrs_kernel mH Rdata Rexec m ->
    LowerPipeline.machine_ok p_funcs ss se instrs_kernel mH Rdata Rexec (forget m).
  Proof. destruct m as [ [r p n me x l t0] mc ]. cbn. intros H. exact H. Qed.

  (** Postcondition du noyau compilé, sans trace et sans référence à la machine de départ. *)
  Definition KPostM p_funcs ret_addr stack_lo stack_hi Rdata Rexec
    (cur cbase qbase tdom tsrc tdst curp : word) (ctxs : list word) (qs : list (list word * list word))
    (doms srcs dsts : list word) (npn nen capn : nat) (R : mem32 -> Prop) (final : RiscvMachine) : Prop :=
    exists mH' nextctx ctxs' qs',
      LowerPipeline.arg_regs_contain (getRegs final) [nextctx] /\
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
      LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH' Rdata Rexec final.

  Lemma KPostM_forget p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs
    doms srcs dsts npn nen capn R m :
    KPostM p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts
      npn nen capn R m ->
    KPostM p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts
      npn nen capn R (forget m).
  Proof.
    intros (mH' & nc & ctxs' & qs' & Ha & Hp & Hs & Hn & Hl1 & Hl2 & Hi & Hg & Hm).
    exists mH', nc, ctxs', qs'.
    destruct m as [ [r p n me x l t0] mc ]. cbn in *.
    repeat (split; [assumption|]). exact Hm.
  Qed.

  Lemma forget_settr_none m : getTrace (getMachine m) = None -> forget (settr m (Some [])) = m.
  Proof. destruct m as [ [r p n me x l t0] mc ]. cbn. intros ->. reflexivity. Qed.

  Lemma KPost_to_M {f p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs
    doms srcs dsts npn nen capn R initial final} :
    KPost f p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts
      npn nen capn R initial final ->
    KPostM p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts
      npn nen capn R final.
  Proof.
    intros (mH' & kH' & nc & ctxs' & qs' & Ha & _ & _ & _ & Hp & Hs & Hn & Hl1 & Hl2 & Hi & Hg & Hm).
    exists mH', nc, ctxs', qs'. repeat (split; [assumption|]). exact Hm.
  Qed.

  Lemma settr_regs m t : getRegs (settr m t) = getRegs m.
  Proof. destruct m as [ [r p n me x l t0] mc ]. reflexivity. Qed.
  Lemma settr_pc m t : getPc (settr m t) = getPc m.
  Proof. destruct m as [ [r p n me x l t0] mc ]. reflexivity. Qed.
  Lemma settr_trace m t : getTrace (settr m t) = t.
  Proof. destruct m as [ [r p n me x l t0] mc ]. reflexivity. Qed.

  (** [kernel_trap_compiled] sans hypothèse sur la trace de fuite de la machine de départ. *)
  Theorem kernel_trap_compiled_nt :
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
        (KPostM p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs
           doms srcs dsts npn nen capn R).
  Proof.
    intros p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R mH stack_lo Rdata Rexec initial HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok.
    destruct (getTrace initial) as [kL|] eqn:Et.
    - destruct (kernel_trap_compiled p_funcs stack_hi ret_addr kL) as [f Hf].
      pose proof (Hf cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn R mH stack_lo Rdata
        Rexec initial HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Et Hra Hra4 Hargs Hmok) as Hrun.
      eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
      intros final Hfin. exact (KPost_to_M Hfin).
    - destruct (kernel_trap_compiled p_funcs stack_hi ret_addr []) as [f Hf].
      pose proof (Hf cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn R mH stack_lo Rdata
        Rexec (settr initial (Some [])) HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
        ltac:(rewrite settr_pc; exact Hpc) (settr_trace _ _)
        ltac:(rewrite settr_regs; exact Hra) Hra4
        ltac:(rewrite settr_regs; exact Hargs) (machine_ok_settr _ _ _ _ _ _ _ _ Hmok)) as Hrun.
      pose proof (runsTo_forget _ _ Hrun) as Hfg.
      rewrite (forget_settr_none _ Et) in Hfg.
      eapply runsToNonDet.runsTo_weaken; [exact Hfg|].
      intros final (m0 & Hm0 & ->). apply KPostM_forget. exact (KPost_to_M Hm0).
  Qed.

  Lemma settr_log m t : getLog (settr m t) = getLog m.
  Proof. destruct m as [ [r p n me x l t0] mc ]. reflexivity. Qed.
  Lemma forget_log m : getLog (forget m) = getLog m.
  Proof. destruct m as [ [r p n me x l t0] mc ]. reflexivity. Qed.

  (** C6 : de même, et le noyau compilé ne change pas le journal des entrées-sorties. *)
  Theorem kernel_trap_compiled_log :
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
        (fun final => KPostM p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs
           doms srcs dsts npn nen capn R final /\ getLog final = getLog initial).
  Proof.
    intros p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R mH stack_lo Rdata Rexec initial HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok.
    destruct (getTrace initial) as [kL|] eqn:Et.
    - destruct (kernel_trap_compiled p_funcs stack_hi ret_addr kL) as [f Hf].
      pose proof (Hf cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn R mH stack_lo Rdata
        Rexec initial HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Et Hra Hra4 Hargs Hmok) as Hrun.
      eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
      intros final Hfin. split; [exact (KPost_to_M Hfin)|].
      destruct Hfin as (mH' & kH' & nc & ctxs' & qs' & _ & Hlog & _). exact Hlog.
    - destruct (kernel_trap_compiled p_funcs stack_hi ret_addr []) as [f Hf].
      pose proof (Hf cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn R mH stack_lo Rdata
        Rexec (settr initial (Some [])) HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
        ltac:(rewrite settr_pc; exact Hpc) (settr_trace _ _)
        ltac:(rewrite settr_regs; exact Hra) Hra4
        ltac:(rewrite settr_regs; exact Hargs) (machine_ok_settr _ _ _ _ _ _ _ _ Hmok)) as Hrun.
      pose proof (runsTo_forget _ _ Hrun) as Hfg.
      rewrite (forget_settr_none _ Et) in Hfg.
      eapply runsToNonDet.runsTo_weaken; [exact Hfg|].
      intros final (m0 & Hm0 & ->). split; [apply KPostM_forget; exact (KPost_to_M Hm0)|].
      rewrite forget_log. destruct Hm0 as (mH' & kH' & nc & ctxs' & qs' & _ & Hlog & _).
      rewrite Hlog, settr_log. reflexivity.
  Qed.

  (** Les huit mots d'arguments au sommet de la pile du noyau. *)
  Lemma args_load (ksp : word) (args : list word) i R (m : mem32) :
    (i < length args)%nat ->
    (array scalar32 (bits.of_Z 32 4) ksp args * R)%sep m ->
    Memory.load_Z m (slot ksp (4 * Z.of_nat i)) 4 = Some (Zmod.unsigned (nth i args (bits.of_Z 32 0))).
  Proof.
    intros Hi Hm.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) ksp i args R m Hi Hm) as (Rest & Hc & _).
    assert (E: slot ksp (4 * Z.of_nat i) = addr_at (bits.of_Z 32 4) ksp i).
    { unfold slot, addr_at, Utility.add, ZToReg. change (Zmod.unsigned (bits.of_Z 32 4)) with 4. reflexivity. }
    rewrite E.
    refine (eq_trans (Scalars.load_Z_of_sep Syntax.access_size.four _ _ _ _ Hc) _).
    f_equal. cbv [Scalars.truncate_Z]. cbn.
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
    pose proof (bits.unsigned_range (nth i args (bits.of_Z 32 0)) ltac:(lia)) as Hr.
    apply Z.mod_small. exact Hr.
  Qed.

  (** [hclr] (le [csrw mie, zero] du tremplin) ne touche que [mtie]/[msie]/[meie]. *)
  Lemma h_mpp_hclr (h : HW) : h_mpp (hclr h) = h_mpp h. Proof. reflexivity. Qed.
  Lemma h_mepc_hclr (h : HW) : h_mepc (hclr h) = h_mepc h. Proof. reflexivity. Qed.
  Lemma h_mscratch_hclr (h : HW) : h_mscratch (hclr h) = h_mscratch h. Proof. reflexivity. Qed.
  Lemma h_mtvec_hclr (h : HW) : h_mtvec (hclr h) = h_mtvec h. Proof. reflexivity. Qed.
  Lemma h_mprv_hclr (h : HW) : h_mprv (hclr h) = h_mprv h. Proof. reflexivity. Qed.

  Lemma no_inv_tramp jal_imm : forall i, In i (tramp_prog jal_imm) -> GoFlatToRiscv.not_InvalidInstruction i.
  Proof.
    intros i Hi. unfold tramp_prog in Hi. apply in_app_iff in Hi as [Hi|Hi].
    - apply in_map_iff in Hi as [ p [ <- _ ] ]. exact I.
    - destruct Hi as [ <- | [ <- | [] ] ]; exact I.
  Qed.

  Definition RdataK (stack_hi : word) (args : list word) (Rdata0 : mem32 -> Prop) : mem32 -> Prop :=
    Separation.sep (array scalar32 (bits.of_Z 32 4) stack_hi args) Rdata0.

  Definition RexecK (tramp_pc : word) (jal_imm : Z) (ret_addr : word) : mem32 -> Prop :=
    Separation.sep (compiler.SeparationLogic.program RV32IM tramp_pc (tramp_prog jal_imm))
                   (Separation.sep (compiler.SeparationLogic.program RV32IM ret_addr exit_prog_a0) RsnipK).

  (** Le code exécutable de la trap, plus un cadre exécutable [Rx] (le code d'entrée) : le noyau compilé le
      garde exécutable, ce qui permet d'entrer dans le noyau à la trap suivante. *)
  Definition RexecKx (tramp_pc : word) (jal_imm : Z) (ret_addr : word) (Rx : mem32 -> Prop) : mem32 -> Prop :=
    Separation.sep (RexecK tramp_pc jal_imm ret_addr) Rx.

  (** Les hypothèses de [trap_exit_a0_correct] sont satisfaites par la postcondition du noyau. *)
  Lemma exit_ready_K p_funcs ret_addr stack_lo stack_hi Rdata0 args tramp_pc jal_imm Rx
    (cur cbase qbase tdom tsrc tdst curp : word) (ctxs : list word) (qs : list (list word * list word))
    (doms srcs dsts : list word) (npn nen capn : nat) (R : mem32 -> Prop) (b' : RiscvMachine) :
    (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> CtxCfg npn ctxs ->
    KPostM p_funcs ret_addr stack_lo stack_hi (RdataK stack_hi args Rdata0) (RexecKx tramp_pc jal_imm ret_addr Rx)
      cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn R b' ->
    getPc b' = ret_addr /\ getNextPc b' = Zmod.add ret_addr 4 /\
    getReg (getRegs b') 10 = Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)) /\
    CodeAt (getMem b') ret_addr exit_prog_a0 /\ XAt (getXAddrs b') ret_addr 39 /\
    (exists z, Memory.load_Z (getMem b')
       (slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) 128) 4 = Some z) /\
    (exists z, Memory.load_Z (getMem b')
       (slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) 8) 4 = Some z) /\
    (exists z, Memory.load_Z (getMem b')
       (slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) 0) 4 = Some z /\ SnipZ z) /\
    (forall r, In r save_regs -> exists z, Memory.load_Z (getMem b')
       (slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) (4 * r)) 4 = Some z) /\
    Snips (getMem b') (getXAddrs b').
  Proof.
    intros Hnp Hl1 HCfg (mH' & nextctx & ctxs' & qs' & Hargs' & Hpc' & Hsep & Hnx & Hck & Hlq & Hinv' & Hag & Hmok').
    destruct (ctxs_k_unch _ _ _ Hck) as (Hlc & Hunch).
    destruct Hmok' as (Hmem & Hsub & Hal4 & Hnpc & _).
    subst nextctx.
    assert (Hpn: ((W2N curp + 1) mod npn < npn)%nat) by (apply Nat.mod_upper_bound; lia).
    pose proof (sep_eq_mem _ _ _ _ Hmem Hsep) as HM2.
    assert (HM3: exists R', (array scalar32 (bits.of_Z 32 4) cbase ctxs' * R')%sep (getMem b')).
    { eexists. unfold KArrs in HM2. ecancel_assumption. }
    destruct HM3 as (R' & HM3).
    assert (Hload: forall k, (k <= 35)%nat ->
      exists z, Memory.load_Z (getMem b')
        (slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) (4 * Z.of_nat k)) 4 = Some z).
    { intros k Hk. apply (ctx_load cbase ctxs' ((W2N curp + 1) mod npn) k R' (getMem b')); [|exact HM3]. lia. }
    assert (Hz0: exists z, Memory.load_Z (getMem b')
        (slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) 0) 4 = Some z /\ SnipZ z).
    { eexists. split.
      - exact (ctx_load_v cbase ctxs' ((W2N curp + 1) mod npn) 0 R' (getMem b') ltac:(lia) HM3).
      - assert (Hq: nth (36 * ((W2N curp + 1) mod npn) + 0) ctxs' (bits.of_Z 32 0) = nth (36 * ((W2N curp + 1) mod npn)) ctxs (bits.of_Z 32 0)).
        { rewrite Nat.add_0_r. apply Hunch; [lia | | lia].
          rewrite Nat.mul_comm, Nat.mod_mul by lia. lia. }
        rewrite Hq. exact (HCfg _ Hpn). }
    rewrite Hpc' in Hnpc.
    refine (conj Hpc' (conj Hnpc (conj _ (conj _ (conj _ (conj (Hload 32%nat ltac:(lia)) (conj (Hload 2%nat ltac:(lia)) (conj Hz0 (conj _ _))))))))).
    - unfold LowerPipeline.arg_regs_contain in Hargs'.
      assert (Hall: reg_class.all reg_class.arg = [10; 11; 12; 13; 14; 15; 16; 17]) by (vm_compute; reflexivity).
      rewrite Hall in Hargs'. cbn [Datatypes.length firstn] in Hargs'.
      unfold getReg. rewrite (getmany1 _ _ _ Hargs'). reflexivity.
    - eapply program_CodeAt; [exact no_inv_exit|]. unfold RexecKx, RexecK in Hmem. ecancel_assumption.
    - refine (program_XAt exit_prog_a0 ret_addr _ _).
      eapply footpr.footpr_sep_subset_l. eapply footpr.footpr_sep_subset_r. eapply footpr.footpr_sep_subset_l.
      eapply footpr.footpr_sep_subset_r. exact Hsub.
    - intros r Hr.
      assert (Hr2: 0 <= r <= 31).
      { cbv [save_regs] in Hr. cbn in Hr. repeat (destruct Hr as [<-|Hr]; [lia|]). destruct Hr. }
      replace (4 * r) with (4 * Z.of_nat (Z.to_nat r)) by lia.
      exact (Hload (Z.to_nat r) ltac:(lia)).
    - unfold RexecKx, RexecK in Hmem, Hsub.
      refine (snips_of_sep _ _ _ ltac:(ecancel_assumption) _).
      eapply footpr.footpr_sep_subset_r. eapply footpr.footpr_sep_subset_r. eapply footpr.footpr_sep_subset_l.
      eapply footpr.footpr_sep_subset_r. exact Hsub.
  Unshelve. all: try reflexivity.
  Qed.

  Theorem tramp_kernel_exit :
    forall p_funcs stack_hi ret_addr,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) (mH : mem32) stack_lo (Rdata0 Rx : mem32 -> Prop) (b0 : RiscvMachine) (h1 : HW)
           (tramp_pc : word) (jal_imm : Z),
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
      getPc b0 = tramp_pc ->
      Utility.add (adv tramp_pc 9) (ZToReg jal_imm) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      Utility.remu (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 ->
      map.get (getRegs b0) RegisterNames.ra = Some ret_addr ->
      Zmod.unsigned ret_addr mod 4 = 0 ->
      Zmod.unsigned stack_hi mod 4 = 0 -> Zmod.unsigned stack_hi + 144 <= 2 ^ 32 ->
      LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH
        (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata0)
        (RexecKx tramp_pc jal_imm ret_addr Rx) b0 ->
      CtxCfg npn ctxs ->
      @hw_okM 32 h1 ->
      Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
      RT (mkMPrivMachine b0 (of_hw h1) Machine) PostU ->
      exists b1 : RiscvMachine,
        getPc b1 = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) /\
        RT (mkMPrivMachine b1 (of_hw (hclr h1)) Machine)
           (fun s => exists b', s = mkMPrivMachine b' (of_hw (hclr h1)) Machine /\
              KPostM p_funcs ret_addr stack_lo stack_hi (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata0)
                (RexecKx tramp_pc jal_imm ret_addr Rx) cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts
                npn nen capn R b' /\
              exists sf, ExitFinalA ret_addr
                (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) (hclr h1) b' sf /\
                RT sf PostU).
  Proof.
    intros p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R mH stack_lo Rdata0 Rx b0 h1 tramp_pc jal_imm HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
      Hpc0 Hjal Halr Halu Hra Hra4 Hca4 Hcr4 Hmok HCfg Hhw Hca Hcb Hrt.
    set (args := [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap]) in *.
    pose proof Hmok as Hmok_full.
    unfold LowerPipeline.machine_ok in Hmok.
    destruct Hmok as (Hmem & Hsub & Hal4 & Hnpc & Hinit & Hsp & Hvalid).
    (* le tremplin est en mémoire, exécutable, et ses arguments sont lisibles *)
    assert (Hcode_t: CodeAt (getMem b0) tramp_pc (tramp_prog jal_imm)).
    { eapply program_CodeAt; [apply no_inv_tramp|]. unfold RexecKx, RexecK in Hmem. ecancel_assumption. }
    assert (Hxa_t: XAt (getXAddrs b0) tramp_pc 10).
    { change 10%nat with (length (tramp_prog jal_imm)).
      refine (program_XAt (tramp_prog jal_imm) tramp_pc _ _).
      eapply footpr.footpr_sep_subset_l. eapply footpr.footpr_sep_subset_l. eapply footpr.footpr_sep_subset_r. exact Hsub. }
    assert (Hlds: forall p, In p tramp_loads -> exists z, Memory.load_Z (getMem b0) (slot stack_hi (snd p)) 4 = Some z).
    { intros p Hp. cbv [tramp_loads] in Hp. apply in_map_iff in Hp as [ i [ <- Hi ] ]. apply in_seq in Hi.
      cbn [snd]. eexists. eapply (args_load stack_hi args i); [cbn; lia|].
      unfold RdataK in Hmem. ecancel_assumption. }
    assert (Hsp2: getReg (getRegs b0) 2 = stack_hi).
    { assert (Hsp': map.get (getRegs b0) 2 = Some stack_hi) by exact Hsp. unfold getReg. rewrite Hsp'. reflexivity. }
    pose proof (tramp_correct (Hw := eq_refl) tramp_pc stack_hi (getRegs b0) (getMem b0) (getXAddrs b0) (getLog b0) h1 jal_imm
                  Hhw Hca4 Hcr4 Hsp2 Hlds Hcode_t Hxa_t ltac:(rewrite Hjal; exact Halr)) as TT.
    destruct TT as (regs1 & T & Hsp1 & Hval1 & Hoth1 & Hset1 & Hmapoth1).
    destruct b0 as [ m0 mc0 ].
    destruct (T _ PostU (fun s' H => H)
                (conj Hhw (ex_intro _ m0 (ex_intro _ mc0
                  (conj eq_refl (conj Hpc0 (conj (eq_trans Hnpc (f_equal (fun x => Zmod.add x (bits.of_Z 32 4)) Hpc0)) (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))))))
                Hrt) as (s1 & HQ & HR1).
    destruct HQ as (Hok1 & m1 & mc1 & -> & Hpc1 & Hnp1 & Hr1 & Hm1 & Hx1 & Hlg1).
    assert (Hpcb1: getPc (mkMetricRiscvMachine m1 mc1) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel))
      by (exact (eq_trans Hpc1 Hjal)).
    exists (mkMetricRiscvMachine m1 mc1). refine (conj Hpcb1 _).
    (* les huit arguments dans a0..a7 *)
    assert (Hargsmem: forall i, (i < 8)%nat ->
      Memory.load_Z (getMem (mkMetricRiscvMachine m0 mc0)) (slot stack_hi (4 * Z.of_nat i)) 4
      = Some (Zmod.unsigned (nth i args (bits.of_Z 32 0)))).
    { intros i Hi. eapply (args_load stack_hi args i); [cbn; lia|]. unfold RdataK in Hmem. ecancel_assumption. }
    assert (Hget: forall i, (i < 8)%nat -> map.get regs1 (10 + Z.of_nat i) = Some (nth i args (bits.of_Z 32 0))).
    { intros i Hi.
      rewrite (Hset1 (10 + Z.of_nat i) (Zmod.unsigned (nth i args (bits.of_Z 32 0))) i Hi eq_refl (Hargsmem i Hi)).
      f_equal. apply Zmod.unsigned_inj.
      rewrite (unsigned_int32ToReg (Hw := eq_refl)); [reflexivity|].
      pose proof (bits.unsigned_range (nth i args (bits.of_Z 32 0)) ltac:(lia)) as Hr. exact Hr. }
    assert (Hargs1: LowerPipeline.arg_regs_contain regs1 [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap]).
    { unfold LowerPipeline.arg_regs_contain.
      assert (Hall: reg_class.all reg_class.arg = [10; 11; 12; 13; 14; 15; 16; 17]) by (vm_compute; reflexivity).
      rewrite Hall. cbn [Datatypes.length firstn]. unfold map.getmany_of_list. cbn [List.map].
      assert (g0: map.get regs1 10 = Some cur) by exact (Hget 0%nat ltac:(lia)).
      assert (g1: map.get regs1 11 = Some cbase) by exact (Hget 1%nat ltac:(lia)).
      assert (g2: map.get regs1 12 = Some qbase) by exact (Hget 2%nat ltac:(lia)).
      assert (g3: map.get regs1 13 = Some tdom) by exact (Hget 3%nat ltac:(lia)).
      assert (g4: map.get regs1 14 = Some tsrc) by exact (Hget 4%nat ltac:(lia)).
      assert (g5: map.get regs1 15 = Some tdst) by exact (Hget 5%nat ltac:(lia)).
      assert (g6: map.get regs1 16 = Some ne) by exact (Hget 6%nat ltac:(lia)).
      assert (g7: map.get regs1 17 = Some cap) by exact (Hget 7%nat ltac:(lia)).
      rewrite g0, g1, g2, g3, g4, g5, g6, g7.
      reflexivity. }
    assert (Hra1: map.get regs1 RegisterNames.ra = Some ret_addr).
    { rewrite (Hmapoth1 RegisterNames.ra ltac:(left; vm_compute; reflexivity)). exact Hra. }
    assert (Hsp1': map.get regs1 RegisterNames.sp = Some stack_hi).
    { rewrite (Hmapoth1 RegisterNames.sp ltac:(left; vm_compute; reflexivity)). exact Hsp. }
    assert (Hinit1: regs_initialized.regs_initialized regs1).
    { intros r Hr.
      destruct (Z_lt_dec r 10) as [Hlt|Hge].
      - rewrite (Hmapoth1 r (or_introl Hlt)). exact (Hinit r Hr).
      - destruct (Z_lt_dec r 18) as [Hlt2|Hge2].
        + assert (Hi8: (Z.to_nat (r - 10) < 8)%nat) by lia.
          pose proof (Hget (Z.to_nat (r - 10)) Hi8) as G.
          replace (10 + Z.of_nat (Z.to_nat (r - 10))) with r in G by lia.
          eexists. exact G.
        + rewrite (Hmapoth1 r (or_intror (ltac:(lia) : 18 <= r))). exact (Hinit r Hr). }
    assert (Hmok1: LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH
                     (RdataK stack_hi args Rdata0) (RexecKx tramp_pc jal_imm ret_addr Rx) (mkMetricRiscvMachine m1 mc1)).
    { unfold LowerPipeline.machine_ok.
      replace (getMem (mkMetricRiscvMachine m1 mc1)) with (getMem (mkMetricRiscvMachine m0 mc0)) by (symmetry; exact Hm1).
      replace (getXAddrs (mkMetricRiscvMachine m1 mc1)) with (getXAddrs (mkMetricRiscvMachine m0 mc0)) by (symmetry; exact Hx1).
      refine (conj Hmem (conj Hsub (conj _ (conj _ (conj _ (conj _ _)))))).
      - rewrite Hpcb1. exact Halu.
      - change (getNextPc m1 = Zmod.add (getPc m1) (bits.of_Z 32 4)). rewrite Hnp1, Hpc1. reflexivity.
      - replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs1 by (symmetry; exact Hr1). exact Hinit1.
      - replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs1 by (symmetry; exact Hr1). exact Hsp1'.
      - destruct Hvalid as [V1 V2]. split.
        + replace (getMem (mkMetricRiscvMachine m1 mc1)) with (getMem (mkMetricRiscvMachine m0 mc0)) by (symmetry; exact Hm1). exact V1.
        + replace (getXAddrs (mkMetricRiscvMachine m1 mc1)) with (getXAddrs (mkMetricRiscvMachine m0 mc0)) by (symmetry; exact Hx1). exact V2. }
    assert (Hk: FlatToRiscvCommon.runsTo (mkMetricRiscvMachine m1 mc1)
                  (KPostM p_funcs ret_addr stack_lo stack_hi (RdataK stack_hi args Rdata0) (RexecKx tramp_pc jal_imm ret_addr Rx)
                     cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn R)).
    { refine (kernel_trap_compiled_nt p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs
                doms srcs dsts npn nen capn R mH stack_lo _ _ (mkMetricRiscvMachine m1 mc1)
                HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpcb1 _ Hra4 _ Hmok1).
      - replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs1 by (symmetry; exact Hr1). exact Hra1.
      - replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs1 by (symmetry; exact Hr1). exact Hargs1. }
    refine (kernel_then_exit_a0 (Hw := eq_refl) ret_addr
              (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) (hclr h1)
              (mkMetricRiscvMachine m1 mc1) _ (hw_okM_hclr (Hw := eq_refl) h1 Hhw) Hra4 _ _ Hk _ HR1).
    - pose proof (ctx_unsigned cbase npn ((W2N curp + 1) mod npn) ltac:(apply Nat.mod_upper_bound; lia) Hcb) as E.
      rewrite E. Z.div_mod_to_equations. lia.
    - pose proof (ctx_unsigned cbase npn ((W2N curp + 1) mod npn) ltac:(apply Nat.mod_upper_bound; lia) Hcb) as E.
      rewrite E. pose proof (Nat.mod_upper_bound (W2N curp + 1) npn ltac:(lia)) as Hlt. lia.
    - intros b' Hb'. exact (exit_ready_K p_funcs ret_addr stack_lo stack_hi Rdata0 args tramp_pc jal_imm Rx
                               cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn R b' Hnp Hl1 HCfg Hb').
  Unshelve. all: try reflexivity.
  Qed.
End Chain.
