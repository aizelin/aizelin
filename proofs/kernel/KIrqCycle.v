(** * Interruptions, phase 2, lot L2 : le cycle du noyau après une interruption de [p] (bit 31 de [mcause] = 1).

    Même énoncé que [KChain8.good2_after_cycle_w], où [ctxs'] vaut [entry_ctxs] ([ctxs_k_irq]) : le slot 32 de [p] reçoit
    [mepc] (pc utilisateur non retiré, plus un point sain : [CtxAllI]) ; le processus suivant est un point sain s il
    diffère de [p]. *)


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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7 KTrapG.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelConf processor.KernelConf2 processor.KernelUserNI processor.KernelPhase processor.KernelUser.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Utility.runsToNonDet riscv.Spec.Machine riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.Interface.
Require Import KChain8 KUCon KUtCsr KUtRel KIrqTransport.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).
Require Import KGood2I.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import coqutil.Byte processor.KernelPmpProc.
Open Scope string_scope. Open Scope ilist_scope.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.
Ltac solve_len2 := first [ lia | (rewrite length_setn; solve_len2) ].

Section CycleI.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).

  Lemma bit31_big (z : Z) : bitSlice z 31 32 = 1 -> 2 ^ 31 <= z mod 2 ^ 32.
  Proof.
    intros H. rewrite riscv.Utility.BitSlice.bitSlice_alt in H by lia.
    change (2 ^ (32 - 31)) with 2 in H. change (2 ^ 31) with 2147483648 in *. change (2 ^ 32) with 4294967296.
    Z.div_mod_to_equations. lia.
  Qed.

  Lemma irq_of_entry_true p (regs : regsT) h ctxs :
    (36 * p + 35 <= length ctxs)%nat -> bitSlice (h_mcause h) 31 32 = 1 ->
    irq_of (entry_ctxs p regs h ctxs) p = true.
  Proof.
    intros Hl Hc. pose proof (length_saves_save_list p regs ctxs Hl) as Hl1.
    unfold irq_of, entry_ctxs.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_same by solve_len2.
    apply is_irq_large.
    pose proof (bit31_big _ Hc) as Hs.
    change (2 ^ 31 <= Zmod.unsigned (Zmod.of_Z (2 ^ 32) (h_mcause h))).
    rewrite Zmod.unsigned_of_Z. exact Hs.
  Qed.

  Lemma good2_after_cycle_irq (P : Params) curp ctxs qs R m0 mc0 h0 (h' : HW) (b_in b' : MetricRiscvMachine) mQ sf :
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAllI (pr_npn P) (W2N curp) ctxs ->
    h_mpp h' = 0 -> Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2) ->
    h_pmpcfg0 h' = h_pmpcfg0 h0 -> h_pmpaddr0 h' = h_pmpaddr0 h0 -> h_pmpaddr1 h' = h_pmpaddr1 h0 ->
    h_pmpaddr2 h' = h_pmpaddr2 h0 -> h_pmpaddr3 h' = h_pmpaddr3 h0 ->
    KPostP P curp ctxs qs (eq mQ) (getRegs b_in) h' b' -> ExitP P curp h' b' sf ->
    PcCfg (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) (ZToReg (h_mepc h')) ->
    ZToReg (Z.land (Zmod.unsigned (ZToReg (h_mepc h'))) (-4)) = ZToReg (h_mepc h') -> UHi (getMem b_in) ->
    bitSlice (h_mcause h') 31 32 = 1 ->
    (forall x, map.get mQ x <> None -> map.get mQ x = map.get (getMem b_in) x) ->
    (forall x : word, pr_lo P <= Zmod.unsigned x -> map.get (getMem b_in) x <> None -> map.get mQ x <> None) ->
    exists curp' ctxs' qs' R' m mc h2,
      (sf = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn P curp' ctxs' qs' R' m mc h2 /\
       PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
       RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
       (W2N curp' <> W2N curp -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)) /\
       CtxAllI (pr_npn P) (W2N curp) ctxs' /\ PmpPc (RiscvMachine.getPc m) h2 /\ AbsRun P (cs_of curp ctxs qs) (cs_of curp' ctxs' qs')) /\
      W2N curp' = ((W2N curp + 1) mod pr_npn P)%nat /\
      (length qs' = pr_nen P /\
       agree_abs (pr_npn P) (pr_nen P) (absOf ctxs' qs')
         (AbsKernel.step (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
            (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (pr_capn P)
            (absOf (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) qs)
            (decode_k (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) (W2N curp) (pr_nen P)))) /\
      ctxs' = entry_ctxs (W2N curp) (getRegs b_in) h' ctxs /\
      RiscvMachine.getPc m = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp' + 32) ctxs' (bits.of_Z 32 0))) (-4)) /\
      (forall r, In r save_regs -> getReg (RiscvMachine.getRegs m) r = nth (36 * W2N curp' + Z.to_nat r) ctxs' (bits.of_Z 32 0)) /\
      CRun (pr_npn P) (pr_nen P) (pr_capn P) (pr_doms P) (pr_srcs P) (pr_dsts P) (cs_of curp ctxs qs)
        (phase_acts (W2N curp) (getRegs b_in) h' ctxs (pr_nen P)) (cs_of curp' ctxs' qs').
  Proof.
    intros HS2 HD Hpmp Hctx Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE Hcfgm Halign Hhi Hmci HQ1 HQ2.
    destruct HS2 as (HS & Hlo & HR00).
    destruct (good_after_cycle_x P curp ctxs qs R m0 mc0 h0 h' (getRegs b_in) (eq mQ) b' sf HS HD Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE)
      as (curp' & ctxs' & qs' & m & mc & h2 & Hsf & HD' & Hq' & Habs & Htrap & Hpc & Hregs & Hnp & Hf0 & Hf1 & Hf2 & Hf3 & Hf4).
    pose proof HD' as HD'c.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbn [pr_lo pr_npn] in *.
    cbv [Stat] in HS. cbv [Dyn] in HD, HD'.
    destruct HS as (Hne & Hcap & Hnp0 & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    destruct HD' as (Hl1' & Hl2' & Hcur' & Hinv' & Hok0' & Hent' & Hmscr' & Hksp' & HF0' & Hsub0' & Hregs0' & Hvalid0' & Hwr' & HPD').
    set (p := W2N curp) in *.
    assert (Hlen_e : length (entry_ctxs p (getRegs b_in) h' ctxs) = (36 * npn)%nat).
    { rewrite length_entry_ctxs by (rewrite Hl1; lia). exact Hl1. }
    assert (Hirq : irq_of (entry_ctxs p (getRegs b_in) h' ctxs) p = true).
    { apply irq_of_entry_true; [rewrite Hl1; lia | exact Hmci]. }
    pose proof (ctxs_k_irq _ _ _ Hirq Htrap) as Hce.
    assert (Htl : length ctxs' = length (entry_ctxs p (getRegs b_in) h' ctxs)) by (rewrite Hce; reflexivity).
    assert (Hslot : forall q k, nth (36 * q + k) ctxs' (bits.of_Z 32 0) = nth (36 * q + k) (entry_ctxs p (getRegs b_in) h' ctxs) (bits.of_Z 32 0))
      by (intros q k; rewrite Hce; reflexivity).
    destruct Hctx as (HctxA & HctxB).
    assert (HC'A : forall q, (q < npn)%nat -> q <> p ->
      USt3 (nth (36 * q + 32) ctxs' (bits.of_Z 32 0)) (nth (36 * q + 1) ctxs' (bits.of_Z 32 0))
           (nth (36 * q + 8) ctxs' (bits.of_Z 32 0))).
    { intros q Hq Hqp.
      rewrite (Hslot q 32%nat), (Hslot q 1%nat), (Hslot q 8%nat).
      rewrite (nth_entry_other p q 32%nat _ _ ctxs ltac:(rewrite Hl1; lia) (not_eq_sym Hqp) ltac:(lia)).
      rewrite (nth_entry_other p q 1%nat _ _ ctxs ltac:(rewrite Hl1; lia) (not_eq_sym Hqp) ltac:(lia)).
      rewrite (nth_entry_other p q 8%nat _ _ ctxs ltac:(rewrite Hl1; lia) (not_eq_sym Hqp) ltac:(lia)).
      exact (HctxA q Hq Hqp). }
    assert (Hcfgq : forall q, (q < npn)%nat -> nth (36 * q) ctxs' (bits.of_Z 32 0) = nth (36 * q) ctxs (bits.of_Z 32 0)).
    { intros q Hq. pose proof (Hslot q 0%nat) as E.
      rewrite Nat.add_0_r in E. rewrite E.
      exact (nth_entry_ctxs_zero p (getRegs b_in) h' ctxs npn q Hcur Hq Hl1). }
    assert (HC'B : forall q, (q < npn)%nat -> PcCfg (nth (36 * q) ctxs' (bits.of_Z 32 0)) (nth (36 * q + 32) ctxs' (bits.of_Z 32 0))).
    { intros q Hq. rewrite (Hcfgq q Hq).
      destruct (Nat.eq_dec p q) as [Hpq|Hpq].
      - subst q. rewrite (Hslot p 32%nat), nth_entry_32 by (rewrite Hl1; lia). exact Hcfgm.
      - rewrite (Hslot q 32%nat).
        rewrite (nth_entry_other p q 32%nat _ _ ctxs ltac:(rewrite Hl1; lia) Hpq ltac:(lia)).
        exact (HctxB q Hq). }
    assert (HC' : CtxAllI npn p ctxs') by exact (conj HC'A HC'B).
    assert (Hal : ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp' + 32) ctxs' (bits.of_Z 32 0))) (-4)) = nth (36 * W2N curp' + 32) ctxs' (bits.of_Z 32 0)).
    { destruct (Nat.eq_dec (W2N curp') p) as [E|E].
      - rewrite E, (Hslot p 32%nat), nth_entry_32 by (rewrite Hl1; lia). exact Halign.
      - exact (USt3_align _ _ _ (HC'A (W2N curp') ltac:(lia) E)). }
    assert (Hlink2 : CRun npn nen capn doms srcs dsts (mkCS ctxs qs p) (phase_acts p (getRegs b_in) h' ctxs nen) (mkCS ctxs' qs' (W2N curp'))).
    { cbn [pr_nen pr_npn pr_doms pr_srcs pr_dsts pr_capn] in Habs.
      destruct Habs as (Hqn & Hag).
      assert (S1 : CStep npn nen capn doms srcs dsts (mkCS ctxs qs p)
                (AbsKernel.Act p (AbsKernel.Compute (fun _ => nth (36 * p + 11) (entry_ctxs p (getRegs b_in) h' ctxs) (bits.of_Z 32 0))))
                (mkCS (entry_ctxs p (getRegs b_in) h' ctxs) qs p)).
      { refine (CUser npn nen capn doms srcs dsts (mkCS ctxs qs p) (entry_ctxs p (getRegs b_in) h' ctxs) _ _).
        - cbn [cctxs]. rewrite Hlen_e, Hl1. reflexivity.
        - intros i Hi. cbn [cctxs ccur] in *. apply entry_outside; [rewrite Hl1; lia|exact Hi]. }
      assert (S2 : CStep npn nen capn doms srcs dsts (mkCS (entry_ctxs p (getRegs b_in) h' ctxs) qs p)
                (decode_k (entry_ctxs p (getRegs b_in) h' ctxs) p nen)
                (mkCS ctxs' qs' ((p + 1) mod npn))).
      { refine (KIso.CTrap npn nen capn doms srcs dsts (mkCS (entry_ctxs p (getRegs b_in) h' ctxs) qs p) ctxs' qs' _ _ _).
        - cbn [cctxs]. exact Htl.
        - cbn [cqs]. rewrite Hqn, Hl2. reflexivity.
        - cbn [cctxs cqs ccur]. exact Hag. }
      unfold phase_acts. eapply CRcons; [exact S1|]. eapply CRcons; [exact S2|]. rewrite Hq'. apply CRnil. }
    assert (Hlink : exists as_, CRun npn nen capn doms srcs dsts (mkCS ctxs qs p) as_ (mkCS ctxs' qs' (W2N curp'))) by (eexists; exact Hlink2).
    assert (Hkfk' : forall x : word, lo <= Zmod.unsigned x -> ~ footprint_overapprox (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                 cur cbase qbase tdom tsrc tdst curp' ctxs' qs' doms srcs dsts npn capn) x).
    { intros x Hx Hov. pose proof (Hklt curp' ctxs' qs' Hl1' Hl2' Hinv' x (or_introl Hov)). lia. }
    exists curp', ctxs', qs', (eq mQ), m, mc, h2.
    split; [|exact (conj Hq' (conj Habs (conj Hce (conj Hpc (conj Hregs Hlink2)))))].
    refine (conj Hsf (conj HD'c _)).
    pose proof (hi_transport _ mQ (getMem b_in) (getMem m) lo HF0' Hkfk' HQ1 HQ2) as Hht.
    destruct Hhi as (Hram & Hledn).
    assert (Hu' : W2N curp' <> p -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)).
    { intros Hne'. pose proof (HC'A (W2N curp') ltac:(lia) Hne') as Hu.
      rewrite Hpc, Hal.
      pose proof (Hregs 1 In_save_regs_1) as H1. pose proof (Hregs 8 In_save_regs_8) as H8.
      change (Z.to_nat 1) with 1%nat in H1. change (Z.to_nat 8) with 8%nat in H8.
      rewrite H1, H8. exact Hu. }
    assert (Hpcc : PmpPc (RiscvMachine.getPc m) h2).
    { pose proof (HC'B (W2N curp') ltac:(lia)) as Hb.
      rewrite Hpc, Hal.
      unfold PmpPc. rewrite Hf0. destruct Hb as (Hb2 & Hb0 & Hb1).
      refine (conj (fun Hlt => _) (conj (fun Hlt => _) (fun Hge => _))).
      - rewrite (Hb2 Hlt). reflexivity.
      - rewrite (Hb0 Hlt). reflexivity.
      - rewrite (Hb1 Hge). reflexivity. }
    refine (conj _ (conj _ (conj Hnp (conj Hu' (conj HC' (conj Hpcc Hlink)))))).
    - exact (PmpDyn_Any lo npn curp' ctxs' h2 Hcur' HPD').
    - split.
      + intros x Hx. refine (proj1 (Hht x _) (Hram x Hx)). lia.
      + refine (proj2 (Hht (pcZ 0x1001200c) _) Hledn).
        unfold pcZ. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia).
        pose proof (Hlo). lia.
  Qed.
End CycleI.
