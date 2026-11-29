(** * Interruptions, phase 2, lot L2 : la branche normale du cycle avec [CtxAllI].

    Copie de [KChain8.good2_after_cycle_w] où [CtxAll] est remplacé par [CtxAllI npn p0] : le processus interrompu [p0] garde
    son slot 32 (pc non retiré, pas un point sain) tant qu il n est pas repris.  Résultat : [CtxAllI] conservé ; [CtxAll] si
    le processus du cycle est [p0] lui-même ; point sain du pc seulement si le processus suivant n est pas [p0]. *)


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

Require Import KIrqCycle.

Section LoopI.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapSite := (@site UC).

  Lemma good2_after_cycle_wI (P : Params) (p0 : nat) curp ctxs qs R m0 mc0 h0 (h' : HW) (b_in b' : MetricRiscvMachine) mQ sf pcE :
    (p0 < pr_npn P)%nat ->
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAllI (pr_npn P) p0 ctxs ->
    h_mpp h' = 0 -> Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2) ->
    h_pmpcfg0 h' = h_pmpcfg0 h0 -> h_pmpaddr0 h' = h_pmpaddr0 h0 -> h_pmpaddr1 h' = h_pmpaddr1 h0 ->
    h_pmpaddr2 h' = h_pmpaddr2 h0 -> h_pmpaddr3 h' = h_pmpaddr3 h0 ->
    KPostP P curp ctxs qs (eq mQ) (getRegs b_in) h' b' -> ExitP P curp h' b' sf ->
    CfgOfPc pcE (h_pmpcfg0 h0) ->
    h_mepc h' = pcE -> TrapSite pcE (getRegs b_in) -> UHi (getMem b_in) ->
    bitSlice (h_mcause h') 31 32 = 0 ->
    (forall x, map.get mQ x <> None -> map.get mQ x = map.get (getMem b_in) x) ->
    (forall x : word, pr_lo P <= Zmod.unsigned x -> map.get (getMem b_in) x <> None -> map.get mQ x <> None) ->
    exists curp' ctxs' qs' R' m mc h2,
      (sf = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn P curp' ctxs' qs' R' m mc h2 /\
       PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
       RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
       (W2N curp' <> p0 -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)) /\
       CtxAllI (pr_npn P) p0 ctxs' /\ (W2N curp = p0 -> CtxAll (pr_npn P) ctxs') /\
       (W2N curp' <> p0 -> PmpPc (RiscvMachine.getPc m) h2) /\
       (W2N curp <> p0 -> nth (36 * p0 + 32) ctxs' (bits.of_Z 32 0) = nth (36 * p0 + 32) ctxs (bits.of_Z 32 0)) /\
       AbsRun P (cs_of curp ctxs qs) (cs_of curp' ctxs' qs')) /\
      W2N curp' = ((W2N curp + 1) mod pr_npn P)%nat /\
      (length qs' = pr_nen P /\
       agree_abs (pr_npn P) (pr_nen P) (absOf ctxs' qs')
         (AbsKernel.step (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
            (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (pr_capn P)
            (absOf (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) qs)
            (decode_k (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) (W2N curp) (pr_nen P)))) /\
      ctxs_k (W2N curp) (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) ctxs' /\
      RiscvMachine.getPc m = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp' + 32) ctxs' (bits.of_Z 32 0))) (-4)) /\
      (forall r, In r save_regs -> getReg (RiscvMachine.getRegs m) r = nth (36 * W2N curp' + Z.to_nat r) ctxs' (bits.of_Z 32 0)) /\
      CRun (pr_npn P) (pr_nen P) (pr_capn P) (pr_doms P) (pr_srcs P) (pr_dsts P) (cs_of curp ctxs qs)
        (phase_acts (W2N curp) (getRegs b_in) h' ctxs (pr_nen P)) (cs_of curp' ctxs' qs').
  Proof.
    intros Hp0lt HS2 HD Hpmp Hctx Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE Hsc Hmepc Hsite Hhi Hmci HQ1 HQ2.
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
    pose proof Htrap as Htrap0.
    destruct (ctxs_k_sync _ _ _ (irq_of_entry p (getRegs b_in) h' ctxs ltac:(rewrite Hl1; lia) Hmci) Htrap) as (Htl & Htu & Htpc).
    assert (Hslot : forall q k, (k < 36)%nat -> k <> 11%nat -> (q <> p \/ k <> 32%nat) -> (q < npn)%nat ->
              nth (36 * q + k) ctxs' (bits.of_Z 32 0) = nth (36 * q + k) (entry_ctxs p (getRegs b_in) h' ctxs) (bits.of_Z 32 0)).
    { intros q k Hk H11 Hqk Hq. apply Htu; [rewrite Hlen_e; lia| rewrite mod36 by exact Hk; exact H11 | intro E; destruct Hqk as [Hqk|Hqk]; lia]. }
    destruct Hctx as (HctxA & HctxB).
    assert (HC'A : forall q, (q < npn)%nat -> (q <> p0 \/ q = p) ->
      USt3 (nth (36 * q + 32) ctxs' (bits.of_Z 32 0)) (nth (36 * q + 1) ctxs' (bits.of_Z 32 0))
           (nth (36 * q + 8) ctxs' (bits.of_Z 32 0))).
    { intros q Hq Hq0.
      destruct (Nat.eq_dec p q) as [Hpq|Hpq].
      - subst q.
        rewrite (Hslot p 1%nat ltac:(lia) ltac:(lia) ltac:(right; lia) Hq).
        rewrite (Hslot p 8%nat ltac:(lia) ltac:(lia) ltac:(right; lia) Hq).
        rewrite Htpc, nth_entry_32 by (rewrite Hl1; lia).
        change (nth (36 * p + 1) _ _) with (nth (36 * p + Z.to_nat 1) (entry_ctxs p (getRegs b_in) h' ctxs) (bits.of_Z 32 0)).
        rewrite (nth_entry_saved p (getRegs b_in) h' ctxs 1) by (try exact In_save_regs_1; rewrite Hl1; lia).
        change (nth (36 * p + 8) _ _) with (nth (36 * p + Z.to_nat 8) (entry_ctxs p (getRegs b_in) h' ctxs) (bits.of_Z 32 0)).
        rewrite (nth_entry_saved p (getRegs b_in) h' ctxs 8) by (try exact In_save_regs_8; rewrite Hl1; lia).
        rewrite Hmepc. exact (trapsite_ctx pcE _ Hsite).
      - rewrite (Hslot q 32%nat ltac:(lia) ltac:(lia) ltac:(left; lia) Hq).
        rewrite (Hslot q 1%nat ltac:(lia) ltac:(lia) ltac:(right; lia) Hq).
        rewrite (Hslot q 8%nat ltac:(lia) ltac:(lia) ltac:(right; lia) Hq).
        rewrite (nth_entry_other p q 32%nat _ _ ctxs ltac:(rewrite Hl1; lia) Hpq ltac:(lia)).
        rewrite (nth_entry_other p q 1%nat _ _ ctxs ltac:(rewrite Hl1; lia) Hpq ltac:(lia)).
        rewrite (nth_entry_other p q 8%nat _ _ ctxs ltac:(rewrite Hl1; lia) Hpq ltac:(lia)).
        exact (HctxA q Hq (match Hq0 with or_introl H => H | or_intror E => False_ind _ (Hpq (eq_sym E)) end)). }
    assert (Hcfgq : forall q, (q < npn)%nat -> nth (36 * q) ctxs' (bits.of_Z 32 0) = nth (36 * q) ctxs (bits.of_Z 32 0)).
    { intros q Hq. pose proof (Hslot q 0%nat ltac:(lia) ltac:(lia) ltac:(right; lia) Hq) as E.
      rewrite Nat.add_0_r in E. rewrite E.
      exact (nth_entry_ctxs_zero p (getRegs b_in) h' ctxs npn q Hcur Hq Hl1). }
    assert (HC'B : forall q, (q < npn)%nat -> PcCfg (nth (36 * q) ctxs' (bits.of_Z 32 0)) (nth (36 * q + 32) ctxs' (bits.of_Z 32 0))).
    { intros q Hq. rewrite (Hcfgq q Hq).
      destruct (Nat.eq_dec p q) as [Hpq|Hpq].
      - subst q.
        rewrite Htpc, nth_entry_32 by (rewrite Hl1; lia).
        rewrite Hmepc.
        destruct HPD as (HPDc & _ & HPDl & _).
        refine (pccfg_site pcE (getRegs b_in) _ _ Hsite).
        destruct Hsc as (Hsc2 & Hsc0 & Hsc1).
        refine (conj (fun Hlt => _) (conj (fun Hlt => _) (fun Hge => _))).
        + exact (snip_of_cfg2 _ (HPDc _ Hcur) (eq_trans (eq_sym HPDl) (Hsc2 Hlt))).
        + exact (snip_of_cfg0 _ (HPDc _ Hcur) (eq_trans (eq_sym HPDl) (Hsc0 Hlt))).
        + exact (snip_of_cfg1 _ (HPDc _ Hcur) (eq_trans (eq_sym HPDl) (Hsc1 Hge))).
      - rewrite (Hslot q 32%nat ltac:(lia) ltac:(lia) ltac:(left; lia) Hq).
        rewrite (nth_entry_other p q 32%nat _ _ ctxs ltac:(rewrite Hl1; lia) Hpq ltac:(lia)).
        exact (HctxB q Hq). }
    assert (HCI : CtxAllI npn p0 ctxs') by exact (conj (fun q Hq Hne => HC'A q Hq (or_introl Hne)) HC'B).
    assert (HCA : p = p0 -> CtxAll npn ctxs').
    { intros Hpp. refine (conj (fun q Hq => HC'A q Hq _) HC'B).
      destruct (Nat.eq_dec q p0) as [E|E]; [right; congruence | left; exact E]. }
    assert (Hslot32 : p <> p0 -> nth (36 * p0 + 32) ctxs' (bits.of_Z 32 0) = nth (36 * p0 + 32) ctxs (bits.of_Z 32 0)).
    { intros Hnp0e.
      rewrite (Hslot p0 32%nat ltac:(lia) ltac:(lia) ltac:(left; lia) Hp0lt).
      exact (nth_entry_other p p0 32%nat _ _ ctxs ltac:(rewrite Hl1; lia) Hnp0e ltac:(lia)). }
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
    split; [|exact (conj Hq' (conj Habs (conj Htrap0 (conj Hpc (conj Hregs Hlink2)))))].
    refine (conj Hsf (conj HD'c _)).
    pose proof (hi_transport _ mQ (getMem b_in) (getMem m) lo HF0' Hkfk' HQ1 HQ2) as Hht.
    destruct Hhi as (Hram & Hledn).
    assert (Hu' : W2N curp' <> p0 -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)).
    { intros Hn0. pose proof (HC'A (W2N curp') ltac:(lia) (or_introl Hn0)) as Hu. (* l'état repris est un point sain *)
      rewrite Hpc.
      rewrite (USt3_align _ _ _ Hu).
      pose proof (Hregs 1 In_save_regs_1) as H1. pose proof (Hregs 8 In_save_regs_8) as H8.
      change (Z.to_nat 1) with 1%nat in H1. change (Z.to_nat 8) with 8%nat in H8.
      rewrite H1, H8. exact Hu. }
    assert (Hpcc : W2N curp' <> p0 -> PmpPc (RiscvMachine.getPc m) h2).
    { intros Hn0. pose proof (HC'B (W2N curp') ltac:(lia)) as Hb.
      pose proof (HC'A (W2N curp') ltac:(lia) (or_introl Hn0)) as Hu.
      rewrite Hpc, (USt3_align _ _ _ Hu).
      unfold PmpPc. rewrite Hf0. destruct Hb as (Hb2 & Hb0 & Hb1).
      refine (conj (fun Hlt => _) (conj (fun Hlt => _) (fun Hge => _))).
      - rewrite (Hb2 Hlt). reflexivity.
      - rewrite (Hb0 Hlt). reflexivity.
      - rewrite (Hb1 Hge). reflexivity. }
    refine (conj _ (conj _ (conj Hnp (conj Hu' (conj HCI (conj HCA (conj Hpcc (conj Hslot32 Hlink)))))))).
    - exact (PmpDyn_Any lo npn curp' ctxs' h2 Hcur' HPD').
    - split.
      + intros x Hx. refine (proj1 (Hht x _) (Hram x Hx)). lia.
      + refine (proj2 (Hht (pcZ 0x1001200c) _) Hledn).
        unfold pcZ. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia).
        pose proof (Hlo). lia.
  Qed.

End LoopI.
