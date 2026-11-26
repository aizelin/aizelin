(** * A5.2 : le lien abstrait de chaque phase, relié à l'exécution.

    [good2L_step] : comme [KChain9.good2_step], en gardant le lien avec l'exécution abstraite : depuis un état
    [Good2L P cs] (bon, et son état abstrait est atteint depuis [cs] par un [KIso.CRun]), toute exécution atteint une
    trap d'où toute exécution atteint de nouveau un état [Good2L P cs] (le même [cs] : les [CRun] se concatènent). *)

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

Require Import KUCon KUConImg.

Section Gen.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapSite := (@site UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).

Section AbsLink.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Lemma CRun_app npn nen capn doms srcs dsts s as1 t as2 u :
    CRun npn nen capn doms srcs dsts s as1 t -> CRun npn nen capn doms srcs dsts t as2 u ->
    CRun npn nen capn doms srcs dsts s (List.app as1 as2) u.
  Proof. intros H1 H2. induction H1 as [s | s a t as_ u' Hs Hr IH]; [exact H2 | exact (CRcons _ _ _ _ _ _ _ _ _ _ _ Hs (IH H2))]. Qed.

  Lemma AbsRun_trans P cs1 cs2 cs3 : AbsRun P cs1 cs2 -> AbsRun P cs2 cs3 -> AbsRun P cs1 cs3.
  Proof. intros (a1 & H1) (a2 & H2). exists (List.app a1 a2). exact (CRun_app _ _ _ _ _ _ _ _ _ _ _ H1 H2). Qed.

  Theorem good2L_step (P : Params) : Stat2 P -> KSafeG P ->
    forall cs s, Good2L P cs s -> UT s (fun t => t.(mpmode) = Machine /\ RT t (Good2L P cs)).
  Proof.
    intros HS2 HKS cs s Hg.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpcc & Habs).
    subst s.
    pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof HD as HD0. pose proof HS2 as HS2c.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & _).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu s0 _).
      refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    pose proof (UT_RM s0 _ HUT) as HUT'.
    unfold UT in HUT' |- *. eapply runsToNonDet.runsTo_weaken; [exact HUT'|].
    intros t ((HTA & (m & mc & HTS & HR)) & HRM).
    split; [exact (TrapAny_mode _ _ _ HTA)|].
    pose proof HTS as HTS0.
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & Hregs' & _ & _).
    assert (Hlow : forall x, Kset pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                     cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn x -> Low x).
    { intros x Hk. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x Hk). unfold Low. lia. }
    assert (HPC : PC (Kset_of (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                    curp ctxs qs) s0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User)).
    { refine (conj _ (conj eq_refl eq_refl)).
      destruct HR as (R1 & R2 & R3 & R4 & _).
      cbv [Kset_of]. cbn [mpbase getMachine].
      refine (conj R1 (conj _ (conj R3 (conj _ _)))).
      - intros x Hk. exact (R2 x (Hlow x Hk)).
      - intros x Hk Hin. exact (R4 x (Hlow x Hk) Hin).
      - intros r Hr. pose proof (HRM r Hr) as Hd. rewrite Ht in Hd. cbn [mpbase getMachine] in Hd, Hregs'.
        rewrite Hregs' in Hd. exact Hd. }
    eapply runsToNonDet.runsTo_weaken; [exact (HKS curp ctxs qs R m0 mc0 h0 _ _ t HD0 Hpmp Hctx HPC HTS0 HTA)|].
    intros s' ((c1 & c2 & c3 & c4 & c5 & c6 & c7 & c8 & c9 & c10 & c11 & c12 & c13 & c14 & c15 & Hab') & _).
    exists c1, c2, c3, c4, c5, c6, c7. refine (conj c8 (conj c9 (conj c10 (conj c11 (conj c12 (conj c13 (conj c14 (conj c15 _)))))))).
    exact (AbsRun_trans _ _ _ _ Habs Hab').
  Qed.

End AbsLink.

(** Du démarrage : le premier état utilisateur est bon et son état abstrait est celui de [DynBoot] (exécution
    abstraite vide). *)
Theorem boot_good2L (P : Params) (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
  pr_lo P = 0x4000 -> pr_entry P = ZToReg 0x100 -> ZToReg 0x840 = ctx_of (pr_cbase P) (W2N curp) ->
  @hw_okM 32 h -> DynBoot P curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) -> CtxAll (pr_npn P) ctxs ->
  Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) = 0x60 ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 -> Good2L P (cs_of curp ctxs qs) s0.
  Proof.
    intros Hlo Hentry Hctx Hok DB Hhi Hctxall Hc0 s0 Hs0.
    destruct Hs0 as (Hok1 & m & mc & Hs & Hpc & Hnp' & Hr & Hm & Hx & Hlg).
    destruct m as [r0 p0 n0 m0 x0 l0 t0].
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs] in Hpc, Hnp', Hr, Hm, Hx.
    subst r0 m0 x0.
    destruct (boot_first h) as (Hscr & Htt & _ & Hmode & _ & _).
    assert (Hmode' : decodePrivMode (h_mpp (hboot h)) = User) by exact Hmode.
    rewrite Hmode' in Hs.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbn [pr_lo pr_entry pr_cbase] in Hlo, Hentry, Hctx.
    cbv [DynBoot] in DB.
    destruct DB as (Hl1 & Hl2 & Hcur & Hinv & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0).
    exists curp, ctxs, qs, R, (RiscvMachine.mkRiscvMachine (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) p0 n0
                                 (RiscvMachine.getMem mb) (RiscvMachine.getXAddrs mb) l0 t0), mc, (hfirst h).
    split; [exact Hs|].
    refine (conj _ (conj _ (conj Hhi (conj _ (conj _ (conj Hctxall (conj _ _))))))).
    - cbv [Dyn].
      refine (conj Hl1 (conj Hl2 (conj Hcur (conj Hinv (conj (conj Hok1 (eq_refl : h_mprv (hfirst h) = 0)) (conj _ (conj _ (conj Hksp (conj HF0 (conj Hsub0
                (conj _ (conj Hvalid0 (conj _ _))))))))))))).
      + rewrite Hentry. exact (eq_sym Htt).
      + rewrite Hscr. exact Hctx.
      + exact (ri_exec_list boot_head _ _ Hregs0).
      + rewrite Hlo. exact (boot_first_pmp (width := 32) h).
      + refine (conj (CtxAll_CtxCfg _ _ Hctxall) (conj (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))) (conj _ _))).
        * rewrite Hc0. reflexivity.
        * rewrite Hlo. lia.
    - left. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
    - change (n0 = Zmod.add p0 (bits.of_Z 32 4)). rewrite Hpc, Hnp'. reflexivity.
    - cbn [RiscvMachine.getPc]. rewrite Hpc. exact (ust_init _ _).
    - unfold PmpPc. cbn [RiscvMachine.getPc]. rewrite Hpc. refine (conj (fun Hl => _) (conj (fun _ => _) (fun Hge => _))).
      + exfalso. vm_compute in Hl. discriminate Hl.
      + reflexivity.
      + exfalso. cbv in Hge. exact (Hge eq_refl).
    - exists []. apply CRnil.
  Qed.

End Gen.
