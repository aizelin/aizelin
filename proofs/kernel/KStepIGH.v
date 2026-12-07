(** * Interruptions, phase 2, (c1) étape 3 (préliminaire) : [KSafeHO], le noyau compilé ne change rien au-dessus de [pr_lo].

    [KSafeHO P] : [KSafeGO] (bon état suivant, interruptions désarmées) avec en plus [KIsoMem.HighSame] depuis l'état
    d'arrivée du trap ; [ksafeHO_img] est [KIsoMem.ksafeH_img] avec [ExitP_off] (preuve recopiée de [ksafeH_of_dom]). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import Kernel KCompile KChain4 KChain6 KChain8 KChain9 KImageStat KImageEx KImageHex KImageHex2 KReset KFinalC KSafeImg
  KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive KUCon KUConImg KSafeO KStepIA.
Require Import processor.KernelEntry processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr
  processor.KernelUSys processor.KernelUSysR processor.KernelUT processor.KernelProt processor.KernelTrip processor.KernelUProd processor.KernelUCons processor.KernelProgs.
Require Import processor.KernelUserNI processor.KernelPmpSnip processor.KernelPmpProc.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Map.Interface.
Require Import KStepI KGood2I KSafeGOI KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB KNodeInv KUserAl KNodeInvA KXProg
  KCfgInj KFrameL4c KSiteExt KExitCsr KResumeB.

Require Import KStepIBn KSafeGI KIrqMem KIrqPhase KIrqPend KNodeInvL KMemU KXsProg KHwInvI KSafeImg KImageStat processor.KernelBoot KSafeO KStepI.
Require Import processor.KernelMT processor.KernelBootRT KStepIB KStepIC KSiteExtImg KHwInv KStepIBn KStepID KChain10 KIso KEnd KChain7 KReset KFinalC KImageBoot KStepIE KChain2 KImageLayout KLayout KExist KImageMem KImageWords KFinal KRTEmbedQ KHwMem KHwInv processor.KamiRiscv processor.KamiPrivEnd processor.Consistency Kami.Syntax Kami.Semantics KChain5 KConf KLink KChain KStore KDom KTrapG processor.KernelSaves processor.KernelXLe.
Require Import processor.KernelXLe.

Require Import KChain8 KLayout KExist KImageMem KImageLayout KImageBoot KRTEmbed KRTEmbedQ KSafeImg KChain7 KLink KEnd KChain.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KStepIF KIsoMem KMemHi KHiNone KFrameL4 KSafeO KSafeGI KSafeGOI KNodeInvL KStepIAA KUserPC KIrqPhase KStepID.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).


Section GenG.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapSite := (@site UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).
  Local Notation mem32 := (@Interface.map.rep (bits 32) Init.Byte.byte KCompile.mem32).

  (** [KSafeGO] avec en plus [HighSame] (le noyau ne change rien au-dessus de [pr_lo]). *)
  Definition KSafeHO (P : Params) : Prop :=
    forall curp ctxs qs R m0 mc0 h0 sl lg t,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs ->
      PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      TrapState h0 sl t -> TrapAny lg h0 t ->
      RT t (fun s => Good2L P (cs_of curp ctxs qs) s /\ IrqOffI s /\ HighSame P t s).

Section KSafeHO.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

  Lemma ksafeHO_of_dom (P : Params) : Stat2 P ->
    (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
       (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
       Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                    (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                    (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                    (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
    KSafeHO P.
  Proof.
    intros HS2 Hdomf curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp Hctx HPC HTS HTA.
    pose proof HS2 as HS2c. pose proof HD as HD0.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_npn pr_nen pr_capn pr_pf pr_slo pr_shi pr_cur pr_cbase pr_qbase pr_tdom pr_tsrc
      pr_tdst pr_ne pr_cap pr_doms pr_srcs pr_dsts pr_R00 pr_entry pr_ie pr_it] in Hdomf.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    pose proof HPC as HPC0.
    cbv [Kset_of] in HPC.
    refine (leaf_safe_Q pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
             R slo R00 m0 mc0 h0 entry ie it sl t _ Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 (proj1 HPD)
             Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
             (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (TrapState_G _ _ _ HTS) Hpmp
             (fun ctxs' Hl' m Hm k Hk => Hdomf curp ctxs' qs (eq_trans Hl' Hl1) Hl2 Hinv m Hm k Hk) _).
    intros b_in h' mQ Ht HQ1 HQ2 b' sf HK HLk HE.
    pose proof (ExitP_off (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo) curp h' b' sf HE) as HOff.
    (* les CSR de l'arrivée du trap : ceux de [h0] après l'entrée de trap *)
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht' & _).
    pose proof (f_equal mpcsrs (eq_trans (eq_sym Ht) Ht')) as Hcs.
    assert (Hp0 : h_pmpcfg0 h' = h_pmpcfg0 h0) by exact (f_equal r_pmpcfg0 Hcs).
    assert (Hp1 : h_pmpaddr0 h' = h_pmpaddr0 h0) by exact (f_equal r_pmpaddr0 Hcs).
    assert (Hp2 : h_pmpaddr1 h' = h_pmpaddr1 h0) by exact (f_equal r_pmpaddr1 Hcs).
    assert (Hp3 : h_pmpaddr2 h' = h_pmpaddr2 h0) by exact (f_equal r_pmpaddr2 Hcs).
    assert (Hp4 : h_pmpaddr3 h' = h_pmpaddr3 h0) by exact (f_equal r_pmpaddr3 Hcs).
    assert (Hbase : Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2)) by exact (f_equal r_mtvb Hcs).
    assert (Hmpp : h_mpp h' = 0) by exact (f_equal r_mpp Hcs).
    (* les informations du point d'arrêt *)
    destruct HTA as (m & mc & HTS2 & pcE & Hpcm & Hsite & Hsc & HUE & Hlg0).
    destruct HTS2 as (cause2 & info2 & mach2 & mc2 & _ & _ & _ & Hc2 & _ & Ht2 & _ & _ & Hr2 & Hm2 & Hx2 & _).
    cbn [mpbase getMachine] in Hr2, Hm2, Hx2, Ht2.
    pose proof (eq_trans (eq_sym Ht) Ht2) as Hbt.
    assert (Hbin : b_in = mkMetricRiscvMachine mach2 mc2) by exact (f_equal mpbase Hbt).
    pose proof (f_equal mpcsrs Hbt) as Hcs2.
    assert (Hmepc : h_mepc h' = pcE).
    { pose proof (f_equal r_mepc Hcs2) as E. cbn in E. rewrite E. cbv [trap_hw_i]. cbn [h_mepc].
      rewrite Hpcm. unfold pcZ.
      pose proof (site_range _ _ Hsite) as (Hs1 & Hs2 & Hs3); rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); exact Hs3. }
    destruct HUE as (_ & _ & _ & _ & _ & Hram & _ & _ & Hled0 & _ & _).
    refine (conj _ (conj HOff _)).
    2: {
      intros x Hx.
      destruct (good_after_cycle_x _ curp ctxs qs R m0 mc0 h0 h' (getRegs b_in) (eq mQ) b' sf (proj1 HS2c) HD0 Hmpp Hbase
                  Hp0 Hp1 Hp2 Hp3 Hp4 HK HE) as (curp' & ctxs' & qs' & mf & mcf & h2 & Hsf & HDf & _).
      rewrite Hsf, Ht. cbn [mpbase getMachine].
      rewrite (high_of_dyn _ curp' ctxs' qs' mQ mf mcf h2 (proj1 HS2c) HDf x Hx).
      assert (Hc : map.get mQ x <> None \/ map.get mQ x = None)
        by (destruct (map.get mQ x); [left; discriminate | right; reflexivity]).
      destruct Hc as [Hc | Hc]; [exact (HQ1 x Hc) |].
      rewrite Hc. symmetry.
      destruct (map.get (RiscvMachine.getMem (getMachine b_in)) x) eqn:E2; [|reflexivity].
      exfalso. refine (HQ2 x _ _ Hc).
      - intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia.
      - rewrite E2. discriminate. }
    refine (good2_after_cycle _ curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf pcE HS2c HD0 Hpmp Hctx Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE
              Hsc Hmepc _ _ _ HQ1 _).
    - rewrite Hbin. change (TrapSite pcE (RiscvMachine.getRegs mach2)). rewrite Hr2. exact Hsite.
    - rewrite Hbin. change (UHi (RiscvMachine.getMem mach2)). rewrite Hm2. exact (conj Hram Hled0).
    - exact (mci_of_trap _ _ _ _ _ _ Hcs2 Hc2).
    - intros x Hx Hn.
      apply (HQ2 x); [|exact Hn].
      intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia.
  Qed.
End KSafeHO.

End GenG.

Theorem ksafeHO_img : KSafeHO imgP.
Proof.
  refine (ksafeHO_of_dom imgP (stat2_img E_pcode_ex) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.
