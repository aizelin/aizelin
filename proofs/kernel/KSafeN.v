(** * T14 lot 4 ter : [KSafeGWN] (engendré par scripts/mk-leafn.py à partir de KRTEmbedQ.v et KChain9.v).

    [leaf_safe_QN], [ksafeGWN_of_dom], [ksafeGWN_img] : jumeaux comptés de [leaf_safe_Q], [ksafeGW_of_dom], [ksafeGW_img],
    à l'interface [KCycleN.KernelExitQN_spec KB] près (le noyau compilé suivi de la sortie, lots 3a et 3c). *)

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
Require Import processor.KernelPmpProc.
Require Import KRTEmbed KRTEmbedQ.
Require Import KUCon KUConImg KChain9 KSafeImg KImageLayout KImageStat KImageBoot KImageEx.
Require Import processor.KernelUSysR KHwInv KHwOut KOut KLive KImageHex2 KBound KBoundSys KBoundDischarge KCycleN KRTEmbedQN2 KKernelCost processor.KernelHwSim.
Require Import processor.KernelMTN processor.KernelMT2N processor.KernelCount.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

Section LeafN.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapSite := (@site UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).

  Definition KSafeGWAN (P : Params) (b : nat) : Prop :=
    forall curp ctxs qs R m0 mc0 h0 sl lg t,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs ->
      PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      TrapState h0 sl t -> TrapAny lg h0 t -> runsToN RTstep b t (fun s => logOf s = lg /\ NextWA P curp ctxs qs t s).

  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

  Lemma leaf_safe_QN (KB : nat -> nat) (KE : KernelExitQN_spec KB) :
    forall p_funcs stack_hi,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) stack_lo (Rdata00 : mem32 -> Prop)
           (m0 : RiscvMachine.RiscvMachine) (mc0 : Platform.MetricLogging.MetricLog) (h0 : HW)
           (entry : word) (ie it : Z) (sl t : MPrivMachine) (Q : MPrivMachine -> Prop),
      ne = N2W nen -> cap = N2W capn ->
      (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> length qs = nen ->
      length doms = npn -> length srcs = nen -> length dsts = nen ->
      (W2N curp < npn)%nat ->
      (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) ->
      Z.of_nat (npn + nen + capn)%nat < 2 ^ 20 ->
      req_stack_size_kernel <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word ->
      Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word = 0 ->
      CtxCfg npn ctxs ->
      @hw_okM 32 h0 ->
      entry = trap_target h0 ->
      ZToReg (h_mscratch h0) = ctx_of cbase (W2N curp) ->
      nth (36 * W2N curp + 35) ctxs (bits.of_Z 32 0) = stack_hi ->
      Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
      (Zmod.unsigned (ctx_of cbase (W2N curp)) + 144 <= Zmod.unsigned entry \/
       Zmod.unsigned entry + 168 <= Zmod.unsigned (ctx_of cbase (W2N curp))) ->
      Utility.remu (tramp_of entry ie) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (tramp_of entry ie) mod 4 = 0 ->
      Utility.add (adv (tramp_of entry ie) 9) (ZToReg it) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      Utility.remu (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 ->
      Zmod.unsigned (ret_of entry) mod 4 = 0 ->
      Zmod.unsigned stack_hi mod 4 = 0 -> Zmod.unsigned stack_hi + 144 <= 2 ^ 32 ->
      (forall b, footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                  (RexE entry ie it)) b ->
         forall o, zone_p o -> forall i, (i < 4)%nat ->
           b <> Zmod.add (slot (ctx_of cbase (W2N curp)) o) (bits.of_Z 32 (Z.of_nat i))) ->
      Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
      (* l'état initial *)
      (Separation.sep (Fk p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
                         cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) R)
        (RiscvMachine.getMem m0) ->
      PropSet.subset (footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                       (RexE entry ie it)))
                     (PropSet.of_list (RiscvMachine.getXAddrs m0)) ->
      regs_initialized.regs_initialized (RiscvMachine.getRegs m0) ->
      ValidB m0 ->
      (* l'état de la feuille *)
      PC (Kset p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
            cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn)
         (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      TrapStateG h0 sl t -> PmpAny h0 ->
      (forall ctxs', length ctxs' = length ctxs -> forall m,
         (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel *
          LowerPipeline.mem_available stack_lo stack_hi *
          RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata00 *
          RexecKx (tramp_of entry ie) it (ret_of entry) (compiler.SeparationLogic.program RV32IM entry (entry_prog ie) * RuserCode)%sep *
          (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
            (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
            (KArrs cbase qbase tdom tsrc tdst capn ctxs' qs doms srcs dsts)))%sep m ->
         forall k, map.get m k <> None -> S_img k) ->
      (forall b_in h' mQ, t = mkMPrivMachine b_in (of_hw h') Machine ->
         (forall x, map.get mQ x <> None -> map.get mQ x = map.get (getMem b_in) x) ->
         (forall x, ~ footprint_overapprox (Fk p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
                         cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) x ->
                    map.get (getMem b_in) x <> None -> map.get mQ x <> None) ->
         forall b' sf, KPostM p_funcs (ret_of entry) stack_lo stack_hi (RdataK stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) Rdata00)
             (RexE entry ie it) cur cbase qbase tdom tsrc tdst curp (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) qs doms srcs dsts
             npn nen capn (eq mQ) b' ->
           getLog b' = getLog b_in ->
           ExitFinalA (ret_of entry) (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) (hclr (hs_mscratch h' 0)) b' sf ->
           Q sf) ->
      runsToN RTstep (42 + (10 + KB capn))%nat t Q.
  Proof.
    intros p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R stack_lo Rdata00 m0 mc0 h0 entry ie it sl t Q Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 HCfg
      Hok0 Hent Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hcodefar Hca Hcb
      HF0 Hsub0 Hregs0 Hvalid0 HPC HTS Hpmp0 HdomS HQl.
    destruct sl as [ [ml mcl] csl mdl ].
    pose proof HPC as HPC0.
    destruct HPC as (Hbc & Hcs & Hmd).
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & Hc & Hi & Ht & Hpc' & Hnpc' & Hregs' & Hmem' & Hxa' & _).
    cbn [mpbase getMachine] in Hregs', Hmem', Hxa', Ht.
    subst t.
    cbn [mpbase getMachine] in Hbc.
    pose proof Hbc as Hbc0.
    destruct Hbc as (Bd & Bk & Bx & Bkx & Br).
    (* le cadre séparant se transporte *)
    destruct (frame_transport _ R (RiscvMachine.getMem m0) (RiscvMachine.getMem ml) HF0
                (fun x Hx => Bk x (or_introl Hx))) as (mQ & HFR' & HQ1 & HQ2).
    unfold Fk in HFR'.
    pose proof (proj1 (sep_assoc _ _ _ _) HFR') as Hassoc.
    destruct (sep_to_eq _ _ _ Hassoc) as (mH' & HBR' & HAeq).
    set (h' := trap_hw_i h0 User (regToZ_unsigned (RiscvMachine.getPc ml)) cause info).
    assert (Hpcw: 0 <= regToZ_unsigned (RiscvMachine.getPc ml) < 2 ^ 32).
    { pose proof (bits.unsigned_range (RiscvMachine.getPc ml) ltac:(lia)) as R0. exact R0. }
    assert (Hhw': @hw_okM 32 h').
    { split; [exact (hw_ok_trap_i_userG (Hw := eq_refl) h0 _ cause info (proj1 Hok0) Hpcw Hc Hi) | exact (proj2 Hok0)]. }
    assert (Hvl: ValidB mach').
    { pose proof (ValidB_BC _ _ _ Hvalid0 Hbc0) as V. unfold ValidB in *. rewrite Hmem', Hxa'. exact V. }
    assert (Hmok': machine_ok_in p_funcs stack_lo stack_hi instrs_kernel mH'
                     (RdataK stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) Rdata00)
                     (RexE entry ie it) (mkMetricRiscvMachine mach' mc')).
    { unfold machine_ok_in.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - change ((Aker p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00 * eq mH')%sep
                  (RiscvMachine.getMem mach')).
        rewrite Hmem'. exact HAeq.
      - intros x Hx. change (In x (RiscvMachine.getXAddrs mach')). rewrite Hxa'.
        apply (Bkx x); [right; exact Hx | exact (Hsub0 x Hx)].
      - change (Zmod.unsigned (RiscvMachine.getPc mach') mod 4 = 0). rewrite Hpc', <- Hent. exact Hea.
      - change (RiscvMachine.getNextPc mach' = Zmod.add (RiscvMachine.getPc mach') (bits.of_Z 32 4)).
        rewrite Hnpc', Hpc'. reflexivity.
      - change (regs_initialized.regs_initialized (RiscvMachine.getRegs mach')). rewrite Hregs'.
        intros r Hr. destruct (Hregs0 r Hr) as (v & Hv). exact (Br r (ex_intro _ v Hv)).
      - exact Hvl. }
    assert (Hpmp' : PmpAny h') by exact (PmpAny_eq _ _ eq_refl eq_refl eq_refl eq_refl eq_refl Hpmp0).
    assert (Hmpp' : h_mpp h' = 0) by reflexivity.
    refine (trap_cycle_RT_QN KB KE p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts
             npn nen capn (eq mQ) mH' stack_lo Rdata00 (mkMetricRiscvMachine mach' mc') h' entry ie it Q
             HBR' Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
             (eq_trans Hpc' (eq_sym Hent)) Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
             Hmok' Hcodefar HCfg Hhw' Hpmp' Hmpp' Hca Hcb HdomS _).
    refine (HQl (mkMetricRiscvMachine mach' mc') h' mQ eq_refl _ _).
    - intros x Hx. rewrite (HQ1 x Hx). cbn [getMem getMachine]. rewrite Hmem'. reflexivity.
    - intros x Hn Hd. apply (HQ2 x Hn). rewrite <- Hmem'. exact Hd.
  Qed.

  Lemma ksafeGWAN_of_dom (KB : nat -> nat) (KE : KernelExitQN_spec KB) (P : Params) : Stat2 P ->
    (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
       (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
       Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                    (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                    (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                    (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
    KSafeGWAN P (42 + (10 + KB (pr_capn P)))%nat.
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
    refine (leaf_safe_QN KB KE pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
             R slo R00 m0 mc0 h0 entry ie it sl t _ Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 (proj1 HPD)
             Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
             (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (TrapState_G _ _ _ HTS) Hpmp
             (fun ctxs' Hl' m Hm k Hk => Hdomf curp ctxs' qs (eq_trans Hl' Hl1) Hl2 Hinv m Hm k Hk) _).
    intros b_in h' mQ Ht HQ1 HQ2 b' sf HK HLk HE.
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
    destruct HTS2 as (cause2 & info2 & mach2 & mc2 & _ & _ & _ & Hc2 & _ & Ht2 & _ & _ & Hr2 & Hm2 & Hx2 & Hlg2).
    cbn [mpbase getMachine] in Hr2, Hm2, Hx2, Ht2, Hlg2.
    pose proof (eq_trans (eq_sym Ht) Ht2) as Hbt.
    assert (Hbin : b_in = mkMetricRiscvMachine mach2 mc2) by exact (f_equal mpbase Hbt).
    pose proof (f_equal mpcsrs Hbt) as Hcs2.
    assert (Hmepc : h_mepc h' = pcE).
    { pose proof (f_equal r_mepc Hcs2) as E. cbn in E. rewrite E. cbv [trap_hw_i]. cbn [h_mepc].
      rewrite Hpcm. unfold pcZ.
      pose proof (site_range _ _ Hsite) as (Hs1 & Hs2 & Hs3); rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); exact Hs3. }
    destruct HUE as (_ & _ & _ & _ & _ & Hram & _ & _ & Hled0 & _ & _).
    split.
    { destruct HE as (rr & hh & z1 & z2 & z3 & (_ & ms & mcs & -> & _ & _ & _ & _ & _ & HlS) & _).
      unfold logOf. cbn [mpbase getMachine]. rewrite HlS, HLk, Hbin. cbn [getMachine]. rewrite Hlg2. exact Hlg0. }
    assert (G1 : TrapSite pcE (getRegs b_in)).
    { rewrite Hbin. change (TrapSite pcE (RiscvMachine.getRegs mach2)). rewrite Hr2. exact Hsite. }
    assert (G2 : UHi (getMem b_in)).
    { rewrite Hbin. change (UHi (RiscvMachine.getMem mach2)). rewrite Hm2. exact (conj Hram Hled0). }
    assert (G3 : forall x : word, lo <= Zmod.unsigned x -> map.get (getMem b_in) x <> None -> map.get mQ x <> None).
    { intros x Hx Hn.
      apply (HQ2 x); [|exact Hn].
      intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia. }
    destruct (good2_after_cycle_w _ curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf pcE HS2c HD0 Hpmp Hctx Hmpp Hbase
                Hp0 Hp1 Hp2 Hp3 Hp4 HK HE Hsc Hmepc G1 G2 (mci_of_trap _ _ _ _ _ _ Hcs2 Hc2) HQ1 G3)
      as (curp' & ctxs' & qs' & R' & mn & mcn & h2 & HG & Hrest).
    exists b_in, h', curp', ctxs', qs', R', mn, mcn, h2. exact (conj Ht (conj HG Hrest)).
  Qed.
End LeafN.

Theorem ksafeGWAN_img (KB : nat -> nat) (KE : KernelExitQN_spec KB) : KSafeGWAN imgP (42 + (10 + KB (pr_capn imgP)))%nat.
Proof.
  refine (ksafeGWAN_of_dom KB KE imgP (stat2_img E_pcode_ex) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.

Theorem ksafeGWN_img (KB : nat -> nat) (KE : KernelExitQN_spec KB) : KSafeGWN imgP (42 + (10 + KB (pr_capn imgP)))%nat.
Proof.
  intros curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp Hctx HPC HTS HTA.
  eapply runsToN_weaken; [exact (ksafeGWAN_img KB KE curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp Hctx HPC HTS HTA)|].
  intros s (Hl & HN). exact (conj Hl (nextwa_w _ _ _ _ _ _ HN)).
Qed.

(** Le noyau compilé (lot 3a) suivi de la sortie (lot 3c) : [kernel_exit_RT_QN]. *)
Definition KB_img : nat -> nat := fun capn => (Z.to_nat (KERNEL_COST_B capn) + 54)%nat.

Definition Bk_img : nat := (42 + (10 + KB_img (pr_capn imgP)))%nat.

Theorem ksafeGWN_img_final : KSafeGWN imgP Bk_img.
Proof. exact (ksafeGWN_img KB_img kernel_exit_RT_QN). Qed.

Local Open Scope nat_scope.

(** DÉPASSÉ par [output_char_steps_img] (en pas) et [output_char_cycles_simR] (en cycles) : le conjoint sur [ret] abstrait se
    lit comme une borne matérielle sans en être une.  Conservé pour mémoire.  L'énoncé final : plus d'hypothèse sur le cycle du noyau ; reste la propriété des 9 cycles (SymbiYosys) et le lien
    « un retrait du Verilog = un pas de la spécification ». *)
Theorem output_char_cycles_img (ret : nat -> Prop) :
  (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j) ->
  forall k s, GoodO k s ->
    runsToN XS (12 * (17 + Bk_img)) s (GoodO (S k)) /\
    forall c, exists d, Retire ret c (12 * (17 + Bk_img)) d /\ d <= c + 9 * (12 * (17 + Bk_img)).
Proof.
  intros Hgap k s Hg. exact (output_char_cycles_final Bk_img ret ksafeGWN_img_final Hgap k s Hg).
Qed.

(** L'énoncé « en pas », sans aucune hypothèse matérielle : un théorème sur la machine de spécification seule. *)
Theorem output_char_steps_img : forall k s, GoodO k s -> runsToN XS (12 * (17 + Bk_img)) s (GoodO (S k)).
Proof.
  intros k s Hg. exact (goodO_reach_cnt Bk_img (kernelbound_of_ksafe Hled_img Bk_img ksafeGWN_img_final) k s Hg).
Qed.

(** Le dernier maillon rendu explicite : si l'exécution matérielle se projette sur la spécification par cycles
    ([HwSim XS exec ret], lot 5.1) et fait un pas toutes les 9 cycles, un caractère de plus est écrit avant
    [c + 9 · 12 (17 + Bk_img)] cycles
    (sur l'image sans interruptions, compilé : 9 · 37 440 = 336 960 ; non compilé sur l'image actuelle). *)
Theorem output_char_cycles_sim (exec : nat -> MPrivMachine) (ret : nat -> bool) :
  HwSim XS exec ret ->
  (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j = true) ->
  forall k c, GoodO k (exec c) ->
    exists d, c <= d /\ d <= c + 9 * (12 * (17 + Bk_img)) /\ GoodO (S k) (exec d).
Proof.
  intros Hs Hgap k c Hg.
  exact (cycles_bound XS exec ret (GoodO (S k)) Hs Hgap _ c (output_char_steps_img k _ Hg)).
Qed.

(** Forme relationnelle (celle que fournit la correction de T-priv, [pkstep1_sound]) : [R c s] = « l'état de la
    spécification [s] représente le matériel au cycle [c] ». *)
Theorem output_char_cycles_simR (R : nat -> MPrivMachine -> Prop) (ret : nat -> bool) :
  HwSimR XS R ret ->
  (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j = true) ->
  forall k c s, R c s -> GoodO k s ->
    exists d s', c <= d /\ d <= c + 9 * (12 * (17 + Bk_img)) /\ R d s' /\ GoodO (S k) s'.
Proof.
  intros Hs Hgap k c s HR Hg.
  exact (cycles_bound_R XS R ret (GoodO (S k)) Hs Hgap _ c s HR (output_char_steps_img k _ Hg)).
Qed.

Eval vm_compute in Bk_img.
