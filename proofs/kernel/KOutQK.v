(** * [KSafeGWI2] : cycle du noyau livrant à la fois les faits fins de [NextWI] (KOutQS) et ceux de [CycPostI]/[IrqOffI]/[CsrKeepN]/[X2Fact] (KSafeGOI) (c2, point (4), étape (b2-iii)).
    Copie de [ksafeGOI_of_dom] dont la postcondition est la conjonction ; aucun lemme de conjonction n'existe (noyau non déterministe). *)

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
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys processor.KernelUIdle.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR processor.KernelPmpProc coqutil.Byte riscv.Utility.runsToNonDet.

Require Import processor.KernelPmpProc processor.KernelUSysR processor.KernelProg processor.KernelAnd.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KUConNodeP KOutP KOutQ KStepIF KGoodIB KHwInvI.

Require Import KLoopI KSafeGI KCfgInj KExitCsr KIrqCycle KGood2I KNodeInv KUserAl KNodeInvA KSafeGOI KStepIA KTrapG KChain6. 
Require Import KOutQW.
Require Import KOutQS.
Open Scope Z_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).

Section Gen.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapSite := (@site UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).

  Definition KSafeGWI2 (P : Params) : Prop :=
    forall p0 curp ctxs qs R m0 mc0 h0 sl lg t,
      (p0 < pr_npn P)%nat ->
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAllI (pr_npn P) p0 ctxs ->
      PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      TrapState h0 sl t -> TrapAny lg h0 t ->
      RT t (fun s => logOf s = lg /\ NextWI P p0 curp ctxs qs t s /\
                     CycPostI P p0 curp ctxs qs (RiscvMachine.getMem (getMachine (mpbase t))) s /\ IrqOffI s /\
                     CsrKeepN (of_hw h0) (mpcsrs s) /\ X2Fact (pr_cbase P) (pr_npn P) curp s).

  Section KSafeGWI2.
    Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

    Lemma ksafeGWI2_of_dom (P : Params) : Stat2 P ->
      (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
         (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
         Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                      (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                      (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                      (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
      KSafeGWI2 P.
    Proof.
      intros HS2 Hdomf p0 curp ctxs qs R m0 mc0 h0 sl lg t Hp0lt HD Hpmp Hctx HPC HTS HTA.
      pose proof HS2 as HS2c. pose proof HD as HD0.
      pose proof (proj1 HS2) as HS0.
      destruct HS2 as (HS & Hlo & HR00).
      destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
      cbv [Stat] in HS. cbv [Dyn] in HD.
      cbn [pr_npn pr_nen pr_capn pr_pf pr_slo pr_shi pr_cur pr_cbase pr_qbase pr_tdom pr_tsrc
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
      pose proof (ExitP_off (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                    curp h' b' sf HE) as HOff.
      (* les CSR de l arrivée du trap : ceux de [h0] après l entrée de trap *)
      destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht' & _).
      pose proof (f_equal mpcsrs (eq_trans (eq_sym Ht) Ht')) as Hcs.
      assert (Hp0 : h_pmpcfg0 h' = h_pmpcfg0 h0) by exact (f_equal r_pmpcfg0 Hcs).
      assert (Hp1 : h_pmpaddr0 h' = h_pmpaddr0 h0) by exact (f_equal r_pmpaddr0 Hcs).
      assert (Hp2 : h_pmpaddr1 h' = h_pmpaddr1 h0) by exact (f_equal r_pmpaddr1 Hcs).
      assert (Hp3 : h_pmpaddr2 h' = h_pmpaddr2 h0) by exact (f_equal r_pmpaddr2 Hcs).
      assert (Hp4 : h_pmpaddr3 h' = h_pmpaddr3 h0) by exact (f_equal r_pmpaddr3 Hcs).
      assert (Hbase : Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2)) by exact (f_equal r_mtvb Hcs).
      assert (Hmpp : h_mpp h' = 0) by exact (f_equal r_mpp Hcs).
      (* les informations du point d arrêt *)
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
      assert (Hsite' : TrapSite pcE (getRegs b_in)).
      { rewrite Hbin. change (TrapSite pcE (RiscvMachine.getRegs mach2)). rewrite Hr2. exact Hsite. }
      assert (Hhi' : UHi (getMem b_in)).
      { rewrite Hbin. change (UHi (RiscvMachine.getMem mach2)). rewrite Hm2. exact (conj Hram Hled0). }
      assert (Hmci : bitSlice (h_mcause h') 31 32 = 0) by exact (mci_of_trap _ _ _ _ _ _ Hcs2 Hc2).
      assert (HQ2' : forall x : word, lo <= Zmod.unsigned x -> map.get (getMem b_in) x <> None -> map.get mQ x <> None).
      { intros x Hx Hn. apply (HQ2 x); [|exact Hn].
        intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia. }
      assert (Hlogeq : logOf sf = lg).
      { destruct HE as (rr & hh & z1 & z2 & z3 & (_ & ms & mcs & -> & _ & _ & _ & _ & _ & HlS) & _).
        unfold logOf. cbn [mpbase getMachine]. rewrite HlS, HLk, Hbin. cbn [getMachine]. rewrite Hlg2. exact Hlg0. }
      (* le cadre [eq mQ] : mémoire d arrivée hors de l empreinte *)
      destruct (good_after_cycle_x (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                  curp ctxs qs R m0 mc0 h0 h' (RiscvMachine.getRegs (getMachine b_in)) (eq mQ) b' sf HS0 HD0 Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE)
        as (curp1 & ctxs1 & qs1 & m1 & mc1 & h21 & Hsf1 & HD1 & _).
      cbv [Dyn] in HD1.
      destruct HD1 as (Hl1' & Hl2' & _ & Hinv' & _ & _ & _ & _ & HF1 & _).
      destruct (good2_after_cycle_wI (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                  p0 curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf pcE Hp0lt HS2c HD0 Hpmp Hctx Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE
                  Hsc Hmepc Hsite' Hhi' Hmci HQ1 HQ2')
        as (curp' & ctxs' & qs' & R' & mf & mcf & h2 & (Hsf & HD' & Hpmp' & Hhi2 & Hnpc & Hust & HCI & HCA & Hpp' & _ & Habs) & Hcp & (Hlq & Hag)
            & Hctxs_k & Hpc & Hsave & Hcrun).
      assert (Em : m1 = mf).
      { pose proof (f_equal (fun s => getMachine (mpbase s)) (eq_trans (eq_sym Hsf1) Hsf)) as E2. exact E2. }
      subst m1.
      assert (Hfr : forall x, map.get mQ x <> None -> map.get (RiscvMachine.getMem mf) x = map.get mQ x).
      { intros x Hx. exact (sep_eq_get _ mQ _ x HF1 Hx). }
      assert (Hdomhi : forall x : word,
                (forall curp2 ctxs2 qs2, length ctxs2 = (36 * npn)%nat -> length qs2 = nen ->
                   (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = capn)%nat) ->
                   ~ footprint_overapprox (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                       cur cbase qbase tdom tsrc tdst curp2 ctxs2 qs2 doms srcs dsts npn capn) x) ->
                map.get (RiscvMachine.getMem mf) x <> None -> map.get (getMem b_in) x <> None).
      { intros x Hnf Hn.
        destruct (map.get mQ x) as [v|] eqn:Eq.
        - assert (Hq : map.get mQ x <> None) by (rewrite Eq; discriminate).
          rewrite <- (HQ1 x Hq). exact Hq.
        - destruct (sep_eq_dom _ mQ _ x HF1 Hn Eq) as (mp & v & HA & Hv).
          exfalso.
          assert (Hov : footprint_overapprox (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                          cur cbase qbase tdom tsrc tdst curp1 ctxs1 qs1 doms srcs dsts npn capn) x)
            by (exists mp, v; split; [exact HA | exact Hv]).
          exact (Hnf curp1 ctxs1 qs1 Hl1' Hl2' Hinv' Hov). }
      assert (HW0 : W0Same npn ctxs ctxs').
      { exact (ctxs_k_W0Same npn (W2N curp) (getRegs b_in) h' ctxs ctxs' Hcur Hl1 Hctxs_k). }
      (* le lien des CSR de départ et d'arrivée, et le x2 restauré par le stub de sortie *)
      assert (Hmtvm : bitSlice (h_mtvec h') 0 2 = bitSlice (h_mtvec h0) 0 2) by exact (f_equal r_mtvm Hcs).
      assert (Hmpie : h_mpie h' = h_mie h0) by exact (f_equal r_mpie Hcs).
      assert (Hmsip : h_msip h' = h_msip h0) by exact (f_equal r_msip Hcs).
      assert (Htw : h_tw h' = h_tw h0) by exact (f_equal r_tw Hcs).
      destruct HE as (rr & hh & z1 & z2 & z3 & (Hok1 & ms & mcs & Hsf2 & Hpc2 & Hnp2 & Hrr & Hmm & Hxx & Hll)
                      & Hl128 & Hl8 & Hl0 & Hcfg0 & Hhh & Hsp & Hregs & Hinit).
      assert (HCK : CsrKeepN (of_hw h0) (mpcsrs sf)).
      { rewrite Hsf2. cbn [mpcsrs]. rewrite Hhh.
        exact (exit_csr_keepN h0 h' _ _ _ Hmpp Hbase Hmtvm Hmpie Hmsip Htw (proj2 Hok0)). }
      assert (HX2 : X2Fact cbase npn curp sf).
      { exists z2. rewrite Hsf2. cbn [mpbase getMachine]. refine (conj _ _).
        - rewrite Hmm. exact Hl8.
        - rewrite Hrr. exact Hsp. }
      assert (Hslots : W2N curp <> p0 -> forall k, (k < 36)%nat -> nth (36 * p0 + k) ctxs' (bits.of_Z 32 0) = nth (36 * p0 + k) ctxs (bits.of_Z 32 0)).
      { intros Hnp0e k Hk.
        exact (slots_p0_same npn nen (W2N curp) p0 ctxs ctxs' (getRegs b_in) h' qs qs'
                 (fun p => W2N (nth p doms (bits.of_Z 32 0))) (fun e => W2N (nth e srcs (bits.of_Z 32 0)))
                 (fun e => W2N (nth e dsts (bits.of_Z 32 0))) capn k Hp0lt Hcur Hnp0e Hl1 Hk
                 (irq_of_entry (W2N curp) (getRegs b_in) h' ctxs ltac:(rewrite Hl1; lia) Hmci) Hctxs_k Hag). }
      assert (Hcyc : CycPostI (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                       p0 curp ctxs qs (RiscvMachine.getMem (getMachine b_in)) sf).
      { exists curp', ctxs', qs', R', mf, mcf, h2.
        refine (conj Hsf (conj HD' (conj Hpmp' (conj Hhi2 (conj Hnpc (conj Hust (conj HCI (conj HCA (conj Hpp' _))))))))).
        refine (conj Hslots (conj Habs (conj Hcp (conj Hpc (conj Hsave (conj _ (conj Hdomhi HW0))))))).
        intros x Hx Hn.
        pose proof (HQ2 x Hx Hn) as Hq.
        exact (eq_trans (Hfr x Hq) (HQ1 x Hq)). }
      assert (Hnext : NextWI (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                       p0 curp ctxs qs t sf).
      { rewrite Ht.
        exists b_in, h', curp', ctxs', qs', R', mf, mcf, h2.
        refine (conj eq_refl (conj (conj Hsf (conj HD' (conj Hpmp' (conj Hhi2 (conj Hnpc (conj Hust (conj HCI (conj HCA (conj Hpp' (conj Hslots Habs)))))))))) (conj Hcp (conj (conj Hlq Hag) (conj Hctxs_k (conj Hpc Hsave)))))). }
      rewrite Ht. rewrite Ht in Hnext. cbn [mpbase getMachine].
      exact (conj Hlogeq (conj Hnext (conj Hcyc (conj HOff (conj HCK HX2))))).
    Qed.
  End KSafeGWI2.
End Gen.

Theorem ksafeGWI2_img : KSafeGWI2 imgP.
Proof.
  refine (ksafeGWI2_of_dom imgP (stat2_img E_pcode_ex) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.

Print Assumptions ksafeGWI2_img.
