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
Require Import KSiteExt KCfgInj KUserPC.
Require Import KImageHex KImageHex2 KReset KFinalC KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KStepIB KStepIC KSiteExtImg KIrqMem KIrqPend KMemU KNodeInvL KResumeB KFrameL4c KStepID KStepIBn KStepIF KStepIG KIsoMem KMemHi KHiNone KFrameL4 KSafeO KSafeGI KSafeGOI KGoodIB KNodeInv KNodeInvA KUserAl KXProg KStepIGH KLogU KXsProg KTrapG KStepI KStepIA KGood2I KLoopI KHwInvI KHwMem KHwMie KIrqPhase KIrqDrive.
Require Import processor.KernelUnch processor.KernelUserNI processor.KernelPmpSnip.
Require Import KOutQW.
Require Import KOutQS KOutQT KOutQI KOutQI2 KOutQI3 KOutQK.
Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Require Import KUConProl KUConProlQI KOutQJ KOutQN KHwOutD KOutQD KOutQL.
Open Scope Z_scope. Close Scope ilist_scope. Close Scope string_scope.
Local Notation word := (bits 32).
Require Import KOutQD2 KOutQD3 KOutQO KHwOutQ KOutQD7.
Require Import KOutQD6.
Require Import KChain10 KOutQM KOutQD4 KOutQD5 KOutQD8 KOutQD9.
Require Import KOutQD9a KOutQD9b.
Require Import KOutQD9a KOutQD9b KOutQD9c KOutQD9e KOutQD9d KOutQD10.

Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Local Notation M := (free action result).

(** Copie de [KOutQN.KSafeGIW]/[ksafeGIW_img] avec [CtxAllI] (au lieu de [CtxAll]) : la preuve n'emploie que [CtxAllI]. *)
Section GenW0.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).

  Definition KSafeGIW0 (P : Params) : Prop :=
    forall curp ctxs qs R m0 mc0 h0 sl,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAllI (pr_npn P) (W2N curp) ctxs -> UHi (RiscvMachine.getMem m0) ->
      PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      AlPc sl -> PmpPc (RiscvMachine.getPc (getMachine (mpbase sl))) h0 ->
      RT (irq_entry sl) (IrqPostGW P curp ctxs qs sl).

  Section KSafeGIW0.
    Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

    Lemma ksafeGIW_of_dom0 (P : Params) : Stat2 P ->
      (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
         (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
         Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                      (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                      (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                      (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
      KSafeGIW0 P.
    Proof.
      intros HS2 Hdomf curp ctxs qs R m0 mc0 h0 sl HD Hpmp Hctx Hhi HPC Hal Hpp.
      pose proof HS2 as HS2c. pose proof HD as HD0. pose proof HPC as HPCk.
      pose proof (proj1 HS2) as HS0.
      destruct HS2 as (HS & Hlo & HR00).
      destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
      cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_npn pr_nen pr_capn pr_pf pr_slo pr_shi pr_cur pr_cbase pr_qbase pr_tdom pr_tsrc
        pr_tdst pr_ne pr_cap pr_doms pr_srcs pr_dsts pr_R00 pr_entry pr_ie pr_it] in Hdomf.
      destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                      & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
      destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
      cbv [Kset_of] in HPC.
      destruct sl as [ [ml mcl] csl mdl ].
      pose proof HPC as HPC0. destruct HPC0 as (_ & Hcs & Hmd). cbn [mpcsrs mpmode] in Hcs, Hmd. subst csl mdl.
      cbn [mpbase getMachine] in Hal, Hpp.
      assert (Hal' : Zmod.unsigned (RiscvMachine.getPc ml) mod 4 = 0) by exact Hal.
      refine (leaf_safe_Q pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
               R slo R00 m0 mc0 h0 entry ie it _ _ _ Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 (proj1 HPD)
               Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
               (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (TrapStateG_irq (Hw := eq_refl) h0 ml mcl (proj1 Hok0)) Hpmp
               (fun ctxs' Hl' m Hm k Hk => Hdomf curp ctxs' qs (eq_trans Hl' Hl1) Hl2 Hinv m Hm k Hk) _).
      intros b_in h' mQ Ht HQ1 HQ2 b' sf HK HLk HE.
      pose proof (ExitP_off (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                    curp h' b' sf HE) as HOff.
      (* les CSR et la machine d arrivée de l interruption *)
      pose proof (f_equal mpcsrs Ht) as E0.
      cbv [irq_entry] in E0. cbn [mpcsrs mpbase getMachine getMetrics mpmode RiscvMachine.getPc] in E0.
      rewrite irq_final_hw in E0.
      pose proof (eq_sym E0) as E'.
      assert (Hp0 : h_pmpcfg0 h' = h_pmpcfg0 h0) by exact (f_equal r_pmpcfg0 E').
      assert (Hp1 : h_pmpaddr0 h' = h_pmpaddr0 h0) by exact (f_equal r_pmpaddr0 E').
      assert (Hp2 : h_pmpaddr1 h' = h_pmpaddr1 h0) by exact (f_equal r_pmpaddr1 E').
      assert (Hp3 : h_pmpaddr2 h' = h_pmpaddr2 h0) by exact (f_equal r_pmpaddr2 E').
      assert (Hp4 : h_pmpaddr3 h' = h_pmpaddr3 h0) by exact (f_equal r_pmpaddr3 E').
      assert (Hbase : Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2)) by exact (f_equal r_mtvb E').
      assert (Hmpp : h_mpp h' = 0) by exact (f_equal r_mpp E').
      assert (Hme0 : h_mepc h' = Z.land (regToZ_unsigned (RiscvMachine.getPc ml)) (-4)) by exact (f_equal r_mepc E').
      assert (Hme : h_mepc h' = Zmod.unsigned (RiscvMachine.getPc ml)).
      { rewrite Hme0, regToZ_unsigned_eq. exact (KNodeInvA.land_m4 _ Hal'). }
      assert (Hbin0 : exists mcx, b_in = mkMetricRiscvMachine (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg (r_mtvb (of_hw h0) * 4)) ml)) mcx).
      { pose proof (f_equal mpbase Ht) as E1. cbv [irq_entry] in E1. cbn [mpbase] in E1. eexists. exact (eq_sym E1). }
      destruct Hbin0 as (mcx & Hbin).
      assert (Hmem_in : RiscvMachine.getMem (getMachine b_in) = RiscvMachine.getMem ml) by (destruct ml; rewrite Hbin; reflexivity).
      assert (Hregs_in : RiscvMachine.getRegs (getMachine b_in) = RiscvMachine.getRegs ml) by (destruct ml; rewrite Hbin; reflexivity).
      assert (Hlog_in : RiscvMachine.getLog (getMachine b_in) = RiscvMachine.getLog ml) by (destruct ml; rewrite Hbin; reflexivity).
      assert (Hhi_in : UHi (RiscvMachine.getMem (getMachine b_in))).
      { rewrite Hmem_in. exact (UHi_PC _ _ _ HPCk Hhi). }
      assert (Hcfgm : PcCfg (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) (ZToReg (h_mepc h'))).
      { rewrite Hme, ZToReg_unsigned_id.
        exact (PmpPc_PcCfg npn ctxs (W2N curp) h0 _ (proj1 HPD) Hcur (proj1 (proj2 (proj2 HPD))) Hpp). }
      assert (Halign : ZToReg (Z.land (Zmod.unsigned (ZToReg (h_mepc h'))) (-4)) = ZToReg (h_mepc h')).
      { rewrite Hme, ZToReg_unsigned_id, (KNodeInvA.land_m4 _ Hal'). exact (ZToReg_unsigned_id _). }
      assert (Hmci : bitSlice (h_mcause h') 31 32 = 1).
      { pose proof (f_equal r_mci E') as E1. cbv [of_hw r_mci] in E1. change (32 - 1) with 31 in E1.
        rewrite E1. cbv [trap_hw_i]. cbn [h_mcause]. exact (bit31_irq _). }
      assert (HQ2' : forall x : word, lo <= Zmod.unsigned x -> map.get (RiscvMachine.getMem (getMachine b_in)) x <> None -> map.get mQ x <> None).
      { intros x Hx Hn. apply (HQ2 x); [|exact Hn].
        intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia. }
      (* le cadre [eq mQ] : mémoire de l arrivée hors de l empreinte *)
      destruct (good_after_cycle_x (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                  curp ctxs qs R m0 mc0 h0 h' (RiscvMachine.getRegs (getMachine b_in)) (eq mQ) b' sf HS0 HD0 Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE)
        as (curp1 & ctxs1 & qs1 & m1 & mc1 & h21 & Hsf1 & HD1 & _).
      cbv [Dyn] in HD1.
      destruct HD1 as (Hl1' & Hl2' & _ & Hinv' & _ & _ & _ & _ & HF1 & _).
      destruct (good2_after_cycle_irq (UC := UC) (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                  curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf HS2c HD0 Hpmp Hctx Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE
                  Hcfgm Halign Hhi_in Hmci HQ1 HQ2')
        as (curp' & ctxs' & qs' & R' & m & mc & h2 & (Hsf & HD' & Hpmp' & Hhi2 & Hnpc & Hust & HCI & Hpp' & Habs) & Hcp & (Hlq & Hag)
            & Hctxs' & Hpc & Hsave & Hcrun).
      assert (Em : m1 = m).
      { pose proof (f_equal (fun s => getMachine (mpbase s)) (eq_trans (eq_sym Hsf1) Hsf)) as E2. exact E2. }
      subst m1.
      assert (Hfr : forall x, map.get mQ x <> None -> map.get (RiscvMachine.getMem m) x = map.get mQ x).
      { intros x Hx. exact (sep_eq_get _ mQ _ x HF1 Hx). }
      assert (Hlogsf : RiscvMachine.getLog m = RiscvMachine.getLog ml).
      { pose proof HE as HE2.
        destruct HE2 as (rr & hh & z1 & z2 & z3 & (_ & ms & mcs & Hsfe & _ & _ & _ & _ & _ & HlS) & _).
        pose proof (f_equal (fun s => RiscvMachine.getLog (getMachine (mpbase s))) (eq_trans (eq_sym Hsf) Hsfe)) as E3.
        cbn in E3. rewrite E3. rewrite HlS, HLk. exact Hlog_in. }
      assert (Hdomhi : forall x : word,
                (forall curp2 ctxs2 qs2, length ctxs2 = (36 * npn)%nat -> length qs2 = nen ->
                   (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = capn)%nat) ->
                   ~ footprint_overapprox (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                       cur cbase qbase tdom tsrc tdst curp2 ctxs2 qs2 doms srcs dsts npn capn) x) ->
                map.get (RiscvMachine.getMem m) x <> None -> map.get (RiscvMachine.getMem ml) x <> None).
      { intros x Hnf Hn.
        destruct (map.get mQ x) as [v|] eqn:Eq.
        - assert (Hq : map.get mQ x <> None) by (rewrite Eq; discriminate).
          rewrite <- Hmem_in, <- (HQ1 x Hq). exact Hq.
        - destruct (sep_eq_dom _ mQ _ x HF1 Hn Eq) as (mp & v & HA & Hv).
          exfalso.
          assert (Hov : footprint_overapprox (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                          cur cbase qbase tdom tsrc tdst curp1 ctxs1 qs1 doms srcs dsts npn capn) x)
            by (exists mp, v; split; [exact HA | exact Hv]).
          exact (Hnf curp1 ctxs1 qs1 Hl1' Hl2' Hinv' Hov). }
      (* les mots 0 des contextes sont conservés par l entrée de trap *)
      assert (HW0 : W0Same npn ctxs ctxs').
      { rewrite Hctxs'. exact (entry_W0Same npn (W2N curp) (RiscvMachine.getRegs (getMachine b_in)) h' ctxs Hcur Hl1). }
      (* le lien des CSR de départ [h0] et d arrivée : l entrée d interruption donne les champs de [h0] *)
      assert (Hmtvm : bitSlice (h_mtvec h') 0 2 = bitSlice (h_mtvec h0) 0 2) by exact (f_equal r_mtvm E').
      assert (Hmpie : h_mpie h' = h_mie h0) by exact (f_equal r_mpie E').
      assert (Hmsip : h_msip h' = h_msip h0) by exact (f_equal r_msip E').
      assert (Htw : h_tw h' = h_tw h0) by exact (f_equal r_tw E').
      assert (HCK : CsrKeepN (of_hw h0) (mpcsrs sf)).
      { pose proof HE as HE3.
        destruct HE3 as (rr & hh & z1 & z2 & z3 & (Hok1 & ms & mcs & Hsf2 & _) & _ & _ & _ & _ & Hhh & _).
        rewrite Hsf2. cbn [mpcsrs]. rewrite Hhh.
        exact (exit_csr_keepN h0 h' _ _ _ Hmpp Hbase Hmtvm Hmpie Hmsip Htw (proj2 Hok0)). }

      (* faits du contrat de autoQI_irq *)
      assert (Hl35 : (36 * W2N curp + 35 <= length ctxs)%nat) by (rewrite Hl1; lia).
      assert (HEx1 : ctxw ctxs' (W2N curp) 32 = RiscvMachine.getPc ml).
      { unfold ctxw. rewrite Hctxs', nth_entry_mepc by exact Hl35. rewrite Hme, ZToReg_unsigned_id. reflexivity. }
      assert (HEx2 : forall q k, q <> W2N curp -> (k < 36)%nat -> ctxw ctxs' q k = ctxw ctxs q k).
      { intros q k Hq Hk. unfold ctxw. rewrite Hctxs'. exact (nth_entry_other (W2N curp) q k _ _ ctxs Hl35 (not_eq_sym Hq) Hk). }
      assert (HEx3 : q0of qs' = q0of qs).
      { unfold q0of. destruct (Nat.eq_dec nen 0) as [Hn0 | Hn0].
        - assert (E1 : qs' = []) by (destruct qs'; [reflexivity | cbn in Hlq; lia]).
          assert (E2 : qs = []) by (destruct qs; [reflexivity | cbn in Hl2; lia]).
          rewrite E1, E2. reflexivity.
        - cbn [pr_npn pr_nen pr_doms pr_srcs pr_dsts pr_capn] in Hag.
          pose proof (proj2 Hag 0%nat ltac:(lia)) as Hm.
          rewrite Hctxs' in Hm.
          rewrite (decode_k_irq _ _ _ (irq_of_entry_true (W2N curp) (RiscvMachine.getRegs (getMachine b_in)) h' ctxs Hl35 Hmci)) in Hm.
          cbv [AbsKernel.step absOf AbsKernel.mbox] in Hm. exact Hm. }
      assert (HEx3b : q1of qs' = q1of qs).
      { unfold q1of. assert (Hqq : length qs' = length qs) by (cbn in Hlq; exact (eq_trans Hlq (eq_sym Hl2))).
        destruct (Nat.lt_ge_cases (length qs) 2) as [Hn2 | Hn2].
        - rewrite (nth_overflow qs); [ | lia ]. rewrite (nth_overflow qs'); [ | lia ]. reflexivity.
        - cbn [pr_npn pr_nen pr_doms pr_srcs pr_dsts pr_capn] in Hag.
          pose proof (proj2 Hag 1%nat ltac:(cbn; lia)) as Hm.
          rewrite Hctxs' in Hm.
          rewrite (decode_k_irq _ _ _ (irq_of_entry_true (W2N curp) (RiscvMachine.getRegs (getMachine b_in)) h' ctxs Hl35 Hmci)) in Hm.
          cbv [AbsKernel.step absOf AbsKernel.mbox] in Hm. exact Hm. }
      assert (HEx4 : W2N curp' <> W2N curp ->
                RiscvMachine.getPc m = ctxw ctxs' (W2N curp') 32 /\ getReg (RiscvMachine.getRegs m) 11 = ctxw ctxs' (W2N curp') 11).
      { intros Hne'. split.
        - pose proof (proj1 HCI (W2N curp') ltac:(rewrite Hcp; apply Nat.mod_upper_bound; lia) Hne') as Hu.
          pose proof Hpc as Hpc'. unfold ctxw. rewrite Hpc'. exact (ust_align _ _ _ Hu).
        - pose proof (Hsave 11 In_sr11) as H11. change (Z.to_nat 11) with 11%nat in H11. exact H11. }
      exists curp', ctxs', qs', R', m, mc, h2.
      refine (conj _ (conj HEx1 (conj HEx2 (conj HEx3 (conj HEx3b HEx4))))).
      unfold IrqBody.
      refine (conj Hsf (conj HD' (conj Hpmp' (conj Hhi2 (conj Hnpc (conj Hust (conj HCI (conj Hpp' (conj Habs (conj Hcp _)))))))))).
      refine (conj _ (conj _ (conj _ (conj Hlogsf (conj HOff (conj _ (conj Hdomhi (conj HW0 HCK)))))))).
      - cbn [mpbase getMachine]. rewrite Hctxs', nth_entry_mepc by (rewrite Hl1; lia).
        rewrite Halign, Hme, ZToReg_unsigned_id. reflexivity.
      - cbn [mpbase getMachine]. intros r Hr. rewrite Hctxs'.
        rewrite (nth_entry_saved (W2N curp) (RiscvMachine.getRegs (getMachine b_in)) h' ctxs r) by (first [ exact Hr | (rewrite Hl1; lia) ]).
        exact (f_equal (fun rg => getReg rg r) (eq_sym Hregs_in)).
      - cbn [mpbase getMachine]. rewrite Hctxs', nth_entry_sp by (rewrite Hl1; lia).
        exact (f_equal (fun rg => getReg rg 2) (eq_sym Hregs_in)).
      - cbn [mpbase getMachine]. intros x Hx Hn.
        assert (Hn' : map.get (RiscvMachine.getMem (getMachine b_in)) x <> None) by (rewrite Hmem_in; exact Hn).
        pose proof (HQ2 x Hx Hn') as Hq.
        exact (eq_trans (Hfr x Hq) (eq_trans (HQ1 x Hq) (f_equal (fun mm => map.get mm x) Hmem_in))).
    Qed.

  End KSafeGIW0.

End GenW0.

Theorem ksafeGIW_img0 : KSafeGIW0 imgP.
Proof.
  refine (ksafeGIW_of_dom0 imgP (stat2_img E_pcode_ex) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.

(** * Lot D, khw-d30 : [CtxAllS0] et [QInfoAXI] (voir docs/port-khw-conception-ctxalls0.md).
    [CtxAllS0] : [CtxAllI 0] et, pour l emplacement 0, le point sain [USt3] ou un producteur sauvé en prologue ([ProdSavedX]). *)
Local Notation USt3 := (@ust UC_img).

Definition CtxAllS0 (s : MPrivMachine) : Prop :=
  forall curp ctxs qs R m0 mc0 h0, s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User ->
    Dyn imgP curp ctxs qs R m0 mc0 h0 ->
    CtxAllI (pr_npn imgP) 0%nat ctxs /\ (USt3 (ctxw ctxs 0 32) (ctxw ctxs 0 1) (ctxw ctxs 0 8) \/ ProdSavedX ctxs).

Lemma ProdSavedX_slot0 ctxs ctxs' : ProdSavedX ctxs -> (forall k, (k < 36)%nat -> ctxw ctxs' 0 k = ctxw ctxs 0 k) -> ProdSavedX ctxs'.
Proof.
  intros H E. destruct H as [(n & j & (Hp & regs & Hs & Hok & Hv) & H1 & H2) | (n & Hp & Hpl & regs & Hs & Hr2 & Hrg)].
  - left. exists n, j. refine (conj (conj _ (ex_intro _ regs (conj _ (conj Hok Hv)))) (conj H1 H2)).
    + rewrite (E 32%nat ltac:(lia)). exact Hp.
    + intros r Hr. rewrite (E (Z.to_nat r) (save_regs_lt r Hr)). exact (Hs r Hr).
  - right. exists n. refine (conj _ (conj Hpl (ex_intro _ regs (conj _ (conj _ Hrg))))).
    + rewrite (E 32%nat ltac:(lia)). exact Hp.
    + intros r Hr. rewrite (E (Z.to_nat r) (save_regs_lt r Hr)). exact (Hs r Hr).
    + rewrite (E 2%nat ltac:(lia)). exact Hr2.
Qed.

Lemma slot0_transport ctxs ctxs' : (USt3 (ctxw ctxs 0 32) (ctxw ctxs 0 1) (ctxw ctxs 0 8) \/ ProdSavedX ctxs) ->
  (forall k, (k < 36)%nat -> ctxw ctxs' 0 k = ctxw ctxs 0 k) ->
  (USt3 (ctxw ctxs' 0 32) (ctxw ctxs' 0 1) (ctxw ctxs' 0 8) \/ ProdSavedX ctxs').
Proof.
  intros [H | H] E.
  - left. rewrite (E 32%nat ltac:(lia)), (E 1%nat ltac:(lia)), (E 8%nat ltac:(lia)). exact H.
  - right. exact (ProdSavedX_slot0 ctxs ctxs' H E).
Qed.

Definition QInfoAXI (cs : CS) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0 n cp rp,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
    CtxAllI (pr_npn imgP) 0%nat ctxs /\ AbsRun imgP cs (cs_of curp ctxs qs) /\
    RiscvMachine.getLog m0 = outlog 0 /\ W2N curp = 0%nat /\
    ProlPc n /\ RiscvMachine.getPc m0 = pcZ n /\ ProlRegs n (RiscvMachine.getRegs m0) /\
    RchA cp rp /\
    ((W2N curp <> 1%nat -> ctxw ctxs 1 32 = pcZ cp /\ (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg 0 false)) /\
     (W2N curp <> 2%nat -> ctxw ctxs 2 32 = pcZ rp /\ (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg 0 false 0%nat false)) /\
     q0of qs = [] /\ q1of qs = []).

Lemma QInfoAX_QInfoAXI cs s : QInfoAX cs s -> QInfoAXI cs s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & n & cp & rp & Hs & HD & Hp & Hh & Hn & Hc & Hr).
  exists curp, ctxs, qs, R, m0, mc0, h0, n, cp, rp.
  exact (conj Hs (conj HD (conj Hp (conj Hh (conj Hn (conj (CtxAll_CtxAllI _ 0%nat _ Hc) Hr)))))).
Qed.

Lemma Good2L_CtxAllS s cs : Good2L imgP cs s -> CtxAllS s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & _ & _ & _ & _ & Hctx & _) c1 x1 q1 R1 m1 mc1 h1 Hs1 HD1.
  rewrite Hs in Hs1. injection Hs1 as Em Emc Eh. subst m1 mc1.
  destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD1) as (E1 & E2 & E3). subst c1 x1 q1. exact Hctx.
Qed.

Lemma Good2L_CtxAllS0 s cs : Good2L imgP cs s -> CtxAllS0 s.
Proof.
  intros Hg c1 x1 q1 R1 m1 mc1 h1 Hs1 HD1. pose proof (Good2L_CtxAllS s cs Hg c1 x1 q1 R1 m1 mc1 h1 Hs1 HD1) as H.
  assert (Hp0 : (0 < pr_npn imgP)%nat) by (rewrite img_npn; lia).
  exact (conj (CtxAll_CtxAllI _ 0%nat _ H) (or_introl (proj1 H 0%nat Hp0))).
Qed.

(** * Lot D, khw-d24 : assemblage (KOutQD11). Étape 1 : [axs_relay_okC] ; étape 2 : [axs_cons_okC] ([ArmedC] et [CtxAllS] portés par le tour du consommateur). *)
Section StepQD11.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).

  (** Après un cycle de trap depuis un processus courant <> 0 : [ArmedC] et [CtxAllS0] se portent (CsrKeepN, W0Same, CtxAll du cycle). *)
  Lemma cycle_CCtx curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0 (mem : _) (sf : MPrivMachine) :
    Dyn imgP curp ctxs qs R m0 mc0 h0 -> r_meie (of_hw h0) = 0 -> r_mtvm (of_hw h0) = 0 -> CfgInj (pr_npn imgP) ctxs ->
    CycPostI imgP 0%nat curp ctxs qs mem sf -> CsrKeepN (of_hw h0) (mpcsrs sf) ->
    W2N curp <> 0%nat -> (USt3 (ctxw ctxs 0 32) (ctxw ctxs 0 1) (ctxw ctxs 0 8) \/ ProdSavedX ctxs) ->
    ArmedC sf /\ CtxAllS0 sf.
  Proof.
    intros HD Hme Hmv Hcfg HC HCKN Hne HCtx0.
    destruct HC as (curp' & ctxs' & qs' & R' & m & mc & hc & Hs' & HD' & _ & _ & _ & _ & Hctx' & HCall & _ & Hslots & _ & _ & _ & _ & _ & _ & HW0).
    subst sf. cbn [mpcsrs] in HCKN.
    destruct HCKN as (_ & B2 & _ & _ & _ & _ & B7).
    split.
    - intros c1 x1 q1 R1 m1 mc1 h1 Hs1 HD1.
      pose proof (f_equal (fun s => mpcsrs s) Hs1) as Eh. change (of_hw hc = of_hw h1) in Eh.
      injection Hs1 as Em Emc _. subst m1 mc1.
      destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD1) as (E1 & E2 & E3). subst c1 x1 q1.
      rewrite <- Eh.
      exact (conj B7 (conj (eq_trans B2 Hmv) (CfgInj_W0Same _ _ _ HW0 Hcfg))).
    - intros c1 x1 q1 R1 m1 mc1 h1 Hs1 HD1.
      injection Hs1 as Em Emc _. subst m1 mc1.
      destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD1) as (E1 & E2 & E3). subst c1 x1 q1.
      pose proof (Hslots Hne) as Hsl.
      refine (conj Hctx' (slot0_transport ctxs ctxs' HCtx0 _)).
      intros k Hk. exact (Hsl k Hk).
  Qed.

  Definition QOfinDC (s : MPrivMachine) : Prop := QOfin s \/ (AXs s /\ ArmedC s /\ CtxAllS0 s).
  Definition SysInvQODC (s : MPrivMachine) : Prop := runsTo XSI s QOfinDC.

  Theorem good2L_pre_offXIFC (cs : CS) k a : forall s, Good2L imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s ->
    tt_t a <> 0%nat -> tt_hv a = false ->
    runsTo XSI s (PreM (fun s' => ((Good2L imgP cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\ QInfoXT k (nxt a) s' /\ ArmedC s' /\ CtxAllS0 s')).
  Proof.     intros s Hg HQI HU HO HAC Hnz Hhv.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & Habs).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    destruct (HAC curp ctxs qs R m0 mc0 h0 eq_refl HD) as (Hme0 & Hmv0 & Hcfg0).
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (Hne0 : (W2N curp <> 0)%nat).
    { revert HA Hnz. destruct a as [ [ [ [ [ [ [t0 py] cp] hv] rp] rv] q0n] q1n]. intros [Ht0 _] Hnz. cbn [tt_t] in Hnz. lia. }
      assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                    TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
      { refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                  (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
        refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
        refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
      refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
                (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
                eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
      + intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
      + intros sl t HPC HTS HTA HPt HUt.
        pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp (CtxAll_CtxAllI _ 0%nat _ Hctx) HPC HTS HTA) as HRT.
        apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
        refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
        intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
        apply runsToNonDet.runsToDone.
        pose proof (cons_nextXT0 k curp ctxs qs R m0 mc0 h0 t t' a HD Hne0 HA Hhv Hlog (proj2 (proj2 HPt)) Hl HNW HX2) as Hg.
        assert (HPI : PhaseIso imgP s0 t')
          by exact (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)).
        refine (conj (conj (conj (good2L_of_nextX cs curp ctxs qs t t' _ (nxt a) Hne0 Hctx Habs HNW Hg) (conj HUt' Hoff)) HPI) _).
        exact (conj (GoodXbaseT_QInfoXT _ _ _ Hg) (cycle_CCtx curp ctxs qs R m0 mc0 h0 _ t' HD Hme0 Hmv0 Hcfg0 HC HCKN Hne0 (or_introl (proj1 Hctx 0%nat ltac:(rewrite img_npn; lia))))).
      + intros u' b _ Hpc' _ _ _ Ht. exfalso.
        destruct Hpc' as (_ & Hcs & _).
        refine (IrqOffI_not_taken b u' _ Ht).
        destruct HO as (HO1 & HO2).
        exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.

  Theorem goodIBnL_preXIF0C (cs : CS) k a : forall s, GoodIBnLF imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> CtxAllS0 s ->
    tt_hv a = false ->
    runsTo XSI s (PreM (fun s' => (((GoodIBnLF imgP cs s' \/ GoodIBrLF imgP cs s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  QInfoXT k (nxt a) s' /\ ArmedC s' /\ CtxAllS0 s')).
  Proof. intros s Hg HQI HU HO HAC HCS Hhv.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hne & Hust & Hpcc & Habs & Hf).
    destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & Hp0 & Hctx & Hcfg & Hpend & HCKb & Hmeie).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    destruct (HAC curp ctxs qs R m0 mc0 h0 eq_refl HD) as (Hme0 & Hmv0 & Hcfg0).
    pose proof (HCS curp ctxs qs R m0 mc0 h0 eq_refl HD) as HCtxA.
    assert (Hp03 : (p0 < 3)%nat) by (rewrite img_npn in Hp0; exact Hp0).
    pose proof Hpend as Hpend0.
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    assert (Hp00 : p0 = 0%nat).
    { refine (p0_zero_nX k curp ctxs qs m0 p0 hu (AutoXT_AutoXI _ _ _ _ _ _ HA) Hp03 Hne Hf Hpmpu _).
      exact (proj2 Hctx p0 Hp0). }
    subst p0.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                  TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
    { refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (Hne0 : (W2N curp <> 0)%nat) by exact Hne.
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
    - intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      refine (conj (conj (conj (goodIBnL_after_cycleF cs 0%nat curp ctxs qs R m0 mc0 h0 t t' u cs0 hu HS2 HD Hhi Hp0 Hcfg Hpend0 Hne HCKb Hmeie (proj1 (proj2 HPt)) HC HCKN HX2 Hf Habs)
                  (conj HUt' Hoff)) (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)))
                  _).
      pose proof (cons_nextXT0 k curp ctxs qs R m0 mc0 h0 t t' a HD Hne0 HA Hhv Hlog (proj2 (proj2 HPt)) Hl HNW HX2) as Hg.
      exact (conj (GoodXbaseT_QInfoXT _ _ _ Hg) (cycle_CCtx curp ctxs qs R m0 mc0 h0 _ t' HD Hme0 Hmv0 Hcfg0 HC HCKN Hne0 (proj2 HCtxA))).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.



  Theorem axs_cons_okC s : AXst 1%nat s -> ArmedC s -> CtxAllS0 s ->
    runsTo XSI s (PreM (fun s' => (AXst 2%nat s' /\ PhaseIso imgP s s') /\ ArmedC s' /\ CtxAllS0 s')).
  Proof.
    intros H1 HAC HCS. destruct (AXst_QInfoXT 1%nat s H1) as (cp & rp & HQ).
    destruct H1 as ((Hqq & _) & _). destruct Hqq as (Hq & Hhn & _).
    destruct (nxt_shape1 cp rp) as (cp' & Esh).
    assert (Hfin : forall t, QQLF cs_img t -> PhaseIso imgP s t -> QInfoXT 0%nat (nxt (1%nat, false, cp, false, rp, false, 0%nat, 0%nat)) t ->
                       ArmedC t -> CtxAllS0 t ->
                       (AXst 2%nat t /\ PhaseIso imgP s t) /\ ArmedC t /\ CtxAllS0 t).
    { intros t Ht HP HQt Ha Hc. rewrite Esh in HQt. exact (conj (conj (mkAXst2 cp' rp t Ht (hinone_phase s t Hhn HP) HQt) HP) (conj Ha Hc)). }
    destruct Hq as [(Hg & HU & HO) | ([Hg | Hg] & HU & HO)].
    - eapply pre_weaken; [ | exact (good2L_pre_offXIFC cs_img 0%nat _ s Hg HQ HU HO HAC ltac:(cbn; discriminate) eq_refl)].
      intros t ((H1 & HP) & HQ' & Ha & Hc). exact (Hfin t (or_introl H1) HP HQ' Ha Hc).
    - eapply pre_weaken; [ | exact (goodIBnL_preXIF0C cs_img 0%nat _ s Hg HQ HU HO HAC HCS eq_refl)].
      intros t ((H1 & HP) & HQ' & Ha & Hc). exact (Hfin t (or_intror H1) HP HQ' Ha Hc).
    - exfalso. exact (goodIBrLF_curp0 cs_img 0%nat _ s Hg HQ HU HO Hhn ltac:(cbn; discriminate)).
  Qed.

  Theorem prolA_preQIFXI (cs : CS) : forall s, QInfoAXI cs s -> Unch img_mem xs_img2 s -> ArmedS s -> IrqOffI s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => ((Good2L imgP cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\ QInfoI 0 s')).
  Proof.
    intros s HQ HU Harm HO Hhn.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct HQ as (curp & ctxs & qs & R & m0 & mc0 & h0 & n & cp & rp & Hs & HD & Hpmp & Hhi & Hnpc & Hctx & Habs & Hlog & Hc
                    & Hn & Hpc & Hrg & HR & HQ).
    pose proof (Harm curp ctxs qs R m0 mc0 h0 Hs HD) as (HArm & _).
    destruct HArm as (Hc0 & _ & _).
    subst s.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    assert (HEc : UEnv cfgP0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) h0) by (rewrite <- Hc0; exact HE0).
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hnr : 0x2000 <= n <= 0x202c) by (unfold ProlPc in Hn; lia).
    assert (Hal : AlPc s0).
    { unfold AlPc. cbn [mpbase getMachine s0]. rewrite Hpc.
      destruct Hn as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ]; vm_compute; reflexivity. }
    assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
    { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
    assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                      (RiscvMachine.getLog m0) h0 s0).
    { refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
      rewrite Hnpc, Hpc. reflexivity. }
    assert (Hps : psite 0x2030 = 0x2074) by (vm_compute; reflexivity).
    assert (Hpx : px8 0x2030 0 = 0) by (vm_compute; reflexivity).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite 0x2030) /\
                     PW 0x2030 0 (psite 0x2030) (RiscvMachine.getRegs mu)))).
    { unfold UT. eapply runsToNonDet.runsTo_weaken;
        [ exact (prol_run n (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                   (RiscvMachine.getLog m0) h0 HEc Hn Hrg s0 HUst) | ].
      intros t Hq.
      assert (Htany : TrapAny (RiscvMachine.getLog m0) h0 t).
      { refine (TrapAt_any _ _ _ _ _ _ Hq (fun m x H => eq_rect _ (fun c => UEnv c m x h0) H _ (eq_sym Hc0)) _ _).
        - intros r Hr'. left. exact (conj eq_refl (proj1 Hr')).
        - apply cfgpc0; [lia | exact Hc0]. }
      refine (conj _ _).
      - unfold phase_log. rewrite Hnot. exact Htany.
      - destruct Hq as (mu & mcu & HTS & Hpcu & (HSR & HSV) & _).
        exists mu, mcu. refine (conj HTS (conj _ _)).
        + rewrite Hps. exact Hpcu.
        + unfold PW. rewrite Hpx.
          refine (conj eq_refl (conj (proj1 HSV) (conj (fun _ => conj HSR HSV) (fun H => _)))).
          rewrite Hps in H. vm_compute in H. discriminate H. }
    pose proof (UT_rel _ s0 _ eq_refl Hprot (StConf_of_hw h0 Hpmp) Hhn HUT) as HUTr.
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUTr _ _ _).
    - intros t ((HTA & _) & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      destruct HPt as ((_ & Hmu) & HRel).
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      assert (Hl0 : logOf t' = outlog 0) by (rewrite Hl; unfold phase_log; rewrite Hnot; exact Hlog).
      refine (conj (conj (conj (Good2L_of_CycPostI _ cs 0%nat curp ctxs qs _ _ ltac:(rewrite img_npn; lia) ltac:(rewrite img_npn; lia) Hc Habs HC)
                  (conj HUt' Hoff))
                  (phiso_of imgP s0 t t' (fun x Hown => proj2 HRel x Hown) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)))
                  _).
      exact (GoodOQIbase_QInfoI _ _ (case_QPSAX 0%nat curp ctxs qs R m0 mc0 h0 t t' 0x2030 0 cp rp HD Hc HR HQ Hps
               ltac:(rewrite Hpx; vm_compute; reflexivity) Hmu Hl0 HNW)).
    - intros u' b _ Hpc' _ _ _ Ht. exfalso.
      destruct Hpc' as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.

  Theorem axs_prolI s : Unch img_mem xs_img2 s -> IrqOffI s -> ArmedS s -> HiNone s -> QInfoAXI cs_img s ->
    runsTo XSI s QOfin.
  Proof.
    intros HU HO Harm Hhn HQ.
    eapply runsToNonDet.runsTo_weaken; [exact (pre_done s _ (prolA_preQIFXI cs_img s HQ HU Harm HO Hhn))|].
    intros s' (((H1 & H2 & H3) & HP) & HQ'). exists 0%nat.
    exact (conj (qqiF_of _ s' (or_introl (conj H1 (conj H2 H3))) (hinone_phase s s' Hhn HP)) HQ').
  Qed.

Theorem relay_conv_IB0 cp s' : GoodIBrLF imgP cs_img s' -> CtxAllS0 s' -> QInfoXT 0%nat (0%nat, false, cp, false, 0x1C10, false, 0%nat, 0%nat) s' ->
  QInfoAXI cs_img s' \/ QInfoI 0%nat s'.
Proof.
  intros HG HCA HX.
  destruct HG as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & _ & _ & Habs & _).
  destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & _).
  pose proof (proj1 (HCA curp ctxs qs R m0 mc0 h0 Hs HD)) as Hctx.
  destruct HX as (curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h1 & Hs1 & HD1 & Hlog & Ht & HR & HQ).
  rewrite Hs in Hs1. injection Hs1 as Hm Hmc Hh. subst m1 mc1.
  destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD1) as (E1 & E2 & E3). subst curp1 ctxs1 qs1.
  pose proof (relay_Rch cp HR) as HRc.
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  assert (Hc0 : W2N curp = 0%nat) by (symmetry; exact Ht).
  assert (Hq0 : q0cont 0%nat false 0%nat false 0%nat = []) by (vm_compute; reflexivity).
  assert (Hq1 : q1w 0%nat false 0%nat = []) by (vm_compute; reflexivity).
  destruct (Q5 Hc0) as [ (n & j & Hp & Hpo & Hpr & Hsi & Hpx) | (n & regs & Hpc & Hpp & Hrg & Hsv & Hr2) ].
  - right. exists curp, ctxs, qs, R, m0, mc0, h0. refine (conj Hs (conj HD (conj Hlog _))).
    exists false, cp, false, 0x1C10, false, 0%nat, 0%nat. rewrite <- Ht. refine (conj HRc _).
    refine (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj _ (conj _ (conj Q7 Q8))))))).
    + intros _. exists n, j. exact (conj Hp (conj Hpo (conj Hpr (conj Hsi Hpx)))).
    + intros Hz. exfalso. apply Hz. exact Hc0.
  - left. exists curp, ctxs, qs, R, m0, mc0, h0, n, cp, 0x1C10.
    refine (conj Hs (conj HD (conj Hpmp (conj Hhi (conj Hnpc (conj Hctx (conj Habs (conj Hlog (conj Hc0 (conj Hpp (conj Hpc (conj _ (conj _ _))))))))))))).
    + destruct Hrg as [Ha Hb]. unfold ProlRegs. rewrite <- Hr2. exact (conj Ha Hb).
    + left. exact HRc.
    + rewrite Hq0 in Q7. rewrite Hq1 in Q8.
      refine (conj (fun H => Q2 H) (conj (fun H => Q4 H) (conj Q7 Q8))).
Qed.
  Lemma IB_after_cycle0 cs curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0 (t sf u : MPrivMachine) cs0 hu :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) ->
    CfgInj (pr_npn imgP) ctxs -> PendingB 0%nat ctxs m0 u cs0 hu -> W2N curp = 2%nat ->
    CsrKeep (of_hw hu) (of_hw h0) -> r_meie (of_hw h0) = 0 -> r_mtvm (of_hw h0) = 0 -> (USt3 (ctxw ctxs 0 32) (ctxw ctxs 0 1) (ctxw ctxs 0 8) \/ ProdSavedX ctxs) ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI imgP 0%nat curp ctxs qs (Mm t) sf ->
    CsrKeepN (of_hw h0) (mpcsrs sf) -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp sf ->
    h_pmpcfg0 hu = cfgP0 -> AbsRun imgP cs (cs_of curp ctxs qs) ->
    GoodIBrLF imgP cs sf /\ ArmedC sf /\ PmpCfg0P sf /\ CtxAllS0 sf.
  Proof.
    intros HS2 HD Hhi Hcfg Hpend Hc2 HCK0 Hmeie0 Hmtvm0 HCtx0 HT HC HCKN HX2 Hf Hab0.
    assert (Hp0 : (0 < pr_npn imgP)%nat) by (rewrite img_npn; lia).
    assert (Hne : W2N curp <> 0%nat) by (rewrite Hc2; discriminate).
    pose proof HC as HC0.
    destruct HC as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hsf & HD' & Hpmp' & Hhi' & Hnpc' & Hust' & Hctx' & HCall
                    & HPc' & Hslots & Habs & Hcur' & Hpc' & Hregs' & Hf1 & Hf2 & HW0).
    subst sf.
    assert (Heq : W2N curp' = 0%nat) by (rewrite Hcur', Hc2, img_npn; reflexivity).
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    pose proof (Hslots Hne) as Hsl.
    assert (HPend' : PendingB 0%nat ctxs' m u cs0 hu).
    { refine (conj Hu (conj Hcsu (conj HUTu (conj Hsm (conj _ (conj _ (conj Hnpcu (conj Hxa (conj _ (conj _ _)))))))))).
      - rewrite (Hsl 32%nat ltac:(lia)). exact Hpcu.
      - intros r Hr. rewrite (Hregu r Hr). rewrite <- (Hsl (Z.to_nat r) (save_regs_lt r Hr)). reflexivity.
      - exact (pendingB_mem_step 0%nat curp ctxs qs R m0 mc0 h0 t _ u hu cs0 HS2 HD Hhi Hcfg Hp0 Hne Hpmpu HT HC0 Hcsu Hsm HM).
      - pose proof (Hsl 0%nat ltac:(lia)) as E. rewrite Nat.add_0_r in E. rewrite E. exact Hpmpu.
      - refine (eq_trans Hx2u _). exact (eq_sym (Hsl 2%nat ltac:(lia))). }
    cbn [mpcsrs] in HCKN.
    assert (HCK' : CsrKeep (of_hw hu) (of_hw h2)) by exact (CsrKeep_cycle _ _ _ HCK0 Hmeie0 HCKN).
    assert (Hmeie' : r_meie (of_hw h2) = 0) by exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HCKN)))))).
    assert (Hmtvm' : r_mtvm (of_hw h2) = 0) by (rewrite (proj1 (proj2 HCKN)); exact Hmtvm0).
    assert (HCfg' : CfgInj (pr_npn imgP) ctxs') by exact (CfgInj_W0Same _ ctxs ctxs' HW0 Hcfg).
    assert (HIB : IBBody imgP (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User) 0%nat curp' ctxs' qs' R' m mc h2 u cs0 hu).
    { refine (conj eq_refl (conj HD' (conj Hpmp' (conj Hhi' (conj Hnpc' (conj Hp0 (conj Hctx' (conj HCfg' (conj HPend' (conj HCK' Hmeie')))))))))). }
    assert (HRes : ResumeRelB u (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User)).
    { exact (resumeB_of_cycle imgP 0%nat curp curp' ctxs' qs' R' m mc h2 u cs0 hu HD' Hp0 Heq Hcur' HPend' HCK' Hpc' Hnpc' Hregs' HX2). }
    refine (conj _ (conj _ (conj _ _))).
    - exists 0%nat, curp', ctxs', qs', R', m, mc, h2, u, cs0, hu.
      exact (conj HIB (conj Heq (conj HRes (conj (AbsRun_trans _ _ _ _ Hab0 Habs) Hf)))).
    - intros curp2 ctxs2 qs2 R2 m2 mc2 h3 Hs2 HD2. pose proof (f_equal mpcsrs Hs2) as Hof. cbn in Hof. injection Hs2 as Hm Hmc Hh. subst m2 mc2.
      destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
      rewrite <- Hof. exact (conj Hmeie' (conj Hmtvm' HCfg')).
    - intros curp2 ctxs2 qs2 R2 m2 mc2 h3 Hs2 HD2. pose proof (f_equal mpcsrs Hs2) as Hof. cbn in Hof. injection Hs2 as Hm Hmc Hh. subst m2 mc2.
      destruct HRes as (_ & Hers & _).
      pose proof (f_equal r_pmpcfg0 Hers) as Ep. unfold C.erase in Ep. cbn in Ep.
      assert (E5 : h_pmpcfg0 h3 = h_pmpcfg0 h2) by exact (f_equal r_pmpcfg0 (eq_sym Hof)).
      rewrite Hcsu in Ep. cbn in Ep. rewrite E5, <- Ep. exact Hf.
    - intros curp2 ctxs2 qs2 R2 m2 mc2 h3 Hs2 HD2. pose proof (f_equal mpcsrs Hs2) as Hof. cbn in Hof. injection Hs2 as Hm Hmc Hh. subst m2 mc2.
      destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
      exact (conj Hctx' (slot0_transport ctxs ctxs' HCtx0 (fun k Hk => Hsl k Hk))).
  Qed.

  Lemma IB_relay_step0 s cp rp : GoodIBnLF imgP cs_img s -> QInfoXT 0%nat (2%nat, false, cp, false, rp, false, 0%nat, 0%nat) s ->
    Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> CtxAllS0 s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => (((GoodIBrLF imgP cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                   ((ArmedC s' /\ PmpCfg0P s') /\ CtxAllS0 s' /\ HiNone s')) /\
                                  QInfoXT 0%nat (0%nat, false, cp, false, 0x1C10, false, 0%nat, 0%nat) s')).
  Proof. intros Hg HQI HU HO HArm HCS Hhn.
    set (a := (2%nat, false, cp, false, rp, false, 0%nat, 0%nat)) in *.
    assert (Hhv : tt_hv a = false) by reflexivity.
    assert (Hna : nxt a = (0%nat, false, cp, false, 0x1C10, false, 0%nat, 0%nat)) by (subst a; cbn [nxt]; rewrite Bool.andb_false_r; reflexivity).
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hne & Hust & Hpcc & Habs & Hf).
    destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & Hp0 & Hctx & Hcfg & Hpend & HCKb & Hmeie).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    assert (Hp03 : (p0 < 3)%nat) by (rewrite img_npn in Hp0; exact Hp0).
    pose proof Hpend as Hpend0.
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    assert (Hp00 : p0 = 0%nat).
    { refine (p0_zero_nX 0%nat curp ctxs qs m0 p0 hu (AutoXT_AutoXI _ _ _ _ _ _ HA) Hp03 Hne Hf Hpmpu _).
      exact (proj2 Hctx p0 Hp0). }
    subst p0.
    assert (Hc2 : W2N curp = 2%nat) by (destruct HA as (Ht & _); cbn in Ht; lia).
    destruct (HArm curp ctxs qs R m0 mc0 h0 eq_refl HD) as (Hmeie0 & Hmtvm0 & _).
    pose proof (proj2 (HCS curp ctxs qs R m0 mc0 h0 eq_refl HD)) as HCtx0.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                  TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
    { refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (Hne0 : (W2N curp <> 0)%nat) by exact Hne.
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
    - intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      destruct (IB_after_cycle0 cs_img curp ctxs qs R m0 mc0 h0 t t' u cs0 hu HS2 HD Hhi Hcfg Hpend0 Hc2 HCKb Hmeie Hmtvm0 HCtx0
                  (proj1 (proj2 HPt)) HC HCKN HX2 Hf Habs) as (HG & HAr & HPm & HCt).
      assert (HPI : PhaseIso imgP s0 t')
        by exact (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)).
      pose proof (cons_nextXT0 0%nat curp ctxs qs R m0 mc0 h0 t t' a HD Hne0 HA Hhv Hlog (proj2 (proj2 HPt)) Hl HNW HX2) as Hg.
      rewrite Hna in Hg.
      refine (conj (conj (conj (conj HG (conj HUt' Hoff)) HPI) (conj (conj HAr HPm) (conj HCt (hinone_phase _ _ Hhn HPI)))) _).
      exact (GoodXbaseT_QInfoXT _ _ _ Hg).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.

  Theorem axs_relay_okC_IB0 s : GoodIOLF cs_img s -> AXst 2%nat s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> CtxAllS0 s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => (((QQLF cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\
                                    ((ArmedS s' /\ HiNone s' /\ QInfoAXI cs_img s') \/ (ArmedC s' /\ QInfoI 0 s'))) /\ PhaseIso imgP s s'))).
  Proof.
    intros Hio HAX HU HO Harm Hctx Hhn.
    destruct (AXst_QInfoXT 2%nat s HAX) as (cp & rp & HQ).
    destruct Hio as ([Hg | Hg] & _ & _).
    - eapply pre_weaken; [ | exact (IB_relay_step0 s cp rp Hg HQ HU HO Harm Hctx Hhn)].
      intros t ((((Hg' & HU' & HO') & HP) & ((HAC & HPc) & HCt & HHn)) & HQ').
      refine (conj (conj (conj (or_intror (conj (or_intror Hg') (conj HU' HO'))) (conj HU' HO')) _) HP).
      destruct (relay_conv_IB0 cp t Hg' HCt HQ') as [HA | HI].
      + left. exact (conj (ArmedS_of_C t HAC HPc) (conj HHn HA)).
      + right. exact (conj HAC HI).
    - exfalso. exact (goodIBrLF_curp0 cs_img 0%nat _ s Hg HQ HU HO Hhn ltac:(cbn; discriminate)).
  Qed.


  Theorem axs_relay_okC_good2LI s : Good2L imgP cs_img s -> AXst 2%nat s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => (((QQLF cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\
                                    ((ArmedS s' /\ HiNone s' /\ QInfoAXI cs_img s') \/ (ArmedC s' /\ QInfoI 0 s'))) /\ PhaseIso imgP s s'))).
  Proof.
    intros Hg H2 HU HO HA HH.
    eapply pre_weaken; [ | exact (axs_relay_okC_good2L Hled s Hg H2 HU HO HA (Good2L_CtxAllS s cs_img Hg) HH)].
    intros t (((Hq & HU' & HO') & Hd) & HP).
    refine (conj (conj (conj Hq (conj HU' HO')) _) HP).
    destruct Hd as [(Ha & Hh & HQ) | Hd].
    - left. exact (conj Ha (conj Hh (QInfoAX_QInfoAXI _ _ HQ))).
    - right. exact Hd.
  Qed.

  Theorem axs_relay_okC_full s : AXst 2%nat s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedC s -> CtxAllS0 s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => (((QQLF cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\
                                    ((ArmedS s' /\ HiNone s' /\ QInfoAXI cs_img s') \/ (ArmedC s' /\ QInfoI 0 s'))) /\ PhaseIso imgP s s'))).
  Proof.
    intros H2 HU HO HA HC HH.
    pose proof H2 as H2'. destruct H2' as ((Hqq & _) & _). destruct Hqq as (Hq & _).
    destruct Hq as [(Hg & _ & _) | (HIO & _ & _)].
    - exact (axs_relay_okC_good2LI s Hg H2 HU HO HA HH).
    - exact (axs_relay_okC_IB0 s (conj HIO (conj HU HO)) H2 HU HO HA HC HH).
  Qed.

Theorem irq_AX0C curp ctxs qs R m0 mc0 h0 cp rp (u : MPrivMachine) b (P : MPrivMachine -> Prop) :
  let s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User in
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) -> CtxAllI (pr_npn imgP) 0%nat ctxs ->
  AbsRun imgP cs_img (cs_of curp ctxs qs) -> RiscvMachine.getLog m0 = outlog 0 -> W2N curp = 0%nat -> RchA cp rp ->
  ((W2N curp <> 1%nat -> ctxw ctxs 1 32 = pcZ cp /\ (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg 0 false)) /\
   (W2N curp <> 2%nat -> ctxw ctxs 2 32 = pcZ rp /\ (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg 0 false 0%nat false)) /\
   q0of qs = [] /\ q1of qs = []) ->
  ArmedHW h0 -> CfgInj (pr_npn imgP) ctxs ->
  NN s0 -> HiNone s0 -> PmpPc (RiscvMachine.getPc m0) h0 ->
  (forall t, P t -> mpmode t = Machine /\ TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t) ->
  PC (Kset_of imgP curp ctxs qs) s0 u -> UT u P -> Unch img_mem xs_img2 u -> NN u -> AlPc u -> LogSame s0 u -> MemLo s0 u ->
  MemHi s0 u -> PNodeX (RiscvMachine.getLog m0) h0 u -> irq_taken b u ->
  r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (fun s => AXs s /\ ArmedC s /\ CtxAllS0 s).
Proof.
  intros s0 HD Hpmp Hhi Hctx Habs Hlog H0 HR HQ HArm Hcfg Hnn Hhn HPc0 HPP Hpc' HUu Hun Hnn' Hal' Hl Hlo HMH HIu Ht.
  destruct HArm as (Hc0 & Hmeie0 & Hmtvm0).
  pose proof (stat2_img E_pcode_ex) as HS2.
  pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
  pose proof Hpc' as (Hbc & Hcs & Hmd).
  assert (Hcs' : mpcsrs u = of_hw h0) by exact Hcs.
  assert (HPcu : PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h0).
  { refine (node_pmppc_A P h0 u (fun t Pt => let (A, B) := HPP t Pt in conj A (ex_intro (fun lg0 => TrapAny lg0 h0 t) _ B)) Hok Hpmp Hcs' Hmd Hal' HUu). }
  assert (HUu0 : UT u (fun t0 => mpmode t0 = Machine /\ TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t0)).
  { unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|]. intros t0 Ht0. exact (HPP t0 Ht0). }
  assert (Hlogu : RiscvMachine.getLog (getMachine (mpbase u)) = outlog 0).
  { exact (eq_trans Hl Hlog). }
  assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (fun s => AXs s /\ ArmedC s /\ CtxAllS0 s)).
  {
    refine (irq_obligation (Kset_of imgP curp ctxs qs) s0 (IrqPostGW imgP curp ctxs qs u) _ u Hmtvm0 Hpc' Hun eq_refl
              (ksafeGIW_img0 curp ctxs qs R m0 mc0 h0 u HD Hpmp (eq_ind_r (fun z => CtxAllI (pr_npn imgP) z ctxs) Hctx H0) Hhi Hpc' Hal' HPcu) _).
    intros t HPost HUt HI. apply runsToNonDet.runsToDone.
    destruct HPost as (curp' & ctxs' & qs' & R' & m & mc & h3 & HB & HX).
    assert (HPostG : IrqPostG imgP curp ctxs qs u t) by (exists curp', ctxs', qs', R', m, mc, h3; exact HB).
    assert (HPI : PhaseIso imgP s0 t)
      by exact (phiso_of imgP s0 u t (fun x Hown => proj2 HMH x Hown) (highsame_irqpost imgP curp ctxs qs R m0 mc0 h0 u t HS2 HD HPostG)).
    pose proof HB as HB0.
    destruct HB as (Hsf & HD' & Hpmp2 & Hhi2 & Hnpc2 & Hust2 & Hctxi & HPc2 & HAbs & Hcur' & Hpcu & Hregu & Hx2u & Hlog2 & Hoff & Hfr & Hdom & HW0 & HCKN).
    subst t.
    assert (Hn : (1 < pr_npn imgP)%nat) by (vm_compute; repeat constructor).
    assert (Hcur1 : W2N curp' = 1%nat) by (rewrite Hcur', H0; reflexivity).
    assert (Hne : W2N curp' <> W2N curp) by lia.
    assert (Hcurlt : (W2N curp < pr_npn imgP)%nat) by (rewrite img_npn; lia).
    pose proof (KStepIC.Dyn_pmpdyn imgP curp ctxs qs R m0 mc0 h0 HD) as (_ & HPmpC).
    assert (HCKN' : CsrKeepN (of_hw h0) (of_hw h3)).
    { change (CsrKeepN (mpcsrs u) (of_hw h3)) in HCKN. rewrite Hcs' in HCKN. exact HCKN. }
    pose proof (CsrKeep_cycle _ _ _ (CsrKeep_refl _) Hmeie0 HCKN') as HCK.
    pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HCKN')))))) as Hmeie2.
    pose proof (UT_PuB_node h0 s0 u Hc0 HPc0 HPcu Hl HUu0) as HUTpb.
    assert (Hsm : pmpsame (mpcsrs u) (of_hw h0)).
    { rewrite Hcs'. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))). }
    assert (HXa : forall a, In a (RiscvMachine.getXAddrs (getMachine (mpbase u))) -> Acc (of_hw h0) a -> XProg a).
    { intros a Hin Hacc. exact (xa_acc_prog h0 a Hpmp (proj1 Hun a Hin) Hacc). }
    pose proof (irq_acc_mem_lo curp ctxs qs R m0 mc0 h0 curp' ctxs' qs' R' m mc h3 u HS2 HD Hhi Hpmp HD' Hhi2 Hfr Hdom Hlo) as HM.
    assert (HPmpC' : PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs' (bits.of_Z 32 0)))) h0).
    { rewrite (HW0 (W2N curp) Hcurlt). exact HPmpC. }
    (* le contexte sauvé du producteur *)
    pose proof HX as (E1 & E2 & E3 & E3b & E4).
    assert (HSFS : SavedFromSp ctxs' u).
    { rewrite H0 in E1. rewrite H0 in Hregu, Hx2u.
      refine (conj (conj E1 _) _).
      - intros r Hr. rewrite (Hregu r Hr). reflexivity.
      - rewrite Hx2u. reflexivity. }
    pose proof (PNodeX_ctx _ _ u ctxs' HIu HSFS) as HPSX.
    destruct HQ as (HQ1 & HQ2 & Hq0 & Hq1).
    pose proof (irq_post_AXs_fld curp ctxs qs u curp' ctxs' qs' m cp rp H0 Hcur1
                  (conj (HQ1 ltac:(lia)) (conj (HQ2 ltac:(lia)) (conj Hq0 Hq1))) HX HPSX) as HXf.
    assert (Hlogm : RiscvMachine.getLog m = outlog 0) by (rewrite Hlog2; exact Hlogu).
    assert (HRX : RchX (W2N curp') false cp false rp false 0%nat 0%nat).
    { rewrite Hcur1. exact (RchX_irq _ _ _ _ _ _ _ (RchA_RchX cp rp HR)). }
    refine (conj (conj (qqiF_of _ _ _ (hinone_phase s0 _ Hhn HPI)) _) (conj _ _)).
    - right. refine (conj _ (conj HUt Hoff)). left.
      exists (W2N curp), curp', ctxs', qs', R', m, mc, h3, u, (of_hw h0), h0.
      refine (conj _ (conj Hne (conj (Hust2 Hne) (conj HPc2 (conj (AbsRun_trans _ _ _ _ Habs HAbs) Hc0))))).
      refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
      refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
    - exists curp', ctxs', qs', R', m, mc, h3, cp, rp.
      exact (conj eq_refl (conj HD' (conj Hlogm (conj (or_introl Hcur1) (conj HRX HXf))))).
    - intros c1 x1 q1 R1 m1 mc1 h1 Hs1 HD1.
      pose proof (f_equal (fun s => mpcsrs s) Hs1) as Eh. change (of_hw h3 = of_hw h1) in Eh.
      injection Hs1 as Em Emc _. subst m1 mc1.
      destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD1) as (F1 & F2 & F3). subst c1 x1 q1.
      rewrite <- Eh.
      destruct HCKN' as (_ & B2 & _ & _ & _ & _ & B7).
      exact (conj B7 (conj (eq_trans B2 Hmtvm0) (CfgInj_W0Same _ _ _ HW0 Hcfg))).
    - intros c1 x1 q1 R1 m1 mc1 h1 Hs1 HD1.
      injection Hs1 as Em Emc _. subst m1 mc1.
      destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD' HD1) as (F1 & F2 & F3). subst c1 x1 q1.
      rewrite H0 in Hctxi. exact (conj Hctxi (or_intror HPSX)).
  }
  exact HIO.
Qed.

  (** Copie de [KHwOutQ.prolA_QO] : la branche interruption se règle par [irq_AX0C] (nœud [PNodeX] porté par [UT_XSI_TAULHQI]). *)
  Theorem prolA_QOD_okC : forall s, QInfoAXI cs_img s -> Unch img_mem xs_img2 s -> ArmedS s -> HiNone s -> SysInvQODC s.
  Proof.
    intros s HQ HU Harm Hhn. unfold SysInvQODC. pose proof HQ as HQo.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct HQ as (curp & ctxs & qs & R & m0 & mc0 & h0 & n & cp & rp & Hs & HD & Hpmp & Hhi & Hnpc & Hctx & Habs & Hlog & Hc
                    & Hn & Hpc & Hrg & HR & HQ).
    pose proof (Harm curp ctxs qs R m0 mc0 h0 Hs HD) as (HArm & Hcfginj).
    pose proof HArm as HArm'.
    destruct HArm as (Hc0 & _ & _).
    subst s.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    assert (HEc : UEnv cfgP0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) h0) by (rewrite <- Hc0; exact HE0).
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hnr : 0x2000 <= n <= 0x202c) by (unfold ProlPc in Hn; lia).
    assert (Hal : AlPc s0).
    { unfold AlPc. cbn [mpbase getMachine s0]. rewrite Hpc.
      destruct Hn as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ]; vm_compute; reflexivity. }
    assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
    { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
    assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                      (RiscvMachine.getLog m0) h0 s0).
    { refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
      rewrite Hnpc, Hpc. reflexivity. }
    assert (Hps : psite 0x2030 = 0x2074) by (vm_compute; reflexivity).
    assert (Hpx : px8 0x2030 0 = 0) by (vm_compute; reflexivity).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite 0x2030) /\
                     PW 0x2030 0 (psite 0x2030) (RiscvMachine.getRegs mu)))).
    { unfold UT. eapply runsToNonDet.runsTo_weaken;
        [ exact (prol_run n (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                   (RiscvMachine.getLog m0) h0 HEc Hn Hrg s0 HUst) | ].
      intros t Hq.
      assert (Htany : TrapAny (RiscvMachine.getLog m0) h0 t).
      { refine (TrapAt_any _ _ _ _ _ _ Hq (fun m x H => eq_rect _ (fun c => UEnv c m x h0) H _ (eq_sym Hc0)) _ _).
        - intros r Hr'. left. exact (conj eq_refl (proj1 Hr')).
        - apply cfgpc0; [lia | exact Hc0]. }
      refine (conj _ _).
      - unfold phase_log. match goal with |- context [if ?c then _ else _] => replace c with false by first [exact Hnot | exact (eq_sym Hnot)] end. exact Htany.
      - destruct Hq as (mu & mcu & HTS & Hpcu & (HSR & HSV) & _).
        exists mu, mcu. refine (conj HTS (conj _ _)).
        + rewrite Hps. exact Hpcu.
        + unfold PW. rewrite Hpx.
          refine (conj eq_refl (conj (proj1 HSV) (conj (fun _ => conj HSR HSV) (fun H => _)))).
          rewrite Hps in H. vm_compute in H. discriminate H. }
    pose proof (UT_rel _ s0 _ eq_refl Hprot (StConf_of_hw h0 Hpmp) Hhn HUT) as HUTr.
    assert (HPc0 : PmpPc (RiscvMachine.getPc m0) h0).
    { unfold PmpPc. rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by (unfold ProlPc in Hn; lia). apply cfgpc0; [lia | exact Hc0]. }
    assert (HI0 : PNodeX (RiscvMachine.getLog m0) h0 s0).
    { left. exists n, (RiscvMachine.getRegs m0), (RiscvMachine.getMem m0), (RiscvMachine.getXAddrs m0).
      exact (conj Hn (conj Hrg (conj HEc HUst))). }
    refine (UT_XSI_TAULHQI _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              (PNodeX (RiscvMachine.getLog m0) h0)
              eq_refl eq_refl Hprot HU Hnn Hal (nommio_P0 h0 Hpmp Hc0) (StConf_of_hw h0 Hpmp) Hhn HI0
              (fun u mid => pnodeX_step (RiscvMachine.getLog m0) h0 u mid) HUTr _ _ _).
    - intros t ((HTA & _) & _) _ _. exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      destruct HPt as ((_ & Hmu) & HRel).
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp Hctx HPC HTS HTA) as HRT.
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone. left.
      assert (Hl0 : logOf t' = outlog 0) by (rewrite Hl; unfold phase_log; match goal with |- context [if ?c then _ else _] => replace c with false by first [exact Hnot | exact (eq_sym Hnot)] end; exact Hlog).
      pose proof (phiso_of imgP s0 t t' (fun x Hown => proj2 HRel x Hown) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)) as HPI.
      pose proof (Good2L_of_CycPostI _ cs_img 0%nat curp ctxs qs _ _ ltac:(rewrite img_npn; lia) ltac:(rewrite img_npn; lia) Hc Habs HC) as HG.
      exists 0%nat. refine (conj (qqiF_of _ t' (or_introl (conj HG (conj HUt' Hoff))) (hinone_phase s0 t' Hhn HPI)) _).
      exact (GoodOQIbase_QInfoI _ _ (case_QPSAX 0%nat curp ctxs qs R m0 mc0 h0 t t' 0x2030 0 cp rp HD Hc HR HQ Hps
               ltac:(rewrite Hpx; vm_compute; reflexivity) Hmu Hl0 HNW)).
    - intros u' b HUu Hpc' Hun Hnn' Hal' Hl Hlo Hmh Hhn' HIu Ht.
      destruct (irq_AX0C curp ctxs qs R m0 mc0 h0 cp rp u' b _ HD Hpmp Hhi Hctx Habs Hlog Hc HR HQ HArm' Hcfginj Hnn Hhn HPc0
                  (fun t Pt => conj (TrapAny_mode _ _ _ (proj1 (proj1 Pt))) (proj1 (proj1 Pt)))
                  Hpc' HUu Hun Hnn' Hal' Hl Hlo Hmh HIu Ht) as (Hv & HX).
      refine (conj Hv _).
      eapply runsToNonDet.runsTo_weaken; [exact HX|]. intros t Ht'. right. exact Ht'.
  Qed.


  (** Étape 3 (variante C de [KOutQD6.SysInvQOD]) : l'invariant porte [ArmedC] et [CtxAllS0] sur la branche [AXs].
      L'état [AXs] n'est atteint dans le pas que par [axs_cons_okC] (qui fournit ces deux faits) ; l'état initial
      armé devra venir d'un [irq_AX0C] (non fait ici : [prolA_QOD_okC]). *)

  Lemma AXs_UOH s : AXs s -> Unch img_mem xs_img2 s /\ IrqOffI s /\ HiNone s.
  Proof.
    intros H. destruct H as (Hqq & _). destruct Hqq as (Hq & Hhn & _).
    destruct Hq as [(Hg & HU & HO) | ([Hg | Hg] & HU & HO)]; exact (conj HU (conj HO Hhn)).
  Qed.

  Theorem sysinvQOD_step_ok s : SysInvQODC s -> XSI s SysInvQODC.
  Proof.
    intros H. destruct H as [HP | mid Hs Hmid].
    - destruct HP as [HQ | (HA & HAC & HCS)].
      + assert (HQ' : SysInvQO s) by (apply runsToNonDet.runsToDone; exact HQ).
        refine (XSI_weaken s _ _ (sysinvQO_step s HQ') _). intros t Ht.
        eapply runsToNonDet.runsTo_weaken; [exact Ht|]. intros t' H'. left. exact H'.
      + assert (Hm : mpmode s = User).
        { destruct HA as (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & cp & rp & Hs0 & _). rewrite Hs0. reflexivity. }
        destruct (AXs_UOH s HA) as (HU & HO & Hhn).
        destruct (axs_split s HA) as [H1 | H2].
        * refine (XSI_weaken s _ _ (pre_step_XSI s _ Hm (axs_cons_okC s H1 HAC HCS)) _). intros t Ht.
          eapply runsToNonDet.runsTo_weaken; [exact Ht|]. intros t' ((H' & _) & HA' & HC').
          right. exact (conj (proj1 H') (conj HA' HC')).
        * refine (XSI_weaken s _ _ (pre_step_XSI s _ Hm (axs_relay_okC_full s H2 HU HO HAC HCS Hhn)) _). intros t Ht.
          eapply runsToNonDet.runsTo_trans; [exact Ht|]. intros t' (((Hq & HU' & HO') & Hd) & HP).
          destruct Hd as [(Harm & Hhn' & HQA) | (HAc & HQ0)].
          -- eapply runsToNonDet.runsTo_weaken; [exact (axs_prolI t' HU' HO' Harm Hhn' HQA)|]. intros t'' H'. left. exact H'.
          -- apply runsToNonDet.runsToDone. left. exists 0%nat.
             exact (conj (qqiF_of _ t' Hq (hinone_phase s t' Hhn HP)) HQ0).
    - exact (XSI_weaken s mid _ Hs Hmid).
  Qed.

  Theorem sysinvQOD_log_ok s : SysInvQODC s -> exists j, logOf s = outlog j.
  Proof.
    intros H. destruct (runsTo_existsI s _ (runsTo_LEI s _ H)) as (t & [(k & (_ & HQ)) | (HA & _)] & Hle).
    - destruct HQ as (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & _ & Hlog & _).
      assert (Hle' : LogExt (logOf s) (outlog k)) by (rewrite <- Hlog; exact Hle).
      exact (outlog_suffix k _ Hle').
    - destruct HA as (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & cp & rp & -> & _ & Hlog & _).
      assert (Hle' : LogExt (logOf s) (outlog 0)) by (rewrite <- Hlog; exact Hle).
      exact (outlog_suffix 0%nat _ Hle').
  Qed.
End StepQD11.
Print Assumptions prolA_QOD_okC.
Print Assumptions sysinvQOD_step_ok.
Print Assumptions sysinvQOD_log_ok.
