(** * (b2-ii) : branche d interruption de l automate [AutoQI] (c2, point (4)). *)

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
Require Import KOutQS KOutQT.
Require Import KOutQI.
Require Import KOutQJ KOut.
Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

Section GenW.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).

  Definition IrqBody (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word))
    (sl sf : MPrivMachine) (curp' : word) (ctxs' : list word) (qs' : list (list word * list word)) R' m mc h2 : Prop :=
      sf = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn P curp' ctxs' qs' R' m mc h2 /\
      PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
      RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
      (W2N curp' <> W2N curp -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)) /\
      CtxAllI (pr_npn P) (W2N curp) ctxs' /\ PmpPc (RiscvMachine.getPc m) h2 /\
      AbsRun P (cs_of curp ctxs qs) (cs_of curp' ctxs' qs') /\
      W2N curp' = ((W2N curp + 1) mod pr_npn P)%nat /\
      RiscvMachine.getPc (getMachine (mpbase sl)) = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp + 32) ctxs' (bits.of_Z 32 0))) (-4)) /\
      (forall r, In r save_regs -> getReg (RiscvMachine.getRegs (getMachine (mpbase sl))) r = nth (36 * W2N curp + Z.to_nat r) ctxs' (bits.of_Z 32 0)) /\
      getReg (RiscvMachine.getRegs (getMachine (mpbase sl))) 2 = nth (36 * W2N curp + 2) ctxs' (bits.of_Z 32 0) /\
      RiscvMachine.getLog m = RiscvMachine.getLog (getMachine (mpbase sl)) /\ IrqOffI sf /\
      (forall x, ~ KFoot P curp ctxs qs x -> map.get (RiscvMachine.getMem (getMachine (mpbase sl))) x <> None ->
         map.get (RiscvMachine.getMem m) x = map.get (RiscvMachine.getMem (getMachine (mpbase sl))) x) /\
      (forall x : word,
         (forall curp2 ctxs2 qs2, length ctxs2 = (36 * pr_npn P)%nat -> length qs2 = pr_nen P ->
            (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) -> ~ KFoot P curp2 ctxs2 qs2 x) ->
         map.get (RiscvMachine.getMem m) x <> None -> map.get (RiscvMachine.getMem (getMachine (mpbase sl))) x <> None) /\
      W0Same (pr_npn P) ctxs ctxs' /\ CsrKeepN (mpcsrs sl) (mpcsrs sf).

  (** Faits du contrat de [autoQI_irq] : contexte du processus interrompu = pc et registres de [sl] ; contextes des autres
      inchangés ; file 0 inchangée ; le processus repris prend son pc et son a1 de son contexte. *)
  Definition IrqExtra (curp : word) (ctxs : list word) (qs : list (list word * list word)) (sl : MPrivMachine)
    (curp' : word) (ctxs' : list word) (qs' : list (list word * list word)) (m : RiscvMachine.RiscvMachine) : Prop :=
    ctxw ctxs' (W2N curp) 32 = RiscvMachine.getPc (getMachine (mpbase sl)) /\
    (forall q k, q <> W2N curp -> (k < 36)%nat -> ctxw ctxs' q k = ctxw ctxs q k) /\
    q0of qs' = q0of qs /\ q1of qs' = q1of qs /\
    (W2N curp' <> W2N curp ->
       RiscvMachine.getPc m = ctxw ctxs' (W2N curp') 32 /\ getReg (RiscvMachine.getRegs m) 11 = ctxw ctxs' (W2N curp') 11).

  Definition IrqPostGW (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word))
    (sl sf : MPrivMachine) : Prop :=
    exists curp' ctxs' qs' R' m mc h2,
      IrqBody P curp ctxs qs sl sf curp' ctxs' qs' R' m mc h2 /\ IrqExtra curp ctxs qs sl curp' ctxs' qs' m.

  Definition KSafeGIW (P : Params) : Prop :=
    forall curp ctxs qs R m0 mc0 h0 sl,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs -> UHi (RiscvMachine.getMem m0) ->
      PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      AlPc sl -> PmpPc (RiscvMachine.getPc (getMachine (mpbase sl))) h0 ->
      RT (irq_entry sl) (IrqPostGW P curp ctxs qs sl).

  Section KSafeGIW.
    Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

    Lemma ksafeGIW_of_dom (P : Params) : Stat2 P ->
      (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
         (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
         Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                      (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                      (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                      (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
      KSafeGIW P.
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
                  curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf HS2c HD0 Hpmp (CtxAll_CtxAllI _ _ _ Hctx) Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE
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

  End KSafeGIW.
End GenW.

Theorem ksafeGIW_img : KSafeGIW imgP.
Proof.
  refine (ksafeGIW_of_dom imgP (stat2_img E_pcode_ex) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.

(** Raccord : le contrat de [autoQI_irq] est rempli par [IrqPostGW] pour le producteur (processus 0, N = 3). *)
Theorem irq_post_autoQI k curp ctxs qs sl sf curp' ctxs' qs' R' m mc h2 :
  AutoQI k curp ctxs qs (getMachine (mpbase sl)) -> W2N curp = 0%nat ->
  IrqBody imgP curp ctxs qs sl sf curp' ctxs' qs' R' m mc h2 -> IrqExtra curp ctxs qs sl curp' ctxs' qs' m ->
  AutoQI k curp' ctxs' qs' m.
Proof.
  intros HA H0 HB (E1 & E2 & E3 & E3b & E4).
  destruct HB as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hcp & _ & Hsv & _).
  assert (Hn3 : pr_npn imgP = 3%nat) by reflexivity.
  rewrite Hn3, H0 in Hcp. change ((0 + 1) mod 3)%nat with 1%nat in Hcp.
  rewrite H0 in E1, E2, E4, Hsv.
  destruct (E4 ltac:(lia)) as (Hpc & Hr11). rewrite Hcp in Hpc, Hr11.
  refine (autoQI_irq k curp ctxs qs (getMachine (mpbase sl)) curp' ctxs' qs' m HA H0 Hcp E1 _ _ _ _ E3 E3b _ Hpc Hr11).
  - intros r Hr. rewrite (Hsv r Hr). unfold ctxw. rewrite Nat.mul_0_r. reflexivity.
  - rewrite (E2 1%nat 32%nat ltac:(lia) ltac:(lia)). reflexivity.
  - rewrite (E2 1%nat 11%nat ltac:(lia) ltac:(lia)). reflexivity.
  - rewrite (E2 2%nat 32%nat ltac:(lia) ltac:(lia)). reflexivity.
  - rewrite (E2 2%nat 11%nat ltac:(lia) ltac:(lia)). reflexivity.
Qed.

Print Assumptions ksafeGIW_img.
Print Assumptions irq_post_autoQI.
