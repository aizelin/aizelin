(** * (b2-v) : good2L_pre_armedQIF, variante de good2L_pre_armedIF portant QInfoI (c2, point (4)), sans interruption. *)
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
Require Import KChain10 KOutQL.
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

Local Open Scope sep_scope.
Local Notation memT := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

(** Le bon etat suivant [Good2L] quand le processus courant n'est pas le producteur (p0 = 0 interrompu absent) :
    tire de [NextWI] et de [GoodOQIbase] (qui fournit [PmpPc] pour le producteur repris). *)
Lemma good2L_of_next_ne (cs : CS) curp ctxs qs t s' j :
  W2N curp <> 0%nat -> CtxAll (pr_npn imgP) ctxs -> AbsRun imgP cs (cs_of curp ctxs qs) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase j s' -> Good2L imgP cs s'.
Proof.
  intros Hne Hctx Habs HN HB.
  destruct HN as (b_in & h' & curp' & ctxs' & qs' & R' & m & mc & h2 & Ht & (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl & HAb)
                  & Hcur' & _ & _ & Hpc & Hregs).
  destruct HB as (c1 & x1 & q1 & R1 & m1 & mc1 & h1 & Hs1 & _ & _ & _ & _ & _ & HPc1 & _).
  rewrite Hs' in Hs1.
  pose proof (f_equal (fun s => RiscvMachine.getPc (getMachine (mpbase s))) Hs1) as Epc. cbn in Epc.
  pose proof (f_equal (fun s => r_pmpcfg0 (mpcsrs s)) Hs1) as Ecfg. cbn in Ecfg.
  assert (HPmp : PmpPc (RiscvMachine.getPc m) h2).
  { assert (Hcfg : h_pmpcfg0 h2 = h_pmpcfg0 h1) by exact Ecfg.
    unfold PmpPc in *. rewrite Epc, Hcfg. exact HPc1. }
  assert (H0 : forall k, (k < 36)%nat -> nth (36 * 0 + k) ctxs' (bits.of_Z 32 0) = nth (36 * 0 + k) ctxs (bits.of_Z 32 0)) by exact (Hsl Hne).
  assert (HU0 : USt3 (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) (nth (36 * 0 + 1) ctxs' (bits.of_Z 32 0)) (nth (36 * 0 + 8) ctxs' (bits.of_Z 32 0))).
  { rewrite (H0 32%nat ltac:(lia)), (H0 1%nat ltac:(lia)), (H0 8%nat ltac:(lia)).
    exact (proj1 Hctx 0%nat ltac:(rewrite img_npn; lia)). }
  assert (HCall : CtxAll (pr_npn imgP) ctxs').
  { refine (conj _ (proj2 HCI)). intros q Hq.
    destruct (Nat.eq_dec q 0%nat) as [-> | Hq0]; [exact HU0 | exact (proj1 HCI q Hq Hq0)]. }
  assert (HUst : USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)).
  { destruct (Nat.eq_dec (W2N curp') 0%nat) as [E0 | E0].
    - rewrite (Hregs 1 In_sr1), (Hregs 8 In_save_regs_8), Hpc, E0.
      rewrite (USt3_align _ _ _ HU0). exact HU0.
    - exact (Hu E0). }
  exists curp', ctxs', qs', R', m, mc, h2.
  exact (conj Hs' (conj HD' (conj Hpm (conj Hhi (conj Hnp (conj HUst (conj HCall (conj HPmp (AbsRun_trans _ _ _ _ Habs HAb))))))))).
Qed.

Section StepQM.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem good2L_pre_armedQIF (cs : CS) k : forall s, Good2L imgP cs s -> QInfoI k s -> Unch img_mem xs_img2 s -> ArmedS s -> IrqOffI s ->
    runsTo XSI s (PreM (fun s' => ((Good2L imgP cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  (QInfoI k s' \/ QInfoI (S k) s'))).
  Proof.
    intros s Hg HQI HU Harm HO.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & Habs).
    pose proof (Harm curp ctxs qs R m0 mc0 h0 Hs HD) as (HArm & _).
    destruct HArm as (Hc0 & _ & _).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    destruct (Nat.eq_dec (W2N curp) 0%nat) as [Hc | Hne0].
    - (* producteur courant *)
      destruct HA as (py & cp & hv & rp & rv & q0n & q1n & HR & HQ).
      rewrite Hc in HR.
      pose proof HQ as HQ0.
      destruct HQ0 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
      destruct (Q5 Hc) as (n & j & Hpc & HOK & HRW & Hsite & Hpx).
      assert (Hpc2 : RiscvMachine.getPc m0 = pcZ n) by exact Hpc. clear Hpc. rename Hpc2 into Hpc.
      destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
      assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
      { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
      assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                        (RiscvMachine.getLog m0) h0 s0).
      { refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
        refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
        rewrite Hnpc, Hpc. reflexivity. }
      assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                    (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
                                       PW n j (psite n) (RiscvMachine.getRegs mu)))).
      { unfold UT. eapply runsToNonDet.runsTo_weaken;
          [exact (user_ut_cpp_xw (RiscvMachine.getRegs m0) n j (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                    (RiscvMachine.getLog m0) h0 HE0 Hc0 HOK HRW s0 HUst)|].
        intros t (Ha1 & Ha2 & Ha3 & Ha4). refine (conj _ (conj Ha2 (pack_trap h0 n j _ t Ha1 Ha3 Ha4))).
        unfold phase_log. rewrite Hnot. exact Ha1. }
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
        refine (conj (conj (conj (Good2L_of_CycPostI _ cs 0%nat curp ctxs qs _ _ ltac:(rewrite img_npn; lia) ltac:(rewrite img_npn; lia) Hc Habs HC)
                    (conj HUt' Hoff)) (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)))
                    _).
        left. exact (GoodOQIbase_QInfoI _ _ (prod_next k curp ctxs qs R m0 mc0 h0 t t' n j py cp hv rp rv q0n q1n HD Hc HR HQ Hlog Hpc HOK Hsite Hpx (proj2 (proj2 HPt)) Hl HNW)).
      + intros u' b _ Hpc' _ _ _ Ht. exfalso.
        destruct Hpc' as (_ & Hcs & _).
        refine (IrqOffI_not_taken b u' _ Ht).
        destruct HO as (HO1 & HO2).
        exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
    - (* consommateur courant *)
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
        pose proof (cons_next k curp ctxs qs R m0 mc0 h0 t t' HD Hne0 HA Hlog (proj2 (proj2 HPt)) Hl HNW) as Hg.
        assert (HPI : PhaseIso imgP s0 t')
          by exact (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)).
        destruct Hg as [Hg | Hg].
        * refine (conj (conj (conj (good2L_of_next_ne cs curp ctxs qs t t' _ Hne0 Hctx Habs HNW Hg) (conj HUt' Hoff)) HPI) _).
          left. exact (GoodOQIbase_QInfoI _ _ Hg).
        * refine (conj (conj (conj (good2L_of_next_ne cs curp ctxs qs t t' _ Hne0 Hctx Habs HNW Hg) (conj HUt' Hoff)) HPI) _).
          right. exact (GoodOQIbase_QInfoI _ _ Hg).
      + intros u' b _ Hpc' _ _ _ Ht. exfalso.
        destruct Hpc' as (_ & Hcs & _).
        refine (IrqOffI_not_taken b u' _ Ht).
        destruct HO as (HO1 & HO2).
        exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.
End StepQM.

Print Assumptions good2L_of_next_ne.
Print Assumptions good2L_pre_armedQIF.
