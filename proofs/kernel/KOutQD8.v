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
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).
Require Import KChain10 KOutQM KOutQD4 KOutQD5 KOutQD6.

(** * Lot D, étape 3 (khw-d14) : [axs_cons_ok] (tour du consommateur depuis [AXs]).
    Les lemmes de tour de KOutQD4/5 concluent [k \/ S k] (et [GoodXweak] pour le producteur) ; depuis [AXs] (consommateur, [hv = false])
    on veut le même [k], d'où des variantes « exactes » [cons_nextXT0] et [good2L_pre_offXIF0]/[goodIBnL_preXIF0]. *)

Definition tt_t (a : TT) : nat := match a with (t, _, _, _, _, _, _, _) => t end.
Definition tt_hv (a : TT) : bool := match a with (_, _, _, hv, _, _, _, _) => hv end.

(** [AXst] ⇒ [QInfoXT 0] au multiplet [(t, f, cp, f, rp, f, 0, 0)]. *)
Lemma AXst_QInfoXT t s : AXst t s -> exists cp rp, QInfoXT 0%nat (t, false, cp, false, rp, false, 0%nat, 0%nat) s.
Proof.
  intros (Hax & curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Ht).
  destruct Hax as (_ & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h1 & cp & rp & Hs1 & HD1 & Hlog & Hc12 & HR & HX).
  rewrite Hs in Hs1. injection Hs1 as Hm Hmc Hh. subst m1 mc1.
  destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD1) as (E1 & E2 & E3). subst curp1 ctxs1 qs1.
  exists cp, rp. exists curp, ctxs, qs, R, m0, mc0, h0.
  refine (conj Hs (conj HD (conj Hlog _))).
  subst t. refine (conj eq_refl (conj HR _)).
  destruct HX as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
  refine (conj X1 (conj X2 (conj X3 (conj X4 (conj _ (conj _ (conj _ _))))))).
  - intros Hz. exfalso. lia.
  - intros _. destruct X5 as [ (n & j & Hp & Hsi & Hpx) | (n & Hp) ].
    + left. exists n, j. refine (conj Hp (conj _ _)).
      * rewrite Hsi. reflexivity.
      * rewrite Hpx. reflexivity.
    + right. exists n. exact Hp.
  - rewrite X6. reflexivity.
  - rewrite X7. reflexivity.
Qed.

(** Réciproque pour le relais. *)
Lemma QInfoXT_AXsInfo cp rp s : QInfoXT 0%nat (2%nat, false, cp, false, rp, false, 0%nat, 0%nat) s -> AXsInfo s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hlog & Ht & HR & HQ).
  exists curp, ctxs, qs, R, m0, mc0, h0, cp, rp.
  refine (conj Hs (conj HD (conj Hlog (conj _ (conj _ _))))).
  - right. lia.
  - rewrite <- Ht. exact HR.
  - destruct HQ as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8).
    refine (conj X1 (conj X2 (conj X3 (conj X4 (conj _ (conj _ _)))))).
    + destruct (X6 ltac:(lia)) as [ (n & j & Hp & Hsi & Hpx) | (n & Hp) ].
      * left. exists n, j. refine (conj Hp (conj _ _)).
        -- rewrite Hsi. reflexivity.
        -- rewrite Hpx. reflexivity.
      * right. exists n. exact Hp.
    + rewrite X7. reflexivity.
    + rewrite X8. reflexivity.
Qed.

Lemma good2L_of_nextX (cs : CS) curp ctxs qs t s' j a :
  W2N curp <> 0%nat -> CtxAll (pr_npn imgP) ctxs -> AbsRun imgP cs (cs_of curp ctxs qs) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> GoodXbaseT j a s' -> Good2L imgP cs s'.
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

Lemma cons_nextXT0 k curp ctxs qs R m0 mc0 h0 t s' a :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> (W2N curp <> 0)%nat -> AutoXT k curp ctxs qs m0 a -> tt_hv a = false -> RiscvMachine.getLog m0 = outlog k ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp s' -> GoodXbaseT k (nxt a) s'.
Proof.
  intros HD Hne HA Hhv0 Hlog HQt Hl HN HX.
  assert (Hnot3 : forall pc, pc <> pcZ 0x3068 -> Utility.reg_eqb pc (pcZ 0x3068) = false).
  { intros pc Hne'. cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN].
    destruct (Zmod.eqb pc (pcZ 0x3068)) eqn:E; [|reflexivity].
    exfalso. apply Hne'. exact (proj1 (Zmod.eqb_eq _ _) E). }
  assert (Hl0 : forall pc0 : word, pc0 <> pcZ 0x3068 -> RiscvMachine.getPc m0 = pc0 -> logOf s' = outlog k).
  { intros pc0 Hne' Hpc. rewrite Hl, Hlog, Hpc. unfold phase_log. rewrite (Hnot3 _ Hne'). reflexivity. }
  destruct a as [ [ [ [ [ [ [t0 py] cp] hv] rp] rv] q0n] q1n]. destruct HA as (Ht0 & HR & HQ). subst t0. cbn [tt_hv] in Hhv0. subst hv.
  destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & Hrvf & Hq0z).
  pose proof HQ as HQ0.
  destruct HQ0 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  assert (Hcur3 : (W2N curp = 1%nat \/ W2N curp = 2%nat)%nat) by lia.
  destruct Hcur3 as [Hc | Hc].
  - rewrite Hc in HR.
    destruct (Z.eq_dec cp 0x3068) as [Hcp | Hcp].
    + subst cp.
      pose proof (case_XH k curp ctxs qs R m0 mc0 h0 t s' py false rp rv q0n q1n HD Hc HR HQ Hlog HQt Hl HN) as Hg.
      cbn [b2n] in Hg. rewrite Nat.add_0_r in Hg. exact Hg.
    + destruct (Q1 Hc) as (Hpc0 & _).
      assert (Hnot : RiscvMachine.getPc m0 <> pcZ 0x3068).
      { rewrite Hpc0. apply pcZ_neq; destruct Hcp3 as [E | [E | E] ]; lia. }
      refine (case_XR k curp ctxs qs R m0 mc0 h0 t s' py cp false rp rv q0n q1n HD Hc HR Hcp HQ HQt _ HN).
      refine (Hl0 _ _ eq_refl). exact Hnot.
  - rewrite Hc in HR.
    destruct (Q3 Hc) as (Hpc0 & _).
    assert (Hnot : RiscvMachine.getPc m0 <> pcZ 0x3068).
    { rewrite Hpc0. apply pcZ_neq; destruct HP3 as [E | [E | E] ]; lia. }
    destruct (Z.eq_dec rp 0x1C10) as [Hrp | Hrp]; [ destruct rv eqn:Hrv | ].
    + subst rp. refine (case_XRS k curp ctxs qs R m0 mc0 h0 t s' py cp false q0n q1n HD Hc HR HQ HQt _ HN HX).
      refine (Hl0 _ _ eq_refl). exact Hnot.
    + refine (case_XRR k curp ctxs qs R m0 mc0 h0 t s' py cp false rp false q0n q1n HD Hc HR (or_intror eq_refl) HQ HQt _ HN HX).
      refine (Hl0 _ _ eq_refl). exact Hnot.
    + refine (case_XRR k curp ctxs qs R m0 mc0 h0 t s' py cp false rp rv q0n q1n HD Hc HR (or_introl Hrp) HQ HQt _ HN HX).
      refine (Hl0 _ _ eq_refl). exact Hnot.
Qed.

Lemma nxt_shape1 cp rp : exists cp', nxt (1%nat, false, cp, false, rp, false, 0%nat, 0%nat) = (2%nat, false, cp', false, rp, false, 0%nat, 0%nat).
Proof. cbn [nxt]. destruct (Z.eqb cp 0x3068); eexists; reflexivity. Qed.

Lemma mkAXst2 cp rp s' : QQLF cs_img s' -> HiNone s' -> QInfoXT 0%nat (2%nat, false, cp, false, rp, false, 0%nat, 0%nat) s' -> AXst 2%nat s'.
Proof.
  intros Hq Hh HQ. pose proof HQ as HQ0.
  destruct HQ0 as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hlog & Ht & _).
  refine (conj (conj (qqiF_of _ s' Hq Hh) (QInfoXT_AXsInfo cp rp s' HQ)) _).
  exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj HD (eq_sym Ht))).
Qed.

Section StepQD8.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** Analogue de [KHwOutQ.good2L_pre_offQIF] sur [QInfoXT], branche consommateur ([tt_t a <> 0], [hv = false]) ; [k] exact. *)
  Theorem good2L_pre_offXIF (cs : CS) k a : forall s, Good2L imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s ->
    tt_t a <> 0%nat -> tt_hv a = false ->
    runsTo XSI s (PreM (fun s' => ((Good2L imgP cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\ QInfoXT k (nxt a) s')).
  Proof.     intros s Hg HQI HU HO Hnz Hhv.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & Habs).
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
        exact (GoodXbaseT_QInfoXT _ _ _ Hg).
      + intros u' b _ Hpc' _ _ _ Ht. exfalso.
        destruct Hpc' as (_ & Hcs & _).
        refine (IrqOffI_not_taken b u' _ Ht).
        destruct HO as (HO1 & HO2).
        exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.

  Theorem goodIBnL_preXIF0 (cs : CS) k a : forall s, GoodIBnLF imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s ->
    tt_hv a = false ->
    runsTo XSI s (PreM (fun s' => (((GoodIBnLF imgP cs s' \/ GoodIBrLF imgP cs s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  QInfoXT k (nxt a) s')).
  Proof. intros s Hg HQI HU HO Hhv.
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
      exact (GoodXbaseT_QInfoXT _ _ _ Hg).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.

  (** [GoodIBrLF] avec un processus courant non nul est impossible. *)
  Lemma goodIBrLF_curp0 (cs : CS) k a s : GoodIBrLF imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s -> HiNone s -> tt_t a <> 0%nat -> False.
  Proof.
    intros Hg HQI HU HO Hhn Hnz.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hcurp & Hres & Habs & Hf).
    destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & Hp0 & Hctx & Hcfg & Hpend & HCKb & Hmeie).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    destruct Hres as (_ & Herase & Hrg & Hpcr & Hnpcr).
    cbn [mpbase getMachine] in Hpcr.
    destruct Hpmpu as (Hcu & _).
    assert (Hc0 : h_pmpcfg0 h0 = cfgP0).
    { pose proof HD as HD0. cbv [Dyn imgP] in HD0.
      destruct HD0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Hcd & _)).
      rewrite Hcd, Hcurp, <- Hcu. exact Hf. }
    pose proof (snip_P0 _ (eq_trans (eq_sym Hcu) Hf)) as Hz.
    pose proof (proj2 Hctx p0 Hp0) as Hpc0. unfold PcCfg in Hpc0. rewrite Hz in Hpc0.
    pose proof (pccfg_P0 _ Hpc0) as Hxr.
    pose proof (Zmod.unsigned_range (nth (36 * p0 + 32) ctxs (bits.of_Z 32 0))) as Hxr2.
    change (2 ^ 32) with 4294967296 in Hxr2.
    pose proof (land4_ge (Zmod.unsigned (nth (36 * p0 + 32) ctxs (bits.of_Z 32 0))) ltac:(lia)) as Hland.
    assert (Hpcm : Zmod.unsigned (RiscvMachine.getPc m0) = Z.land (Zmod.unsigned (nth (36 * p0 + 32) ctxs (bits.of_Z 32 0))) (-4)).
    { rewrite <- Hpcr, Hpcu. apply unsigned_ZToReg32. lia. }
    destruct a as [ [ [ [ [ [ [t0 py] cp] hv] rp] rv] q0n] q1n]. destruct HA as (Ht0 & HR & HQ). subst t0. cbn [tt_t] in Hnz.
    destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & Hrvf & Hq0z).
    pose proof HQ as HQ0.
    destruct HQ0 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
    assert (Hc : W2N curp = 0%nat).
    { destruct (Nat.eq_dec (W2N curp) 0%nat) as [E | E]; [exact E|].
      exfalso.
      assert (Hcur12 : (W2N curp = 1%nat \/ W2N curp = 2%nat)%nat) by lia.
      destruct Hcur12 as [Hc1 | Hc2].
      - destruct (Q1 Hc1) as (Hpc1 & _). pose proof (eq_trans (f_equal Zmod.unsigned (eq_sym Hpc1)) Hpcm) as Hpcm'. clear Hpcm. rename Hpcm' into Hpcm. unfold pcZ in Hpcm.
        rewrite unsigned_ZToReg32 in Hpcm by (destruct Hcp3 as [E3 | [E3 | E3] ]; lia).
        destruct Hcp3 as [E3 | [E3 | E3] ]; lia.
      - pose proof (proj1 (Q3 Hc2)) as Hpc2. pose proof (eq_trans (f_equal Zmod.unsigned (eq_sym Hpc2)) Hpcm) as Hpcm'. clear Hpcm. rename Hpcm' into Hpcm. unfold pcZ in Hpcm.
        rewrite unsigned_ZToReg32 in Hpcm by (destruct HP3 as [E3 | [E3 | E3] ]; lia).
        destruct HP3 as [E3 | [E3 | E3] ]; lia. }
    exact (Hnz Hc).
  Qed.

  Theorem axs_cons_ok s : AXst 1%nat s ->
    runsTo XSI s (PreM (fun s' => AXst 2%nat s' /\ PhaseIso imgP s s')).
  Proof.
    intros H1. destruct (AXst_QInfoXT 1%nat s H1) as (cp & rp & HQ).
    destruct H1 as ((Hqq & _) & _). destruct Hqq as (Hq & Hhn & _).
    destruct (nxt_shape1 cp rp) as (cp' & Esh).
    assert (Hfin : forall t, QQLF cs_img t -> PhaseIso imgP s t -> QInfoXT 0%nat (nxt (1%nat, false, cp, false, rp, false, 0%nat, 0%nat)) t ->
                       AXst 2%nat t /\ PhaseIso imgP s t).
    { intros t Ht HP HQt. rewrite Esh in HQt. exact (conj (mkAXst2 cp' rp t Ht (hinone_phase s t Hhn HP) HQt) HP). }
    destruct Hq as [(Hg & HU & HO) | ([Hg | Hg] & HU & HO)].
    - eapply pre_weaken; [ | exact (good2L_pre_offXIF cs_img 0%nat _ s Hg HQ HU HO ltac:(cbn; discriminate) eq_refl)].
      intros t ((H1 & HP) & HQ'). exact (Hfin t (or_introl H1) HP HQ').
    - eapply pre_weaken; [ | exact (goodIBnL_preXIF0 cs_img 0%nat _ s Hg HQ HU HO eq_refl)].
      intros t ((H1 & HP) & HQ'). exact (Hfin t (or_intror H1) HP HQ').
    - exfalso. exact (goodIBrLF_curp0 cs_img 0%nat _ s Hg HQ HU HO Hhn ltac:(cbn; discriminate)).
  Qed.
End StepQD8.

