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
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).
Require Import KOutQD4.
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

(** * Lot D, étape 2 (fin) : le pas de [goodIBnL_preQIF]/[goodIBL_res_preQIF] sur [QInfoX].
    La branche irq est exclue par [IrqOffI] (comme dans KOutQL). *)

Definition QInfoX (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    RiscvMachine.getLog m0 = outlog k /\ AutoXI k curp ctxs qs m0.

Lemma GoodXbase_QInfoX k s : GoodXbase k s -> QInfoX k s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & _ & _ & _ & _ & _ & _ & Hl & HA).
  exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj HD (conj Hl HA))).
Qed.

(** Variante avec multiplet nommé (lien d'arrivée [nxt], cf. [GoodXbaseT] de KOutQD4). *)
Definition QInfoXT (k : nat) (a : TT) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    RiscvMachine.getLog m0 = outlog k /\ AutoXT k curp ctxs qs m0 a.

Lemma GoodXbaseT_QInfoXT k a s : GoodXbaseT k a s -> QInfoXT k a s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & _ & _ & _ & _ & _ & _ & Hl & HA).
  exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj HD (conj Hl HA))).
Qed.

Lemma AutoXT_AutoXI k curp ctxs qs m0 a : AutoXT k curp ctxs qs m0 a -> AutoXI k curp ctxs qs m0.
Proof.
  destruct a as [ [ [ [ [ [ [t py] cp] hv] rp] rv] q0n] q1n]. intros (Ht & HR & HQ). subst t.
  exists py, cp, hv, rp, rv, q0n, q1n. exact (conj HR HQ).
Qed.

Section P0X.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).

  Lemma p0_zero_nX k curp ctxs qs m0 p0 hu :
    AutoXI k curp ctxs qs m0 -> (p0 < 3)%nat -> W2N curp <> p0 -> h_pmpcfg0 hu = cfgP0 ->
    PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0)))) hu ->
    PcCfg (nth (36 * p0) ctxs (bits.of_Z 32 0)) (nth (36 * p0 + 32) ctxs (bits.of_Z 32 0)) -> p0 = 0%nat.
  Proof.
    intros (py & cp & hv & rp & rv & q0n & q1n & HR & HQ) Hp0 Hne Hf (Hcfg & _) Hpc.
    rewrite Hf in Hcfg.
    destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & Hq0n & Hq1n & Hcp3 & HP3 & _).
    destruct HQ as (_ & Q2 & _ & Q4 & _).
    unfold cfg_of_snip in Hcfg.
    unfold PcCfg, SnipPc in Hpc.
    assert (Hz : Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0)) = 0x60).
    { destruct (Z.eqb_spec (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0))) 0x60) as [E | E]; [exact E|].
      exfalso. destruct (Z.eqb_spec (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0))) 0x7C0) as [E2 | E2];
        vm_compute in Hcfg; discriminate. }
    rewrite Hz in Hpc. destruct Hpc as (H1 & H2 & H3).
    destruct p0 as [ | [ | [ | p0 ] ] ]; [reflexivity | | | exfalso; lia].
    - exfalso. pose proof (proj1 (Q2 Hne)) as E. unfold ctxw in E. cbn [Nat.mul Nat.add] in E, H1, H2, H3.
      rewrite E in H1, H2, H3. unfold pcZ in H1, H2, H3.
      destruct Hcp3 as [E3 | [E3 | E3] ]; rewrite E3 in H1, H2, H3; rewrite unsigned_ZToReg32 in H1, H2, H3 by lia; lia.
    - exfalso. pose proof (proj1 (Q4 Hne)) as E. unfold ctxw in E. cbn [Nat.mul Nat.add] in E, H1, H2, H3.
      rewrite E in H1, H2, H3. unfold pcZ in H1, H2, H3.
      destruct HP3 as [E3 | [E3 | E3] ]; rewrite E3 in H1, H2, H3; rewrite unsigned_ZToReg32 in H1, H2, H3 by lia; lia.
  Qed.
End P0X.

Lemma RchX_P py cp hv rp rv q0n q1n : RchX 0%nat py cp hv rp rv q0n q1n ->
  RchX 1%nat (negb py) cp hv rp rv (if py then q0n else 1%nat) q1n.
Proof.
  intros H. pose proof (RchX_nxt (0%nat, py, cp, hv, rp, rv, q0n, q1n) H) as H'. cbn [nxt] in H'. apply in_app_or in H'. exact H'.
Qed.

Lemma case_XPY k curp ctxs qs R m0 mc0 h0 t s' n j cp hv rp rv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 0%nat -> RchX 0%nat true cp hv rp rv q0n q1n ->
  QIfldX k curp ctxs qs m0 true cp hv rp rv q0n q1n -> psite n = 0x2094 -> px8 n j = ic (pidx k hv q1n rv q0n) -> 0 <= j <= 19 ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodXbaseT k (nxt (W2N curp, true, cp, hv, rp, rv, q0n, q1n)) s'.
Proof.
  intros HD Hc HR HQ Hps Hpx Hjr (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & Hq1n & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q2 ltac:(lia)) as (Hc1 & Hr1). destruct (Q4 ltac:(lia)) as (Hc2 & Hr2).
  destruct (nextwi_digestW (PW n j) curp ctxs qs R m0 mc0 h0 t s' HD
    (ex_intro _ mu (ex_intro _ mcu (ex_intro _ (psite n) (conj HTS (conj Hpcu HPW))))) HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  destruct HV as (HVp & HV8 & HVs & HVy). subst pcE.
  destruct (HVy Hps) as (H17 & _).
  pose proof HV8 as HY. rewrite (px8_of_psite n j Hps) in HY.
  rewrite Hps in HE32.
  pre_case HEs Hregs.
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_yield E 0 (eq_trans E17 H17)) in Hag.
  destruct (agree_yield ctxs' E qs' qs 0 Hag) as (Hq0' & Hq1' & Hloc).
  pose proof (saved_slot0 E ctxs' r Hkeep (Hloc 0%nat ltac:(lia)) HEs) as Hs0.
  assert (H32' : ctxw ctxs' 0 32 = pcZ 0x2098) by (rewrite H32, HE32; try reflexivity).
  assert (HR1 : getReg r 1 = pcZ 0x206c).
  { pose proof (proj1 (HCA Hc) 0%nat ltac:(rewrite img_npn; lia)) as HU.
    change (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) with (ctxw ctxs' 0 32) in HU.
    rewrite H32' in HU. pose proof (ust_2098 _ _ HU) as HRA.
    exact (eq_trans (eq_sym (Hs0 1 In_sr1)) HRA). }
  subst s'.
  match goal with |- GoodXbaseT _ ?a0 _ => refine (mk_goodXT (a := a0) k curp' ctxs' qs' R' m mc h2 false cp hv rp rv q0n q1n HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _ ltac:(lkX Hc Hcur')) end.
  - rewrite Hcur'. exact (RchX_P true cp hv rp rv q0n q1n HR).
  - refine (QIX_c1 k curp' ctxs' qs' m false cp hv rp rv q0n q1n Hcur' _ _ _ _ _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. exact (al_cp cp Hcp3).
    + intros Hcp. rewrite R11, Hcur'. exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. try reflexivity.
    + intros Hrp. exact (eq_trans (Hloc 2%nat ltac:(lia)) (eq_trans (HEo 2%nat 11%nat ltac:(lia) ltac:(lia)) (Hr2 Hrp))).
    + left. exists 0x2098, j.
      refine (conj (pctxw_saved 0x2098 j ctxs' r H32' Hs0 (pok_2098 _ _ Hjr HY) (prodregsw_2098 r j HR1)) (conj psite_2098 _)).
      exact (eq_trans (px8_2098 j) (eq_trans (eq_sym (px8_of_psite n j Hps)) Hpx)).
    + rewrite Hq0'. exact Q7.
    + rewrite Hq1'. exact Q8.
Qed.

Lemma case_XPS k curp ctxs qs R m0 mc0 h0 t s' n j cp hv rp rv q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 0%nat -> RchX 0%nat false cp hv rp rv 0%nat q1n ->
  QIfldX k curp ctxs qs m0 false cp hv rp rv 0%nat q1n -> psite n = 0x2074 -> px8 n j = ic (pidx k hv q1n rv 0%nat) ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodXbaseT k (nxt (W2N curp, false, cp, hv, rp, rv, 0%nat, q1n)) s'.
Proof.
  intros HD Hc HR HQ Hps Hpx (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & Hq1n & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q2 ltac:(lia)) as (Hc1 & Hr1). destruct (Q4 ltac:(lia)) as (Hc2 & Hr2).
  destruct (nextwi_digestW (PW n j) curp ctxs qs R m0 mc0 h0 t s' HD
    (ex_intro _ mu (ex_intro _ mcu (ex_intro _ (psite n) (conj HTS (conj Hpcu HPW))))) HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  destruct HV as (HVp & HV8 & HVs & HVy). subst pcE.
  destruct (HVs Hps) as ((H17 & _) & HSV).
  pose proof HV8 as HY. rewrite Hpx in HY.
  rewrite Hpx in HSV. unfold SendV in HSV. destruct HSV as (H8 & H10 & H11).
  rewrite Hps in HE32.
  pre_case HEs Hregs.
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_send E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  destruct (agree_send ctxs' E qs' qs Hag Q7) as (Hq0' & Hq1' & Hloc).
  pose proof (saved_slot0 E ctxs' r Hkeep (Hloc 0%nat ltac:(lia)) HEs) as Hs0.
  assert (H32' : ctxw ctxs' 0 32 = pcZ 0x2078) by (rewrite H32, HE32; try reflexivity).
  assert (HR1 : getReg r 1 = pcZ 0x2048).
  { pose proof (proj1 (HCA Hc) 0%nat ltac:(rewrite img_npn; lia)) as HU.
    change (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) with (ctxw ctxs' 0 32) in HU.
    rewrite H32' in HU. pose proof (ust_2078 _ _ HU) as HRA.
    exact (eq_trans (eq_sym (Hs0 1 In_sr1)) HRA). }
  subst s'.
  match goal with |- GoodXbaseT _ ?a0 _ => refine (mk_goodXT (a := a0) k curp' ctxs' qs' R' m mc h2 true cp hv rp rv 1%nat q1n HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _ ltac:(lkX Hc Hcur')) end.
  - rewrite Hcur'. exact (RchX_P false cp hv rp rv 0%nat q1n HR).
  - refine (QIX_c1 k curp' ctxs' qs' m true cp hv rp rv 1%nat q1n Hcur' _ _ _ _ _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. exact (al_cp cp Hcp3).
    + intros Hcp. rewrite R11, Hcur'. exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. try reflexivity.
    + intros Hrp. exact (eq_trans (Hloc 2%nat ltac:(lia)) (eq_trans (HEo 2%nat 11%nat ltac:(lia) ltac:(lia)) (Hr2 Hrp))).
    + left. exists 0x2078, (ic (pidx k hv q1n rv 0%nat)).
      refine (conj (pctxw_saved 0x2078 _ ctxs' r H32' Hs0 (pok_2078 _ _ (ic_rng _) HY) (prodregsw_2078 r _ HR1)) (conj psite_2078 _)).
      rewrite px8_2078, nextz_mod. apply ic_cong. cbv [pidx]; lia.
    + rewrite Hq0'. cbv [q0cont]. f_equal. refine (eq_trans E11 (eq_trans H11 _)). apply msgw_ic_cong. cbv [pidx]; lia.
    + rewrite Hq1'. exact Q8.
Qed.

Lemma prod_nextX k curp ctxs qs R m0 mc0 h0 t s' n j py cp hv rp rv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 0%nat -> RchX 0%nat py cp hv rp rv q0n q1n ->
  QIfldX k curp ctxs qs m0 py cp hv rp rv q0n q1n -> RiscvMachine.getLog m0 = outlog k ->
  RiscvMachine.getPc m0 = pcZ n -> ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j ->
  psite n = siteI py -> px8 n j = ic (pidx k hv q1n rv q0n) ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\ PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> GoodXbaseT k (nxt (W2N curp, py, cp, hv, rp, rv, q0n, q1n)) s'.
Proof.
  intros HD Hc HR HQ Hlog Hpc HOK Hsite Hpx HQt Hl HN.
  destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
  assert (Hnotn : pcZ n <> pcZ 0x3068) by (apply pcZ_neq; lia).
  assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
  { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
  assert (Hl0 : logOf s' = outlog k).
  { rewrite Hl, Hlog. unfold phase_log. rewrite Hnot. reflexivity. }
  destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & Hrvf & Hq0z).
  destruct py.
  - assert (Hps : psite n = 0x2094) by exact Hsite.
    exact (case_XPY k curp ctxs qs R m0 mc0 h0 t s' n j cp hv rp rv q0n q1n HD Hc HR HQ Hps Hpx Hjr HQt Hl0 HN).
  - assert (Hps : psite n = 0x2074) by exact Hsite.
    pose proof (Hq0z eq_refl eq_refl) as Hqn0. subst q0n.
    exact (case_XPS k curp ctxs qs R m0 mc0 h0 t s' n j cp hv rp rv q1n HD Hc HR HQ Hps Hpx HQt Hl0 HN).
Qed.

Section StepQD5.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem goodIBnL_preXIF (cs : CS) k a : forall s, GoodIBnLF imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s ->
    runsTo XSI s (PreM (fun s' => (((GoodIBnLF imgP cs s' \/ GoodIBrLF imgP cs s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  (QInfoXT k (nxt a) s' \/ QInfoXT (S k) (nxt a) s'))).
  Proof.
    intros s Hg HQI HU HO.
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
      pose proof (cons_nextXT k curp ctxs qs R m0 mc0 h0 t t' a HD Hne0 HA Hlog (proj2 (proj2 HPt)) Hl HNW HX2) as [Hg | Hg].
      + left. exact (GoodXbaseT_QInfoXT _ _ _ Hg).
      + right. exact (GoodXbaseT_QInfoXT _ _ _ Hg).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.

  (** Forme faible de [GoodXbase] (sans [AutoXI]) : après un producteur sauvé en 0x2078 avec [px8 = 0], le lien [px8 = ic (pidx ...)] n'est pas garanti. *)
  Definition GoodXweak (k : nat) (s : MPrivMachine) : Prop :=
    exists curp ctxs qs R m0 mc0 h0,
      s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
      PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
      CtxAllI (pr_npn imgP) 0%nat ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
      (W2N curp <> 0%nat -> USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8)) /\
      RiscvMachine.getLog m0 = outlog k.

  Lemma nextwi_weak k curp ctxs qs t s' :
    W2N curp = 0%nat -> logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodXweak k s'.
  Proof.
    intros Hc Hl (b_in & h' & curp' & ctxs' & qs' & R' & m & mc & h2 & Ht & (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl & Habs) & Hq' & _).
    rewrite img_npn, Hc in Hq'.
    assert (Hne : W2N curp' <> 0%nat) by (change ((0 + 1) mod 3)%nat with 1%nat in Hq'; lia).
    exists curp', ctxs', qs', R', m, mc, h2.
    refine (conj Hs' (conj HD' (conj Hpm (conj Hhi (conj Hnp (conj HCI (conj (Hpp Hne) (conj Hu _)))))))).
    rewrite <- Hl, Hs'. reflexivity.
  Qed.

  #[local] Existing Instance Words32Naive.
  Theorem goodIBL_res_preXIF (cs : CS) k a : forall s, GoodIBrLF imgP cs s -> QInfoXT k a s -> Unch img_mem xs_img2 s -> IrqOffI s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => ((Good2L imgP cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  (QInfoXT k (nxt a) s' \/ QInfoXT (S k) (nxt a) s' \/ GoodXweak k s'))).
  Proof.
    intros s Hg HQI HU HO Hhn.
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
    destruct a as [ [ [ [ [ [ [t0 py] cp] hv] rp] rv] q0n] q1n]. destruct HA as (Ht0 & HR & HQ). subst t0.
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
    assert (Hp00 : p0 = 0%nat) by lia.
    rewrite Hp00 in Hctx, Hp0, Hcurp.
    rewrite Hc in HR.
    destruct (Q5 Hc) as [(n & j & Hpc & HOK & HRW & Hsite & Hpx) | (n & regs & Hpc & Hpl & Hregs & Hag & Hsp)].
    2: {
      assert (Hpc2 : RiscvMachine.getPc m0 = pcZ n) by exact Hpc. clear Hpc. rename Hpc2 into Hpc.
      assert (Hrg0 : ProlRegs n (RiscvMachine.getRegs m0)).
      { destruct Hregs as (Pa & Pb). split; intros E; [exact (eq_trans (eq_sym Hsp) (Pa E)) | exact (eq_trans (eq_sym Hsp) (Pb E))]. }
      pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
      assert (HEc : UEnv cfgP0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) h0) by (rewrite <- Hc0; exact HE0).
      pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
      set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
      assert (Hnn : NN s0) by exact Hnpc.
      pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
      assert (Hnr : 0x2000 <= n <= 0x202c) by (unfold ProlPc in Hpl; lia).
      assert (Hal : AlPc s0).
      { unfold AlPc. cbn [mpbase getMachine s0]. rewrite Hpc.
        destruct Hpl as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ]; vm_compute; reflexivity. }
      assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
      { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
      assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                        (RiscvMachine.getLog m0) h0 s0).
      { refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
        refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
        rewrite Hnpc, Hpc. reflexivity. }
      assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t)).
      { unfold UT. eapply runsToNonDet.runsTo_weaken;
          [ exact (prol_run n (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                     (RiscvMachine.getLog m0) h0 HEc Hpl Hrg0 s0 HUst) | ].
        intros t Hq.
        assert (Htany : TrapAny (RiscvMachine.getLog m0) h0 t).
        { refine (TrapAt_any _ _ _ _ _ _ Hq (fun m x H => eq_rect _ (fun c => UEnv c m x h0) H _ (eq_sym Hc0)) _ _).
          - intros r Hr'. left. exact (conj eq_refl (proj1 Hr')).
          - apply cfgpc0; [lia | exact Hc0]. }
        unfold phase_log. rewrite Hnot. exact Htany. }
      pose proof (UT_rel _ s0 _ eq_refl Hprot (StConf_of_hw h0 Hpmp) Hhn HUT) as HUTr.
      refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
                (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
                eq_refl eq_refl Hprot HU Hnn Hal HUTr _ _ _).
      - intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
      - intros sl t HPC HTS HTA HPt HUt.
        destruct HPt as (_ & HRel).
        pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp Hctx HPC HTS HTA) as HRT.
        apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
        refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
        intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
        apply runsToNonDet.runsToDone.
        assert (Hl0 : logOf t' = outlog k) by (rewrite Hl; unfold phase_log; rewrite Hnot; exact Hlog).
        refine (conj (conj (conj (Good2L_of_CycPostI _ cs 0%nat curp ctxs qs _ _ ltac:(rewrite img_npn; lia) Hp0 Hcurp Habs HC)
                    (conj HUt' Hoff))
                    (phiso_of imgP s0 t t' (fun x Hown => proj2 HRel x Hown) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)))
                    _).
        right. right. exact (nextwi_weak k curp ctxs qs t t' Hc Hl0 HNW).
      - intros u' b _ Hpc' _ _ _ Ht. exfalso.
        destruct Hpc' as (_ & Hcs & _).
        refine (IrqOffI_not_taken b u' _ Ht).
        destruct HO as (HO1 & HO2).
        exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
    }
    assert (Hpc2 : RiscvMachine.getPc m0 = pcZ n) by exact Hpc. clear Hpc. rename Hpc2 into Hpc.
    destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
    pose proof (ProdPcOK_al _ _ _ HOK) as Hnal.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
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
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { unfold AlPc. cbn [mpbase getMachine s0]. rewrite Hpc. unfold pcZ.
      rewrite unsigned_ZToReg32 by lia.
      pose proof (Z.land_ones n 2 ltac:(lia)) as Hl. change (Z.ones 2) with 3 in Hl.
      change (2 ^ 2) with 4 in Hl. rewrite Hnal in Hl. lia. }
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
      refine (conj (conj (conj (Good2L_of_CycPostI _ cs 0%nat curp ctxs qs _ _ ltac:(rewrite img_npn; lia) Hp0 Hcurp Habs HC)
                  (conj HUt' Hoff)) (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)))
                  _).
      left. exact (GoodXbaseT_QInfoXT _ _ _ (prod_nextX k curp ctxs qs R m0 mc0 h0 t t' n j py cp hv rp rv q0n q1n HD Hc HR HQ Hlog Hpc HOK Hsite Hpx (proj2 (proj2 HPt)) Hl HNW)).
    - intros u' b _ Hpc' _ _ _ Ht. exfalso.
      destruct Hpc' as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.
End StepQD5.
