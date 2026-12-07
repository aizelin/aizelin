(** * (b2-i) : les cas de pas de [AutoQI] (consommateur, processus 2, producteur). *)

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
Require Import KOutQI.

Lemma al_pp pp : (pp = 0x1C00 \/ pp = 0x1C08 \/ pp = 0x1C10) -> ZToReg (Z.land (Zmod.unsigned (pcZ pp)) (-4)) = pcZ pp.
Proof. intros [-> | [-> | ->] ]; first [reflexivity | (vm_compute; reflexivity)]. Qed.

Lemma al_cp cp : (cp = 0x3000 \/ cp = 0x3068 \/ cp = 0x3078) -> ZToReg (Z.land (Zmod.unsigned (pcZ cp)) (-4)) = pcZ cp.
Proof. intros [-> | [-> | ->] ]; first [reflexivity | (vm_compute; reflexivity)]. Qed.

Lemma px8_2078 i : px8 0x2078 i = nextz i. Proof. reflexivity. Qed.

Lemma qcont_shift (k : nat) hv qn : (qn = 0%nat \/ qn = 1%nat) -> qcont k hv qn = qcont (k + b2n hv) false qn.
Proof. intros [-> | ->]; [reflexivity | cbn; rewrite Nat.add_0_r; reflexivity]. Qed.

(** [recv] sur une file vide : rien ne change pour le consommateur (le [a1] reste la sentinelle). *)
Lemma agree_recv_empty (C' E : list word) (Q' qs : list (list word * list word)) :
  agree_abs 3 2 (absOf C' Q') (stepI (absOf E qs) (AbsKernel.Act 1 (AbsKernel.Recv 0))) -> q0of qs = [] ->
  q0of Q' = [] /\ nth 47 C' (bits.of_Z 32 0) = nth 47 E (bits.of_Z 32 0).
Proof.
  intros (Hl & Hm) Hq. unfold q0of in *. split.
  - pose proof (Hm 0%nat ltac:(lia)) as H. cbv [absOf AbsKernel.step] in H. cbn [AbsKernel.mbox AbsKernel.locals] in H.
    rewrite img_dst0, img_dom1, Hq in H. cbn in H. exact (eq_trans H Hq).
  - pose proof (Hl 1%nat ltac:(lia)) as H. cbv [absOf AbsKernel.step] in H. cbn [AbsKernel.mbox AbsKernel.locals] in H.
    rewrite img_dst0, img_dom1, Hq in H. cbn in H. exact H.
Qed.

(** * Consommateur avant [recv] (0x3000 ou 0x3078) *)
Lemma case_QR k curp ctxs qs R m0 mc0 h0 t s' cp hv qn py pp :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 1%nat -> Rch 1%nat cp hv qn py pp -> cp <> 0x3068 ->
  QIfld k curp ctxs qs m0 cp hv qn py pp ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR Hcp HQ HTV Hlog HNW.
  destruct (Rch_facts _ _ _ _ _ _ HR) as (_ & Hqn & Hcp3 & HP3 & Hhv & _).
  pose proof (Hhv Hcp) as Hhv'. subst hv.
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
  destruct (Q1 Hc) as (Hpc0 & _). pose proof (Q4 ltac:(lia)) as Hc2.
  destruct (Q6 ltac:(lia)) as (n & j & HPS & Hsite & Hpx).
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  assert (Hpc3 : RiscvMachine.getPc m0 = pcZ 0x3000 \/ RiscvMachine.getPc m0 = pcZ 0x3078).
  { rewrite Hpc0. destruct Hcp3 as [-> | [-> | ->] ]; [left; reflexivity | exfalso; apply Hcp; reflexivity | right; reflexivity]. }
  destruct (V4 Hpc3) as (-> & (H17 & _) & (H10 & H11)).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_recv E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  assert (Hnew : q0of qs' = [] /\ ctxw ctxs' 1 11 = hvreg k (Nat.ltb 0 qn)).
  { destruct Hqn as [-> | ->].
    - destruct (agree_recv_empty ctxs' E qs' qs Hag Q7) as (A & B). split; [exact A|].
      exact (eq_trans B (eq_trans E11 H11)).
    - destruct (agree_recv ctxs' E qs' qs (msgw (ic k)) Hag (eq_trans Q7 (qcont1 k))) as (A & B & _). split; [exact A|exact B]. }
  destruct Hnew as (Hq0' & H11').
  subst s'.
  refine (mk_goodI k curp' ctxs' qs' R' m mc h2 0x3068 (Nat.ltb 0 qn) 0%nat py pp HD' Hpm Hhi Hnp HCI
            (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _).
  - rewrite Hcur'. exact (Rch_CR cp false qn py pp HR Hcp).
  - refine (QI_c2 k curp' ctxs' qs' m 0x3068 (Nat.ltb 0 qn) 0%nat py pp Hcur' _ _ (fun _ => H11') _ Hq0').
    + rewrite Hpc, Hcur'. kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. exact (al_pp pp HP3).
    + rewrite H32, HE32. try reflexivity.
    + exists n, j. refine (conj (PCtxW_same ctxs ctxs' n j Hsame HPS) (conj Hsite _)).
      refine (eq_trans Hpx (ic_cong _ _ _)). destruct Hqn as [-> | ->]; reflexivity.
Qed.

(** * Consommateur après [recv] (0x3068) : il imprime si [hv], puis cède la main *)
Lemma case_QH k curp ctxs qs R m0 mc0 h0 t s' hv qn py pp :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 1%nat -> Rch 1%nat 0x3068 hv qn py pp ->
  QIfld k curp ctxs qs m0 0x3068 hv qn py pp -> RiscvMachine.getLog m0 = outlog k ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase (k + b2n hv) s'.
Proof.
  intros HD Hc HR HQ Hl0 HTV Hlog HNW.
  destruct (Rch_facts _ _ _ _ _ _ HR) as (_ & Hqn & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
  destruct (Q1 Hc) as (Hpc0 & Hr11'). pose proof (Hr11' eq_refl) as Hr11. pose proof (Q4 ltac:(lia)) as Hc2.
  destruct (Q6 ltac:(lia)) as (n & j & HPS & Hsite & Hpx).
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog (k + b2n hv)).
  { assert (E1 : RiscvMachine.getLog m = logOf s') by (rewrite Hs'; reflexivity).
    rewrite E1, Hlog, Hl0. unfold phase_log. rewrite Hpc0, reg_eqb_refl32, Hr11.
    destruct hv; cbn [hvreg b2n].
    - replace (k + 1)%nat with (S k) by lia. reflexivity.
    - rewrite Nat.add_0_r. unfold cons_out. rewrite reg_eqb_refl32. reflexivity. }
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  destruct (V5 Hpc0) as (-> & (H17 & _) & _).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_yield E 1 (eq_trans E17 H17)) in Hag.
  destruct (agree_yield ctxs' E qs' qs 1 Hag) as (Hq0' & Hloc).
  subst s'.
  refine (mk_goodI (k + b2n hv) curp' ctxs' qs' R' m mc h2 0x3078 false qn py pp HD' Hpm Hhi Hnp HCI
            (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _).
  - rewrite Hcur'. exact (Rch_CH hv qn py pp HR).
  - refine (QI_c2 (k + b2n hv) curp' ctxs' qs' m 0x3078 false qn py pp Hcur' _ _ (fun E0 => ltac:(exfalso; lia)) _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. exact (al_pp pp HP3).
    + rewrite H32, HE32. try reflexivity.
    + exists n, j. refine (conj (PCtxW_same ctxs ctxs' n j Hsame HPS) (conj Hsite _)).
      refine (eq_trans Hpx (ic_cong _ _ _)). destruct hv; cbn [b2n]; lia.
    + rewrite Hq0', Q7. exact (qcont_shift k hv qn Hqn).
Qed.

(** * Processus 2 : il cède la main, le producteur reprend à son pc sauvé *)
Lemma case_QI k curp ctxs qs R m0 mc0 h0 t s' cp hv qn py pp :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 2%nat -> Rch 2%nat cp hv qn py pp ->
  QIfld k curp ctxs qs m0 cp hv qn py pp ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR HQ HTV Hlog HNW.
  destruct (Rch_facts _ _ _ _ _ _ HR) as (_ & Hqn & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
  pose proof (Q3 Hc) as Hpc0. destruct (Q2 ltac:(lia)) as (Hc1 & Hr11).
  destruct (Q6 ltac:(lia)) as (n & j & HPS & Hsite & Hpx).
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  assert (Hpe : ((pp = 0x1C08 /\ pcE = 0x1C0C) \/ (pp <> 0x1C08 /\ pcE = 0x1C04)) /\ IdleRp r).
  { destruct HP3 as [E0 | [E0 | E0] ].
    - destruct (V6 (or_introl (eq_trans Hpc0 (f_equal pcZ E0)))) as (A & B). split; [right; split; [rewrite E0; discriminate | exact A] | exact B].
    - destruct (V7 (eq_trans Hpc0 (f_equal pcZ E0))) as (A & B). split; [left; split; [exact E0 | exact A] | exact B].
    - destruct (V6 (or_intror (eq_trans Hpc0 (f_equal pcZ E0)))) as (A & B). split; [right; split; [rewrite E0; discriminate | exact A] | exact B]. }
  destruct Hpe as (Hpe & H17). unfold IdleRp in H17.
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_yield E 2 (eq_trans E17 H17)) in Hag.
  destruct (agree_yield ctxs' E qs' qs 2 Hag) as (Hq0' & Hloc).
  pose proof (PCtxW_same ctxs ctxs' n j Hsame HPS) as HP'.
  rewrite Hcur' in Hpc, Hregs.
  destruct (resume_prod ctxs ctxs' n j (RiscvMachine.getRegs m) (RiscvMachine.getPc m) Hsame HPS Hpc Hregs) as (Hpcn & Hok & Hrw).
  pose proof (PCtxW_range ctxs n j HPS) as (Hnr & _).
  subst s'.
  refine (mk_goodI k curp' ctxs' qs' R' m mc h2 cp hv qn py (ppn pp) HD' Hpm Hhi Hnp HCI _ (fun H => False_ind _ (H Hcur')) Hlg _ _).
  - rewrite Hpcn. exact (resume_pmp ctxs' curp' qs' R' m mc h2 n HD' Hcur' HCI (proj1 HP') ltac:(lia)).
  - rewrite Hcur'. exact (Rch_I cp hv qn py pp HR).
  - refine (QI_c0 k curp' ctxs' qs' m cp hv qn py (ppn pp) Hcur' _ _ _ _ _).
    + exists n, j. exact (conj Hpcn (conj Hok (conj Hrw (conj Hsite Hpx)))).
    + kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)). exact Hc1.
    + intros Hcp. exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr11 Hcp))).
    + rewrite H32, HE32. destruct Hpe as [(-> & ->) | (Hne & ->)].
      * try reflexivity.
      * unfold ppn. rewrite (proj2 (Z.eqb_neq _ _) Hne). try reflexivity.
    + rewrite Hq0'. exact Q7.
Qed.

(** * Producteur qui cède la main en 0x2094 *)
Lemma case_QPY k curp ctxs qs R m0 mc0 h0 t s' n j cp hv qn pp :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 0%nat -> Rch 0%nat cp hv qn true pp ->
  QIfld k curp ctxs qs m0 cp hv qn true pp -> psite n = 0x2094 -> px8 n j = ic (k + (b2n hv + qn)) -> 0 <= j <= 19 ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR HQ Hps Hpx Hjr (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  destruct (Rch_facts _ _ _ _ _ _ HR) as (_ & Hqn & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
  destruct (Q2 ltac:(lia)) as (Hc1 & Hr11). pose proof (Q4 ltac:(lia)) as Hc2.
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
  destruct (agree_yield ctxs' E qs' qs 0 Hag) as (Hq0' & Hloc).
  pose proof (saved_slot0 E ctxs' r Hkeep (Hloc 0%nat ltac:(lia)) HEs) as Hs0.
  assert (H32' : ctxw ctxs' 0 32 = pcZ 0x2098) by (rewrite H32, HE32; try reflexivity).
  assert (HR1 : getReg r 1 = pcZ 0x206c).
  { pose proof (proj1 (HCA Hc) 0%nat ltac:(rewrite img_npn; lia)) as HU.
    change (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) with (ctxw ctxs' 0 32) in HU.
    rewrite H32' in HU. pose proof (ust_2098 _ _ HU) as HRA.
    exact (eq_trans (eq_sym (Hs0 1 In_sr1)) HRA). }
  subst s'.
  refine (mk_goodI k curp' ctxs' qs' R' m mc h2 cp hv qn false pp HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _).
  - rewrite Hcur'. exact (Rch_P cp hv qn true pp HR).
  - refine (QI_c1 k curp' ctxs' qs' m cp hv qn false pp Hcur' _ _ _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. exact (al_cp cp Hcp3).
    + intros Hcp. rewrite R11, Hcur'. exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr11 Hcp))).
    + kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. try reflexivity.
    + exists 0x2098, j.
      refine (conj (pctxw_saved 0x2098 j ctxs' r H32' Hs0 (pok_2098 _ _ Hjr HY) (prodregsw_2098 r j HR1)) (conj psite_2098 _)).
      exact (eq_trans (px8_2098 j) (eq_trans (eq_sym (px8_of_psite n j Hps)) Hpx)).
    + rewrite Hq0'. exact Q7.
Qed.

(** * Producteur qui envoie en 0x2074 (file vide) *)
Lemma case_QPS k curp ctxs qs R m0 mc0 h0 t s' n j cp hv pp :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 0%nat -> Rch 0%nat cp hv 0%nat false pp ->
  QIfld k curp ctxs qs m0 cp hv 0%nat false pp -> psite n = 0x2074 -> px8 n j = ic (k + (b2n hv + 0)) ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR HQ Hps Hpx (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  destruct (Rch_facts _ _ _ _ _ _ HR) as (_ & Hqn & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
  destruct (Q2 ltac:(lia)) as (Hc1 & Hr11). pose proof (Q4 ltac:(lia)) as Hc2.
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
  destruct (agree_send ctxs' E qs' qs Hag Q7) as (Hq0' & Hloc).
  pose proof (saved_slot0 E ctxs' r Hkeep (Hloc 0%nat ltac:(lia)) HEs) as Hs0.
  assert (H32' : ctxw ctxs' 0 32 = pcZ 0x2078) by (rewrite H32, HE32; try reflexivity).
  assert (HR1 : getReg r 1 = pcZ 0x2048).
  { pose proof (proj1 (HCA Hc) 0%nat ltac:(rewrite img_npn; lia)) as HU.
    change (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) with (ctxw ctxs' 0 32) in HU.
    rewrite H32' in HU. pose proof (ust_2078 _ _ HU) as HRA.
    exact (eq_trans (eq_sym (Hs0 1 In_sr1)) HRA). }
  subst s'.
  refine (mk_goodI k curp' ctxs' qs' R' m mc h2 cp hv 1%nat true pp HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _).
  - rewrite Hcur'. exact (Rch_P cp hv 0%nat false pp HR).
  - refine (QI_c1 k curp' ctxs' qs' m cp hv 1%nat true pp Hcur' _ _ _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. exact (al_cp cp Hcp3).
    + intros Hcp. rewrite R11, Hcur'. exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr11 Hcp))).
    + kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. try reflexivity.
    + exists 0x2078, (ic (k + (b2n hv + 0))).
      refine (conj (pctxw_saved 0x2078 _ ctxs' r H32' Hs0 (pok_2078 _ _ (ic_rng _) HY) (prodregsw_2078 r _ HR1)) (conj psite_2078 _)).
      rewrite px8_2078, nextz_mod. apply ic_cong. cbn; lia.
    + rewrite Hq0'. cbn [qcont]. f_equal. refine (eq_trans E11 (eq_trans H11 _)). f_equal. apply ic_cong. lia.
Qed.

Print Assumptions case_QR.
Print Assumptions case_QH.
Print Assumptions case_QI.
Print Assumptions case_QPY.
Print Assumptions case_QPS.
