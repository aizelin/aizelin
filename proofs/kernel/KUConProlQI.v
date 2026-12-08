(** * Prologue du producteur, depuis l'état initial réel (c2, point (4)) : [RchA] ajoute le multiplet initial absent de [RL]. *)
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
Local Open Scope sep_scope.
Local Notation memT := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
Require Import KUConProl.

Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).


(** L'état initial du système (consommateur en 0x3000, relais en 0x1C00, rien envoyé) n'est pas dans [RL] : [RL] ne contient
    que les multiplets atteints après le premier envoi.  [RchA] ajoute ce seul multiplet de processus 0.  Avant le premier
    envoi aucun message n'est en vol : [hv], [rv], [q0n] et [q1n] sont faux ou nuls. *)
Definition RchA (cp rp : Z) : Prop :=
  Rch 0%nat false cp false rp false 0%nat 0%nat \/ (cp = 0x3000 /\ rp = 0x1C00).

Lemma init_not_in_RL : ~ Rch 0%nat false 0x3000 false 0x1C00 false 0%nat 0%nat.
Proof. unfold Rch, RL. cbn [In]. intro H. repeat (destruct H as [E | H]; [ inversion E | ]). contradiction. Qed.

Lemma RchA_facts cp rp : RchA cp rp ->
  (cp = 0x3000 \/ cp = 0x3068 \/ cp = 0x3078) /\ (rp = 0x1C00 \/ rp = 0x1C10 \/ rp = 0x1C24).
Proof.
  intros [H | (E1 & E2)].
  - destruct (Rch_facts _ _ _ _ _ _ _ _ H) as (_ & _ & _ & Hc & Hp & _). exact (conj Hc Hp).
  - subst. exact (conj (or_introl eq_refl) (or_introl eq_refl)).
Qed.

Lemma RchA_P cp rp : RchA cp rp -> Rch 1%nat true cp false rp false 1%nat 0%nat.
Proof.
  intros [H | (E1 & E2)]; [ exact (Rch_P false cp false rp false 0%nat 0%nat H) | subst; rch ].
Qed.

(** Une variante de [case_QPS] : l'état de départ n'a pas de champ « pc du producteur » ([QIfld]) mais seulement les
    contextes sauvés des processus 1 et 2 et les files. *)
Lemma case_QPSAX k curp ctxs qs R m0 mc0 h0 t s' n j cp rp :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 0%nat -> RchA cp rp ->
  ((W2N curp <> 1%nat -> ctxw ctxs 1 32 = pcZ cp /\ (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg k false)) /\
   (W2N curp <> 2%nat -> ctxw ctxs 2 32 = pcZ rp /\ (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg k false 0%nat false)) /\
   q0of qs = [] /\ q1of qs = []) -> psite n = 0x2074 -> px8 n j = ic (pidx k false 0%nat false 0%nat) ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR HQ Hps Hpx (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  destruct (RchA_facts _ _ HR) as (Hcp3 & HP3).
  destruct HQ as (Q2 & Q4 & Q7 & Q8).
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
  refine (mk_goodI k curp' ctxs' qs' R' m mc h2 true cp false rp false 1%nat 0%nat HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _).
  - rewrite Hcur'. exact (RchA_P cp rp HR).
  - refine (QI_c1 k curp' ctxs' qs' m true cp false rp false 1%nat 0%nat Hcur' _ _ _ _ _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. exact (al_cp cp Hcp3).
    + intros Hcp. rewrite R11, Hcur'. exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. try reflexivity.
    + intros Hrp. exact (eq_trans (Hloc 2%nat ltac:(lia)) (eq_trans (HEo 2%nat 11%nat ltac:(lia) ltac:(lia)) (Hr2 Hrp))).
    + exists 0x2078, (ic (pidx k false 0%nat false 0%nat)).
      refine (conj (pctxw_saved 0x2078 _ ctxs' r H32' Hs0 (pok_2078 _ _ (ic_rng _) HY) (prodregsw_2078 r _ HR1)) (conj psite_2078 _)).
      rewrite px8_2078, nextz_mod. apply ic_cong. cbv [pidx]; lia.
    + rewrite Hq0'. cbv [q0cont]. f_equal. refine (eq_trans E11 (eq_trans H11 _)). apply msgw_ic_cong. cbv [pidx b2n]; lia.
    + rewrite Hq1'. exact Q8.
Qed.

(** L'état A : le producteur est courant au pc [n] du prologue, le journal est vide ([k = 0]), aucun message n'est parti. *)
Definition QInfoAX (cs : CS) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0 n cp rp,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
    CtxAll (pr_npn imgP) ctxs /\ AbsRun imgP cs (cs_of curp ctxs qs) /\
    RiscvMachine.getLog m0 = outlog 0 /\ W2N curp = 0%nat /\
    ProlPc n /\ RiscvMachine.getPc m0 = pcZ n /\ ProlRegs n (RiscvMachine.getRegs m0) /\
    RchA cp rp /\
    ((W2N curp <> 1%nat -> ctxw ctxs 1 32 = pcZ cp /\ (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg 0 false)) /\
     (W2N curp <> 2%nat -> ctxw ctxs 2 32 = pcZ rp /\ (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg 0 false 0%nat false)) /\
     q0of qs = [] /\ q1of qs = []).

Section StepQA.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).

  Theorem prolA_preQIFX (cs : CS) : forall s, QInfoAX cs s -> Unch img_mem xs_img2 s -> ArmedS s -> IrqOffI s -> HiNone s ->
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
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp (CtxAll_CtxAllI _ 0%nat _ Hctx) HPC HTS HTA) as HRT.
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
End StepQA.

Print Assumptions case_QPSAX.
Print Assumptions prolA_preQIFX.

(** Raccord à l'entrée de phase : l'état utilisateur initial (consommateur en 0x3000, processus 2 en 0x1C00, file vide, journal vide,
    producteur courant au pc 0x2000) porte [QInfoAX].  Les huit premiers arguments viennent de [boot_good2L] ([Good2L]) ; restent à
    fournir par l'appelant : le pc 0x2000 (mepc de [boot.s], contexte 0 de [ctxs_img]) et le journal vide. *)
Lemma QInfoAX_entry cs curp ctxs qs R m0 mc0 h0 :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
  RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
  CtxAll (pr_npn imgP) ctxs -> AbsRun imgP cs (cs_of curp ctxs qs) ->
  RiscvMachine.getLog m0 = outlog 0 -> curp = Wd 0 -> ctxs = ctxs_img -> qs = qs_img ->
  RiscvMachine.getPc m0 = pcZ 0x2000 ->
  QInfoAX cs (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
Proof.
  intros HD Hp Hhi Hn Hc Ha Hl -> -> -> Hpc.
  exists (Wd 0), ctxs_img, qs_img, R, m0, mc0, h0, 0x2000, 0x3000, 0x1C00.
  refine (conj eq_refl (conj HD (conj Hp (conj Hhi (conj Hn (conj Hc (conj Ha (conj Hl _)))))))).
  refine (conj _ (conj _ (conj Hpc (conj _ (conj _ _))))).
  - vm_compute. reflexivity.
  - unfold ProlPc. left. reflexivity.
  - unfold ProlRegs. split; intros H; exfalso; lia.
  - right. repeat split.
  - refine (conj _ (conj _ (conj _ _))).
    + intros _. refine (conj _ _); [ vm_compute; reflexivity | intros H; exfalso; lia ].
    + intros _. refine (conj _ _); [ vm_compute; reflexivity | intros H; exfalso; lia ].
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
Qed.

Print Assumptions QInfoAX_entry.
Print Assumptions init_not_in_RL.
