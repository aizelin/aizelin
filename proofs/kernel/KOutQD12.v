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
Require Import KOutQD11 KOutQP.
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
Require Import KStepIGH KNodeInv KNodeInvA KUserAl KLogU KMemU KXsProg KHwInvI KStepIA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB.
Require Import processor.KernelUserNI processor.KernelUSysR.
Require Import processor.KernelMT processor.KernelBootRT KStepIB KStepIC KSiteExtImg KHwInv KStepIBn KStepID KChain10 KIso KEnd KChain7 KReset KFinalC KImageBoot KStepIE KChain2 KImageLayout KLayout KExist KImageMem KImageWords KFinal KRTEmbedQ KHwMem KHwInv processor.KamiRiscv processor.KamiPrivEnd processor.Consistency Kami.Syntax Kami.Semantics KChain5 KConf KLink KChain KStore KDom KTrapG processor.KernelSaves processor.KernelXLe.
Open Scope Z_scope.

(** * KOutQD12 : [hw_system_Q_out_D], la sortie du processeur sans [H_prol_irqoff].
    Copie de [KHwOutQ] l.421-520 sous [SysInvQODC] (KOutQD11). *)

Definition HInvQOD (s : MPrivMachine) : Prop := exists s0, XLeM s0 s /\ SysInvQODC s0.

Theorem boot_sysinvQOD (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (boot_regs regs h) img_mem xs_img2 nil (hboot h) s0 -> SysInvQODC s0.
Proof.
  intros Hok Hregs s0 Hs0. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  assert (HU : Unch img_mem xs_img2 s0).
  { destruct Hs0 as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. exact (conj (fun x Hx' => eq_rect _ (fun l => In x l) Hx' _ Hx) (fun x _ => f_equal (fun mm => map.get mm x) Hm)). }
  assert (HG : Good2LAr (cs_of (Wd 0) ctxs_img qs_img) imgP s0).
  { refine (boot_good2LAr imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl _ Hok DB Hhi _ _ ctxs_img_cfginj s0 Hs0).
    - vm_compute. reflexivity.
    - exact ctxs_img_all.
    - exact ctxs_img_cfg0. }
  assert (E1 : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  assert (E4 : RiscvMachine.getLog (mach_img2 regs) = outlog 0) by (vm_compute; reflexivity).
  destruct (boot_ctx imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl E1 Hok DB Hhi ctxs_img_all ctxs_img_cfg0
              ctxs_img_cfginj E4 s0 Hs0)
    as (m0 & mc0 & h0 & Hs & HD & Hp & Hu & Hn & Hc & Ha & Hpc & Hl).
  assert (HQ : QInfoAX cs_img s0).
  { rewrite Hs. exact (QInfoAX_entry cs_img (Wd 0) ctxs_img qs_img R_img m0 mc0 h0 HD Hp Hu Hn Hc Ha Hl eq_refl eq_refl eq_refl Hpc). }
  exact (prolA_QOD_okC s0 (QInfoAX_QInfoAXI _ _ HQ) HU (Good2LAr_ArmedS _ _ HG) (hinone_StRet _ _ _ _ _ Hs0)).
Qed.

Theorem sysinvQOD_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> MieR (of_hw h) Machine -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> SysInvQODC s.
Proof.
  intros Hok Hmie Hregs s Hs.
  assert (HRT : RTs (St (Wd 0) regs img_mem xs_img2 nil h) SysInvQODC).
  { apply (boot_RT (Hw := eq_refl) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub
             ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    intros s0 Hs0. apply RT_done. exact (boot_sysinvQOD h regs Hok Hregs s0 Hs0). }
  assert (HU : Unch img_mem xs_img2 s).
  { destruct Hs as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. exact (conj (fun x Hx' => eq_rect _ (fun l => In x l) Hx' _ Hx) (fun x _ => f_equal (fun mm => map.get mm x) Hm)). }
  assert (HM : MieInv s).
  { destruct Hs as (_ & m & mc & -> & _). exact Hmie. }
  refine (RT_XSI s SysInvQODC QOfinDC (HRT s Hs) HU HM _).
  intros t Ht _ _. exact Ht.
Qed.

Theorem hinvQOD_step (s : MPrivMachine) : HInvQOD s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvQOD.
Proof.
  intros (s0 & Hl & HS) b.
  pose proof (sysinvQOD_step_ok Hled_img s0 HS b) as H0.
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.

Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

Theorem hinvQOD_reset : HInvQOD kreset.
Proof.
  exists s_shadow. split.
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - refine (sysinvQOD_reset h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) mie_reset regs_init_kami s_shadow _).
    split; [ exact (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) | ].
    eexists _, _. split; [ reflexivity | ].
    cbn [getMachine withXAddrs m_reset RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs RiscvMachine.getLog].
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj riscvMemInit_img (conj eq_refl eq_refl))))).
Qed.

Lemma hinvQOD_log s : HInvQOD s -> exists j, RiscvMachine.getLog (getMachine (mpbase s)) = outlog j.
Proof.
  intros (s0 & (Hx & _) & HS). destruct (sysinvQOD_log_ok s0 HS) as (j & Hj). exists j.
  unfold logOf in Hj. destruct Hx as [Hb _].
  first [ (rewrite Hb in Hj; destruct (getMachine (mpbase s)); exact Hj)
        | (assert (Hj' : @getLog 32 localsL32 mem32 Words32Naive (@mpbase 32 Words32Naive mem32 localsL32 s0) = outlog j) by (exact Hj);
           rewrite Hb in Hj'; destruct (getMachine (mpbase s)); exact Hj') ].
Qed.

Theorem hw_system_Q_out_D :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 14 16 Hi1Q Hi2Q img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine) (j : nat),
      KamiLabelSeqR t t' /\ HInvQOD s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))) /\
      RiscvMachine.getLog (getMachine (mpbase s)) = outlog j.
Proof.
  intros t mFinal Hb.
  destruct (p4mm_priv_sound 14 16 Hi1Q Hi2Q Hm1Q Hm2Q Hm3Q img_vec KCompile.localsL32_ok KCompile.mem32_ok
              HInvQOD hinvQOD_reset (fun s Hs b => hinvQOD_step s Hs b) t mFinal Hb) as (t' & s & Ht & Hs & Hr).
  destruct (hinvQOD_log s Hs) as (j & Hj).
  exists t', s, j. exact (conj Ht (conj Hs (conj Hr Hj))).
Qed.

Print Assumptions hw_system_Q_out_D.
