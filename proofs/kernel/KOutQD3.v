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
Require Import processor.KernelMem.
Require Import KUConProl KUConProlQI KOutQJ KOutQN KHwOutD KOutQD KOutQD2 KOutQO KHwOutQ.

Local Notation M := (free action result).
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Local Notation TrapAny := (TrapAnyG (@site UC_img)).

(** * Lot D, (1b) : l'interruption prise dans le prologue (nœud [PNodeX] de [u]) mène, au retour du gestionnaire, à [AXs]. *)
Theorem irq_AX0 curp ctxs qs R m0 mc0 h0 cp rp (u : MPrivMachine) b (P : MPrivMachine -> Prop) :
  let s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User in
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) -> CtxAll (pr_npn imgP) ctxs ->
  AbsRun imgP cs_img (cs_of curp ctxs qs) -> RiscvMachine.getLog m0 = outlog 0 -> W2N curp = 0%nat -> RchA cp rp ->
  ((W2N curp <> 1%nat -> ctxw ctxs 1 32 = pcZ cp /\ (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg 0 false)) /\
   (W2N curp <> 2%nat -> ctxw ctxs 2 32 = pcZ rp /\ (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg 0 false 0%nat false)) /\
   q0of qs = [] /\ q1of qs = []) ->
  ArmedHW h0 -> CfgInj (pr_npn imgP) ctxs ->
  NN s0 -> HiNone s0 -> PmpPc (RiscvMachine.getPc m0) h0 ->
  (forall t, P t -> mpmode t = Machine /\ TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t) ->
  PC (Kset_of imgP curp ctxs qs) s0 u -> UT u P -> Unch img_mem xs_img2 u -> NN u -> AlPc u -> LogSame s0 u -> MemLo s0 u ->
  MemHi s0 u -> PNodeX (RiscvMachine.getLog m0) h0 u -> irq_taken b u ->
  r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) AXs.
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
  assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) AXs).
  {
    refine (irq_obligation (Kset_of imgP curp ctxs qs) s0 (IrqPostGW imgP curp ctxs qs u) _ u Hmtvm0 Hpc' Hun eq_refl
              (ksafeGIW_img curp ctxs qs R m0 mc0 h0 u HD Hpmp Hctx Hhi Hpc' Hal' HPcu) _).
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
    refine (conj (qqiF_of _ _ _ (hinone_phase s0 _ Hhn HPI)) _).
    - right. refine (conj _ (conj HUt Hoff)). left.
      exists (W2N curp), curp', ctxs', qs', R', m, mc, h3, u, (of_hw h0), h0.
      refine (conj _ (conj Hne (conj (Hust2 Hne) (conj HPc2 (conj (AbsRun_trans _ _ _ _ Habs HAbs) Hc0))))).
      refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
      refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
    - exists curp', ctxs', qs', R', m, mc, h3, cp, rp.
      exact (conj eq_refl (conj HD' (conj Hlogm (conj (or_introl Hcur1) (conj HRX HXf))))).
  }
  exact HIO.
Qed.

Print Assumptions irq_AX0.
