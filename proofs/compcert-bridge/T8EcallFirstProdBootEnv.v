(** * T8 : l'enveloppe de démarrage du premier [ecall] du producteur

    [QS] : la postcondition de [T8KernelSp.phaseS] (mode [Machine], [TrapAny], [TrapState] avec [RamOnly], [RT] des faits
    [Good2L]/[NextW]/[SpResume]/[HighSame]/[PhaseIso]).
    [ecall1_link_boot] : depuis le démarrage de l'image ([DynBoot], [UHi], [StRet], hypothèses d'[ecall_exec_boot]) :
    le premier état utilisateur [G0 m mc h2] vérifie [Dyn] et, après le segment [segment_main_prod] (16 pas déterministes),
    il existe l'état réduit [s'], la machine [mu] du site de l'[ecall] et l'état de trappe [t] avec [QS … t],
    [TrapState h2 (sP mu mcu …) t], [Rm DomU (start s') mu] et [Rz s'] ([EcallLink s' mu]).  Le [m] de [QS] (ses [TrapState])
    se relie à [mu] par [T8EcallFirstProdBoot.Rm_of_trap]. *)
From Coq Require Import ZArith List Lia.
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
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR processor.KernelPmpProc processor.PmpSpec.
Require Import KChain9 KChain10 KIsoMem KHwInv KImageHex2.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8RunsToDet t8.T8Kernel t8.T8KernelSp t8.T8ExtConf t8.T8EcallFirstProd.
Require KOut KImageHex.
Local Open Scope Z_scope.

Definition QS (P : Params) cs curp ctxs qs (m0 : RiscvMachine.RiscvMachine) mc0 h0 : MPrivMachine -> Prop :=
  fun t => t.(mpmode) = Machine /\
    (exists lg, TrapAny lg h0 t) /\
    (exists m mc, TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
       RamOnly (h_pmpcfg0 h0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) (RiscvMachine.getMem m) (RiscvMachine.getXAddrs m)) /\
    RT t (fun s2 => Good2L P cs s2 /\ NextW P curp ctxs qs t s2 /\ SpResume P curp ctxs s2 /\ HighSame P t s2 /\ PhaseIso P (G0 m0 mc0 h0) s2).

Lemma dyn_hw_ok (P : Params) curp ctxs qs R m0 mc0 h0 : Dyn P curp ctxs qs R m0 mc0 h0 -> @hw_ok 32 h0.
Proof.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Dyn]. intros (Hl1 & Hl2 & Hcur & Hinv & Hok0 & _). exact (proj1 Hok0).
Qed.

Theorem ecall1_link_boot (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      QS imgP (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img m mc h2 t /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (start s') mu /\ Rz s' /\ RiscvMachine.getPc mu = ZToReg 0x2074.
Proof.
  intros Hok DB Hhi s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & Hpc & _).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  assert (HUT : UT (G0 m mc h2) (QS imgP (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img m mc h2)).
  { exact (phaseS Hled_img imgP (stat2_img E_pcode_ex) ksafeGWS_img (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img
             KImageHex.R_img m mc h2 HD Hpa Hhi2 Hnpc Hu Hca Hpp ltac:(exists []; apply CRnil)). }
  assert (Hcfg : h_pmpcfg0 h2 = cfgP0).
  { apply (proj1 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  pose proof (UEnv_of_Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 (stat2_img E_pcode_ex) HD Hhi2) as HE.
  exact (ecall1_link_core m (h_pmpcfg0 h2) h2 mc (QS imgP (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img m mc h2)
           (dyn_hw_ok _ _ _ _ _ _ _ _ HD) HE Hcfg Hpc Hnpc HUT (fun v H => proj1 H)).
Qed.

Print Assumptions ecall1_link_boot.
