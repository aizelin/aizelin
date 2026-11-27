(** * T8 : le premier [ecall] du producteur, identifié à la machine du site : [ExecOut] et [Rm] sur la même machine [mu]

    [ecall1_link_final] : depuis le démarrage de l'image (hypothèses d'[ecall_exec_boot]) : le premier état utilisateur
    [G0 m mc h2] vérifie [Dyn] et, après 16 pas déterministes ([segment_main_prod]), la machine [mu] du site de l'[ecall]
    (en [pc] 0x2074) a l'état réduit [s'] ([Rm DomU (start s') mu], [Rz s']) ; la trappe [t] de [mu] est celle de
    l'exécution ([TrapState]) et le noyau en repart ([runsTo XS t …]) vers un état de reprise [s2] avec
    [ExecOut … mu s2 c1] (la machine [m] de [T8KernelSpT.ecall_exec_t], identifiée à [mu] par [trapstate_same] et
    [ExecOut_congr]) et [NextRound].  C'est le « m_exec = mu » de [EcallLink s' m_exec]. *)
From Coq Require Import ZArith List Lia.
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
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8RunsToDet t8.T8Kernel t8.T8KernelSp t8.T8KernelSpT t8.T8ExtConf t8.T8EcallFirstProd
  t8.T8EcallFirstProdBootEnv t8.T8TrapUniq t8.T8ExecOutCongr.
Require KOut KImageHex.
Local Open Scope Z_scope.


Theorem ecall1_link_final (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (start s') mu /\ Rz s' /\
      RiscvMachine.getPc mu = ZToReg 0x2074 /\
      runsToNonDet.runsTo XS t
        (fun s2 => (exists c1, ExecOut imgP (h_pmpcfg0 h2) (W2N (Wd 0)) qs_img mu s2 c1) /\
                   NextRound imgP (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img s2).
Proof.
  intros Hok DB Hhi s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & Hpc & _).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  pose proof (dyn_len imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD) as (_ & Hlt).
  assert (HUT := ecall_exec_t Hled_img imgP (stat2_img E_pcode_ex) ksafeGWS_img ltac:(vm_compute; reflexivity)
                   (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD Hpa Hhi2 Hnpc Hu Hca Hpp
                   ltac:(exists []; apply CRnil)
                   (diff_inv_hdiff _ (Wd 0) ctxs_img eq_refl ltac:(first [lia | (vm_compute; lia)]) diff_inv_img)).
  assert (Hcfg : h_pmpcfg0 h2 = cfgP0).
  { apply (proj1 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  pose proof (UEnv_of_Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 (stat2_img E_pcode_ex) HD Hhi2) as HE.
  destruct (ecall1_link_core m (h_pmpcfg0 h2) h2 mc _ (dyn_hw_ok _ _ _ _ _ _ _ _ HD) HE Hcfg Hpc Hnpc HUT (fun v H => proj1 H))
    as (s' & mu & mcu & t & DS & Qt & TS & Rmu & Hz & Hpcmu).
  destruct Qt as (_ & me & mce & pcE & TSe & Hpe & Hsite & Hrun).
  destruct (trapstate_same h2 _ _ t TS TSe) as (Er & Em & Ex & El & Epc).
  cbn in Er, Em, Ex, El, Epc.
  assert (Hale : Zmod.unsigned (RiscvMachine.getPc me) mod 4 = 0).
  { rewrite Hpe. unfold pcZ.
    destruct Hsite as [ (E & _) | [ (E & _) | [ (E & _) | [ (E & _) | ([E | E] & _) ] ] ] ]; subst pcE;
      rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); reflexivity. }
  assert (Halu : Zmod.unsigned (RiscvMachine.getPc mu) mod 4 = 0).
  { rewrite Hpcmu. unfold pcZ. rewrite unsigned_ZToReg32 by lia. reflexivity. }
  assert (Hpeq : RiscvMachine.getPc mu = RiscvMachine.getPc me).
  { apply Zmod.unsigned_inj. exact (eq_trans (eq_sym (land_m4 _ Halu)) (eq_trans Epc (land_m4 _ Hale))). }
  exists s', mu, mcu, t. refine (conj DS (conj TS (conj Rmu (conj Hz (conj Hpcmu _))))).
  eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
  intros s2 ((c1 & Hex) & HNR). refine (conj _ HNR). exists c1.
  exact (ExecOut_congr imgP (h_pmpcfg0 h2) (W2N (Wd 0)) qs_img me mu s2 c1 (eq_sym Er) (eq_sym Em) (eq_sym Hpeq) Hex).
Qed.

Print Assumptions ecall1_link_final.
