(** * T8 : le premier changement de processus de l'image avec la conservation de [DiffInv]

    [T8KernelSp.ecall_exec_mid] (trappe du premier [ecall], cycle du noyau, premier état utilisateur de l'autre processus
    [curp1]) ne dit pas que [ctxs1] garde des configurations PMP des deux contextes distinctes ([DiffInv]) ; or le contrat du noyau
    pour l'[ecall] de [curp1] ([Hdiff]) en a besoin.  [ecall_exec_mid_di] : même conclusion, plus [DiffInv ctxs -> DiffInv ctxs1]
    (par [diff_step] sur la trappe du premier cycle ; preuve de [ecall_exec_mid] reprise à l'identique).
    [kernel_switch_first_user_di] : [kernel_switch_first_user] (T8KernelSp) avec [DiffInv ctxs1] et le contexte du processus
    de départ. *)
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
Require Import KSend KRecv KArr Kernel KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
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
Require Import processor.KernelUSysR.

Open Scope Z_scope.

Require Import KChain9 KChain10 KIsoMem.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Require Import KHwInv KImageHex2 t8.T8Kernel processor.KernelPmpProc processor.KernelPmpSnip.
Require KOut KImageHex.
Require compcert.common.Memory compcert.common.Values compcert.common.AST compcert.lib.Integers.
Require Import t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Validate t8.T8Real t8.T8KernelSp.
Local Open Scope Z_scope.

Section ChainSDi.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem ecall_exec_mid_di (P : Params) (HS2 : Stat2 P) (HK : KSafeGWS P) (HnP : pr_npn P = 2%nat)
    cs curp ctxs qs R m0 mc0 h0
    (HD : Dyn P curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
    (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
    (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
    (Hctx : CtxAll (pr_npn P) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun P cs (cs_of curp ctxs qs))
    (Hdiff : cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))) <> cfg_of_snip (Zmod.unsigned (nth (36 * ((W2N curp + 1) mod pr_npn P)) ctxs (bits.of_Z 32 0)))) :
    runsToNonDet.runsTo XS (G0 m0 mc0 h0)
      (fun s1 => exists curp1 ctxs1 qs1 R1 m1 mc1 h21,
         s1 = mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User /\
         Dyn P curp1 ctxs1 qs1 R1 m1 mc1 h21 /\ PmpAny h21 /\ UHi (RiscvMachine.getMem m1) /\
         RiscvMachine.getNextPc m1 = Zmod.add (RiscvMachine.getPc m1) (bits.of_Z 32 4) /\
         USt3 (RiscvMachine.getPc m1) (getReg (RiscvMachine.getRegs m1) 1) (getReg (RiscvMachine.getRegs m1) 8) /\
         CtxAll (pr_npn P) ctxs1 /\ PmpPc (RiscvMachine.getPc m1) h21 /\ AbsRun P cs (cs_of curp1 ctxs1 qs1) /\
         W2N curp1 <> W2N curp /\
         RiscvMachine.getPc m1 = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp1 + 32) ctxs (bits.of_Z 32 0))) (-4)) /\
         h_pmpcfg0 h21 = cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp1) ctxs (bits.of_Z 32 0))) /\
         (DiffInv ctxs -> DiffInv ctxs1)).
  Proof.
    pose proof (dyn_len P curp ctxs qs R m0 mc0 h0 HD) as (Hlen & Hcurlt).
    pose proof (phaseS Hled P HS2 HK cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs) as U1.
    refine (UT_XS _ _ _ U1 _).
    intros t1 (_ & (lg & HTA1) & (m1x & mc1x & HTS1x & HRam1) & HRT1).
    refine (RT_XS _ _ _ HRT1 _).
    intros s1 (HG1 & HNW1 & HSP1 & HHI1 & HISO1).
    apply runsToNonDet.runsToDone.
    destruct HNW1 as (b_in1 & h1' & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Ht1 & (Hs1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1) & Hcur1 & (Hlq1 & Hag1) & Htrap1 & Hpc1 & _).
    exists curp1, ctxs1, qs1, R1, m1, mc1, h21.
    refine (conj Hs1 (conj HD1 (conj Hpa1 (conj Huh1 (conj Hnn1 (conj Hus1 (conj Hca1 (conj Hpp1 (conj (AbsRun_trans _ _ _ _ Habs Hab1) _))))))))).
    rewrite HnP in Hlen, Hcurlt, Hcur1. cbn in Hlen.
    assert (Hp01 : W2N curp = 0%nat \/ W2N curp = 1%nat) by lia.
    assert (Hpq : W2N curp <> W2N curp1 /\ (W2N curp1 < 2)%nat).
    { destruct Hp01 as [E|E]; rewrite E in Hcur1; cbn in Hcur1; rewrite E, Hcur1; split; lia. }
    refine (conj (fun E => proj1 Hpq (eq_sym E)) _).
    assert (Hlen' : (Datatypes.length ctxs = 72)%nat) by exact Hlen.
    assert (Hbound : (36 * W2N curp + 35 <= Datatypes.length ctxs)%nat) by lia.
    assert (Hle : forall regs h, Datatypes.length (entry_ctxs (W2N curp) regs h ctxs) = Datatypes.length ctxs)
      by (intros; apply length_entry_ctxs; exact Hbound).
    pose proof Htrap1 as Htrap1c.
    destruct Htrap1 as (Htl & Htu & Htp).
    assert (Hn : nth (36 * W2N curp1 + 32) ctxs1 (bits.of_Z 32 0) = nth (36 * W2N curp1 + 32) ctxs (bits.of_Z 32 0)).
    { rewrite (Htu (36 * W2N curp1 + 32)%nat ltac:(rewrite Hle; lia) ltac:(rewrite mod36 by lia; discriminate) ltac:(lia)).
      exact (nth_entry_other (W2N curp) (W2N curp1) 32 _ _ ctxs Hbound (proj1 Hpq) ltac:(lia)). }
    assert (Hm : ((36 * W2N curp1) mod 36 = 0)%nat) by (rewrite Nat.mul_comm; apply Nat.mod_mul; lia).
    assert (Hoth : forall regs h, nth (36 * W2N curp1 + 0) (entry_ctxs (W2N curp) regs h ctxs) (bits.of_Z 32 0) = nth (36 * W2N curp1 + 0) ctxs (bits.of_Z 32 0))
      by (intros regs h; exact (nth_entry_other (W2N curp) (W2N curp1) 0 regs h ctxs Hbound (proj1 Hpq) ltac:(lia))).
    rewrite Nat.add_0_r in Hoth.
    assert (Hn0 : nth (36 * W2N curp1) ctxs1 (bits.of_Z 32 0) = nth (36 * W2N curp1) ctxs (bits.of_Z 32 0)).
    { rewrite (Htu (36 * W2N curp1)%nat ltac:(rewrite Hle; lia) ltac:(rewrite Hm; discriminate) ltac:(lia)). exact (Hoth _ _). }
    refine (conj _ (conj _ _)).
    - rewrite Hpc1, Hn. reflexivity.
    - rewrite (dyn_pmpcfg P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1), Hn0. reflexivity.
    - intro D. exact (diff_step (W2N curp) _ _ ctxs ctxs1 Hcurlt Hlen' Htrap1c D).
  Qed.
End ChainSDi.

Print Assumptions ecall_exec_mid_di.

Theorem kernel_switch_first_user_di (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    runsToNonDet.runsTo XS s0
      (fun s1 => exists curp1 ctxs1 qs1 R1 m1 mc1 h21,
         s1 = mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User /\
         Dyn imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 /\ PmpAny h21 /\ UHi (RiscvMachine.getMem m1) /\
         RiscvMachine.getNextPc m1 = Zmod.add (RiscvMachine.getPc m1) (bits.of_Z 32 4) /\
         USt3 (RiscvMachine.getPc m1) (getReg (RiscvMachine.getRegs m1) 1) (getReg (RiscvMachine.getRegs m1) 8) /\
         CtxAll (pr_npn imgP) ctxs1 /\ PmpPc (RiscvMachine.getPc m1) h21 /\
         AbsRun imgP (cs_of (Wd 0) ctxs_img qs_img) (cs_of curp1 ctxs1 qs1) /\
         W2N curp1 = 1%nat /\ RiscvMachine.getPc m1 = ZToReg 0x3000 /\ h_pmpcfg0 h21 = cfgP1 /\ DiffInv ctxs1).
Proof.
  intros Hok DB Hhi s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & _ & _).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  rewrite Hs.
  pose proof (dyn_len imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD) as (_ & Hlt0).
  eapply runsToNonDet.runsTo_weaken;
    [ exact (ecall_exec_mid_di Hled_img imgP (stat2_img E_pcode_ex) ksafeGWS_img eq_refl (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img
               KImageHex.R_img m mc h2 HD Hpa Hhi2 Hnpc Hu Hca Hpp ltac:(exists []; apply CRnil)
               (diff_inv_hdiff _ (Wd 0) ctxs_img eq_refl ltac:(vm_compute in Hlt0; exact Hlt0) diff_inv_img)) | ].
  intros s1 (curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Es1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1 & Hne & Hpc1 & Hcfg1 & Hdi).
  pose proof (dyn_len imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1) as (_ & Hlt).
  assert (Hlt2 : (W2N curp1 < 2)%nat) by (vm_compute in Hlt; exact Hlt).
  assert (Hne0 : W2N curp1 <> 0%nat) by (intro E; apply Hne; rewrite E; vm_compute; reflexivity).
  assert (E1 : W2N curp1 = 1%nat) by lia.
  exists curp1, ctxs1, qs1, R1, m1, mc1, h21.
  refine (conj Es1 (conj HD1 (conj Hpa1 (conj Huh1 (conj Hnn1 (conj Hus1 (conj Hca1 (conj Hpp1 (conj Hab1 (conj E1 (conj _ (conj _ (Hdi diff_inv_img))))))))))))).
  - rewrite Hpc1, E1. vm_compute. reflexivity.
  - rewrite Hcfg1, E1. vm_compute. reflexivity.
Qed.

Print Assumptions kernel_switch_first_user_di.
