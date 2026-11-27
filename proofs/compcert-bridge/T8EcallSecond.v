(** * T8 : le second [ecall] du producteur (celui de [sys_yield]), du reset utilisateur

    [ecall_second_prod_full] : après le premier [ecall] ([ecall_first_resume_regs]), à la reprise [s2 = sP m2 mc2 (of_hw h22) User]
    (tour suivant du producteur, [pc] 0x2078, [x8 = 0], [x1 = 0x2048]), 10 pas déterministes ([segment_loop_nz], octet [msg[1]] non nul)
    mènent à l'[ecall] de [sys_yield] (0x2094, [x17 = 0], [x8 = 1], [x1 = 0x206c]) ; l'application d'[ecall_prod_contract] à cet
    état donne la trappe, [EcallLink s'' me2] et le contrat de l'[ecall] pour toute machine de reprise. *)
Require Import Coq.Lists.List.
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
Require Import processor.KernelUSysR.
Require Import KChain9 KChain10 KIsoMem.
Require Import coqutil.Word.LittleEndianList.
Require Import KHwInv KImageHex2 t8.T8Kernel processor.KernelPmpProc processor.KernelPmpSnip.
Require KOut KImageHex.
Require compcert.common.Memory compcert.common.Values compcert.common.AST compcert.lib.Integers.
Require Import t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Validate t8.T8Real.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3 t8.T8LinkSegCons.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).


Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8EcallFirstProd t8.T8EcallFirstProdBootEnv t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallStep t8.T8LinkSegMain5
  t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8KernelSpU t8.T8EcallFirstRegs t8.T8LinkLoop2.


Theorem ecall_second_prod_full (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      EcallLink s' mu /\ RiscvMachine.getPc mu = ZToReg 0x2074 /\
      runsToNonDet.runsTo XS t
        (fun s2 => exists curp2 ctxs2 qs2 R2 m2 mc2 h22,
             s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
             Dyn imgP curp2 ctxs2 qs2 R2 m2 mc2 h22 /\ W2N curp2 = 0%nat /\
             RiscvMachine.getPc m2 = ZToReg 0x2078 /\
             exists s'' mu2 mcu2,
               DetSteps XS 10 s2 (mkMPrivMachine (mkMetricRiscvMachine mu2 mcu2) (of_hw h22) User) /\
               Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (start s'') mu2 /\ Rz s'' /\
               RiscvMachine.getPc mu2 = ZToReg 0x2094 /\
               getr s'' 17 = ZToReg 0 /\ getr s'' 1 = ZToReg 0x206c /\ getr s'' 8 = ZToReg 1 /\
               exists t2 me2 mce2,
                 mpmode t2 = Machine /\
                 TrapState h22 (mkMPrivMachine (mkMetricRiscvMachine me2 mce2) (of_hw h22) User) t2 /\ EcallLink s'' me2 /\
                 runsToNonDet.runsTo XS t2
                   (fun s3 => exists m3 mc3 h23,
                      s3 = mkMPrivMachine (mkMetricRiscvMachine m3 mc3) (of_hw h23) User /\
                      (forall x, DomU x -> map.get (RiscvMachine.getMem me2) x <> None /\ map.get (RiscvMachine.getMem m3) x <> None) /\
                      getReg (RiscvMachine.getRegs m3) 11 =
                        Wspec imgP (W2N curp2) qs2 (getReg (RiscvMachine.getRegs me2) 11) (getReg (RiscvMachine.getRegs me2) 17)
                          (getReg (RiscvMachine.getRegs me2) 10) /\
                      forall (addr : compcert.common.Values.block -> Z -> Z) (s3' : st),
                        EcallLink s3' m3 ->
                        ecall_contract_conf (Confined (fun a => OwnSt (h_pmpcfg0 h22) a \/ CodeReg a) addr) addr s''
                          (getReg (RiscvMachine.getRegs m3) 11) s3')).
Proof.
  intros Hok DB Hhi s0 Hs0.
  destruct (ecall_first_resume_regs mb h Hok DB Hhi s0 Hs0)
    as (m & mc & h2 & Hs & HD & s' & mu & mcu & t & DS & TS & Hl & Hpc & H8s & H1s & EqS & HU0 & Hpc0 & Hcfg0 & Hrun).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  exists s', mu, mcu, t. refine (conj DS (conj TS (conj Hl (conj Hpc _)))).
  eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
  intros s2 (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & Es & HD2 & Hnpc2 & HE2 & Hdom & Hl2 & Hpc2s & H8r & H1r
             & Hpa2 & Huh2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2 & Hcon).
  subst s2. exists curp2, ctxs2, qs2, R2, m2, mc2, h22.
  assert (Hpc2 : RiscvMachine.getPc m2 = pcZ 0x2078) by (unfold reduce in Hpc2s; cbn [pc] in Hpc2s; exact Hpc2s).
  refine (conj eq_refl (conj HD2 (conj Hw2 (conj Hpc2 _)))).
  assert (Hcfg2 : h_pmpcfg0 h22 = cfgP0).
  { apply (proj1 (proj2 Hpp2)). rewrite Hpc2. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  assert (Hok2 : @hw_ok 32 h22) by exact (dyn_hw_ok _ _ _ _ _ _ _ _ HD2).
  pose proof (dyn_len imgP curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2) as (_ & Hlt).
  assert (Hlt2 : (W2N curp2 < 2)%nat) by (first [lia | (vm_compute; lia)]).
  assert (Hnpc : RiscvMachine.getNextPc m2 = Utility.add (RiscvMachine.getPc m2) (ZToReg 4)) by exact Hnpc2.
  destruct (segment_loop_nz m2 (h_pmpcfg0 h22) h22 mc2 0 101 HE2 Hcfg2 ltac:(lia) ltac:(lia) Hpc2 Hnpc H1r H8r
              ltac:(vm_compute; reflexivity))
    as (mp' & s'' & Hd & HMC & Hinv & R & Hpc' & H17 & H1 & H8 & Hz & HeqS).
  destruct (mp_as_sP DomU h22 _ mp' R) as (mu2 & mcu2 & Hmp). subst mp'.
  pose proof (detsteps_runN 10 _ _ Hd) as DS2.
  pose proof (modeRun_of_chain User 10 _ _ Hd HMC) as HU10.
  assert (Hpcm : RiscvMachine.getPc (getMachine (mpbase (sP mu2 mcu2 (of_hw h22) User))) = ZToReg 0x2094).
  { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp0 & _). cbn [pc start] in Hpp0. exact (eq_trans (eq_sym Hpp0) Hpc'). }
  destruct (ufetchable_ecall_yield m2 (h_pmpcfg0 h22) h22 _ HE2 Hcfg2 Hinv Hpcm) as (Hf & Hal).
  cbn in Hf, Hal.
  assert (Hdiff := diff_inv_hdiff _ curp2 ctxs2 eq_refl Hlt2 HDI2).
  destruct (ecall_prod_contract (cs_of (Wd 0) ctxs_img qs_img) curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2 Hpa2 Huh2 Hnpc2 Hus2 Hca2 Hpp2
              Hab2 Hdiff Hok2 s'' 10 mu2 mcu2 DS2 HU10 R Hf Hal Hz)
    as (t2 & me2 & mce2 & Hm & TS2 & Hl3 & Hrun2).
  exists s'', mu2, mcu2. destruct R as (Rm0 & _).
  refine (conj DS2 (conj Rm0 (conj Hz (conj Hpcm (conj H17 (conj H1 (conj H8 _))))))).
  exists t2, me2, mce2. exact (conj Hm (conj TS2 (conj Hl3 Hrun2))).
Qed.

Print Assumptions ecall_second_prod_full.
