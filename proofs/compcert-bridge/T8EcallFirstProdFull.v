(** * T8 : le premier [ecall] du producteur, du démarrage de l'image au contrat du noyau

    [ecall_first_prod_full] : de l'état de départ de l'image : [Dyn] au premier état utilisateur, le segment de 16 pas
    ([segment_main_prod], [Rm DomU (start s') mu], [Rz s']), et, par [ecall_prod_contract] (qualifie [ecall_exec_t]),
    une machine de trappe [m] avec [EcallLink s' m] et la reprise : [a1] vaut [Wspec] et, pour tout [EcallLink s'' m2],
    [ecall_contract_conf] de [s'] à [s'']. *)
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
  t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8KernelSpU.


Theorem ecall_first_prod_full (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m0 mc0 h0, s0 = G0 m0 mc0 h0 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m0 mc0 h0 /\
    exists s' mu mcu,
      DetSteps XS 16 (G0 m0 mc0 h0) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h0) User) /\
      Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (start s') mu /\ Rz s' /\
      RiscvMachine.getPc mu = ZToReg 0x2074 /\
      exists t m mc,
        mpmode t = Machine /\ TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\ EcallLink s' m /\
        runsToNonDet.runsTo XS t
          (fun s2 => exists m2 mc2 h22,
             s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
             (forall x, DomU x -> map.get (RiscvMachine.getMem m) x <> None /\ map.get (RiscvMachine.getMem m2) x <> None) /\
             getReg (RiscvMachine.getRegs m2) 11 =
               Wspec imgP (W2N (Wd 0)) qs_img (getReg (RiscvMachine.getRegs m) 11) (getReg (RiscvMachine.getRegs m) 17)
                 (getReg (RiscvMachine.getRegs m) 10) /\
             forall (addr : compcert.common.Values.block -> Z -> Z) (s'' : st),
               EcallLink s'' m2 ->
               ecall_contract_conf (Confined (fun a => OwnSt (h_pmpcfg0 h0) a \/ CodeReg a) addr) addr s'
                 (getReg (RiscvMachine.getRegs m2) 11) s'').
Proof.
  intros Hok DB Hhi s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & Hpc & _).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  pose proof (dyn_len imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD) as (_ & Hlt).
  assert (Hcfg : h_pmpcfg0 h2 = cfgP0).
  { apply (proj1 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  pose proof (UEnv_of_Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 (stat2_img E_pcode_ex) HD Hhi2) as HE.
  assert (Hok2 : @hw_ok 32 h2) by exact (dyn_hw_ok _ _ _ _ _ _ _ _ HD).
  destruct (segment_main_prod m (h_pmpcfg0 h2) h2 mc HE Hcfg Hpc Hnpc) as (mp' & s' & Hd & HMC & Hinv & R & Hpc' & _ & Hz & _ & _ & _).
  destruct (mp_as_sP DomU h2 _ mp' R) as (mu & mcu & Hmp). subst mp'.
  pose proof (detsteps_runN 16 _ _ Hd) as DS.
  pose proof (modeRun_of_chain User 16 _ _ Hd HMC) as HU16.
  assert (Hpcm : RiscvMachine.getPc (getMachine (mpbase (sP mu mcu (of_hw h2) User))) = ZToReg 0x2074).
  { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp0 & _). cbn [pc start] in Hpp0. exact (eq_trans (eq_sym Hpp0) Hpc'). }
  destruct (ufetchable_ecall_prod m (h_pmpcfg0 h2) h2 _ HE Hcfg Hinv Hpcm) as (Hf & Hal).
  cbn in Hf, Hal.
  assert (Hdiff := diff_inv_hdiff _ (Wd 0) ctxs_img eq_refl ltac:(first [lia | (vm_compute; lia)]) diff_inv_img).
  destruct (ecall_prod_contract (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD Hpa Hhi2 Hnpc Hu Hca Hpp
              ltac:(exists []; apply CRnil) Hdiff Hok2 s' 16 mu mcu DS HU16 R Hf Hal Hz)
    as (t & me & mce & Hm & TS & Hl & Hrun).
  exists s', mu, mcu. destruct R as (Rm0 & _).
  refine (conj DS (conj Rm0 (conj Hz (conj Hpcm _)))).
  exists t, me, mce. exact (conj Hm (conj TS (conj Hl Hrun))).
Qed.

Print Assumptions ecall_first_prod_full.
