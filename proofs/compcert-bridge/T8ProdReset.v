(** * T8 : [producer_end_to_end] depuis le reset de l'image

    [producer_end_to_end_reset] : [producer_end_to_end] avec le départ [mb := KReset.mach_img2 regs] : pc 0, RAM = l'image du
    [.hex] ([img_mem], [xs_img2]), journal vide, registres [regs] initialisés quelconques.  [DynBoot] et [UHi] sont fournis par
    [KReset.dynboot_hex2] ; le reste de la précondition est celle de [KFinalC.system_runs_hex_C] ([hw_okM h], [regs_initialized],
    [StRet … s0] sur [img_mem]).  Les hypothèses de départ de [producer_end_to_end] sont donc satisfaites par le reset de l'image ;
    la conclusion est la sienne (pour tout [n], [PRS], [RX n S'], [SIMS]), sous [Hp], [Hm0] (démontrée : [T8Prod.init_mem_ex]) et [Hinst]. *)
Require Import Coq.Lists.List.
Require Import t8.T8Sem.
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
  t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8LinkLoop3 t8.T8ExecOutCongr t8.T8EcallLinkAsm t8.T8EcallProd t8.T8RoundGen t8.T8EcallFirstRegs t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkDet t8.T8LinkSegMain t8.T8LinkSegMain2 t8.T8LinkSegMain3 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8Rz t8.T8LinkSegRz.
Require Import t8.T8RoundSim t8.T8StepsRed t8.T8LoopRound t8.T8Link t8.T8ConfRun t8.T8Prod t8.T8Producer t8.T8Conf.

Require Import compcert.common.Globalenvs compcert.riscV.Asm.
Require Import t8.T8FirstSeg t8.T8EcallFirstSim t8.T8RoundOk t8.T8RoundSeg t8.T8RoundSegB t8.T8RoundSegC t8.T8EcallFirstRegs t8.T8ProdSimRounds t8.T8Prod t8.T8Producer.


Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Events compcert.common.Memory.

Require Import t8.T8ProdSimEnd.
Require Import KReset KFinalC.
Require t8.T8StRetWitness.
Local Notation word := (bits 32).
Local Opaque KImageHex.img_mem.

Theorem producer_end_to_end_reset (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0)
  (Hinst : external_functions_sem = T8Sem.sys_sem)
  (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (fst (exec_list boot_head regs h)) KImageHex.img_mem xs_img2 nil (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      EcallLink s' mu /\ RiscvMachine.getPc mu = ZToReg 0x2074 /\
      forall n, runsToNonDet.runsTo XS t
        (fun s => PRS (cs_of (Wd 0) ctxs_img qs_img) 0x2078 0x2048 (nxtn n 0) s /\
                  exists S', T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
                               T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S' (T8Prod.mD m0) /\
                             SIMS Hp m0 S' (nxtn n 0) s).
Proof.
  intros Hok Hregs.
  destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  exact (producer_end_to_end Hp m0 Hm0 Hinst (mach_img2 regs) h Hok DB Hhi).
Qed.

(** Sans hypothese sur [s0] : [T8StRetWitness.stret_exists] fournit un [s0] qui verifie [StRet], et la conclusion tient pour lui. *)
Theorem producer_end_to_end_reset_ex (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0)
  (Hinst : external_functions_sem = T8Sem.sys_sem)
  (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  exists s0, StRet (fst (exec_list boot_head regs h)) KImageHex.img_mem xs_img2 nil (hboot h) s0 /\
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      EcallLink s' mu /\ RiscvMachine.getPc mu = ZToReg 0x2074 /\
      forall n, runsToNonDet.runsTo XS t
        (fun s => PRS (cs_of (Wd 0) ctxs_img qs_img) 0x2078 0x2048 (nxtn n 0) s /\
                  exists S', T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
                               T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S' (T8Prod.mD m0) /\
                             SIMS Hp m0 S' (nxtn n 0) s).
Proof.
  intros Hok Hregs.
  destruct (t8.T8StRetWitness.stret_exists h regs Hok) as (s0 & Hs0).
  exists s0. split; [exact Hs0 | exact (producer_end_to_end_reset Hp m0 Hm0 Hinst h regs Hok Hregs s0 Hs0)].
Qed.

Print Assumptions producer_end_to_end_reset.
Print Assumptions producer_end_to_end_reset_ex.
