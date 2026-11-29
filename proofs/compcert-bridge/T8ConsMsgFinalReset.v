(** * T8 : [consumer_msg_final_log] depuis le reset de l image

    [consumer_msg_final_reset] : [T8ConsMsgFinalL.consumer_msg_final_log] avec le depart [mb := KReset.mach_img2 regs] (pc 0, RAM = l image du
    [.hex], journal vide, registres [regs] initialises quelconques).  [DynBoot] et [UHi] viennent de [KReset.dynboot_hex2] ; le journal de depart
    vide est celui de [mach_img2] ; reste la precondition de [KFinalC.system_runs_hex_C] ([hw_okM h], [regs_initialized regs], [StRet ... s0]
    sur [img_mem]).  Aucun temoin de ce [s0] dans T8.  Conclusion : celle de [consumer_msg_final_log]. *)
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
Require Import KChain9 KChain10 KIsoMem.
Require Import coqutil.Word.LittleEndianList.
Require Import KHwInv KImageHex2 t8.T8Kernel processor.KernelPmpProc processor.KernelPmpSnip.
Require KOut KImageHex.
Require compcert.common.Memory compcert.common.Values compcert.common.AST compcert.lib.Integers.
Require Import t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Validate t8.T8Real.
Require Import t8.T8RoundSim t8.T8RoundSimC.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3 t8.T8LinkSegCons.
Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8LinkSegModes t8.T8LinkSegModesC
  t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkConsB t8.T8LinkConsC3 t8.T8LinkConsLoop t8.T8RoundGen t8.T8EcallFirstRegs t8.T8LinkPriv8
  t8.T8Rz t8.T8LinkSegRz t8.T8TrapEntry t8.T8EcallStep t8.T8Link.
Require Import t8.T8EcallFirstProdBootEnv t8.T8EcallFirstProd t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain9 t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8ExecOutCongr t8.T8EcallLinkAsm.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Require Import t8.T8ConsRound t8.T8KernelSp KTwoRun t8.T8StepsRed.
Require Import t8.T8KernelQ.
Require KHwOut.
Local Notation word := (bits 32).

Require Import t8.T8ConsSimRounds t8.T8ConsSimEnd t8.T8ConsQ t8.T8ConsMsgSimW t8.T8ConsMsgSim t8.T8ConsMsgFirst t8.T8ConsMsgOut t8.T8ConsMsgFinal.
Require Import t8.T8ConsRoundK t8.T8EcallFirstSimC t8.T8RoundOk t8.T8RoundSimC.
Require Import t8.T8Cons t8.T8Consumer.
Require t8.T8Prod.
Require Import compcert.lib.Integers compcert.common.Globalenvs compcert.common.Memory.
Import ListNotations.
Local Open Scope Z_scope.

Require Import KReset KFinalC.
Require t8.T8ConsMsgFinalL t8.T8StRetWitness.
Local Opaque KImageHex.img_mem.

Section FinalReset.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0.
Variable Hinst : Events.external_functions_sem = T8Sem.sys_sem.

Theorem consumer_msg_final_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (fst (exec_list boot_head regs h)) KImageHex.img_mem xs_img2 nil (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\
    runsToNonDet.runsTo XS s0 (fun s3 =>
      (PRSCA (cs_of (Wd 0) ctxs_img qs_img) 0x3068 0x3030 0 s3 /\
       getr (reduce (getMachine (mpbase s3))) 11 = ZToReg (Int.unsigned (T8Prod.kb 0)) /\
       exists R, RXD Hp m0 1 R /\ SIMSCm Hp m0 R (T8Prod.kb 0) s3 /\
         PostCm Hp m0 R (T8Prod.kb 0) (sw_state (redR (Jalr 0 1 0) (redR (Addi 10 11 0) (reduce (getMachine (mpbase s3)))))) /\
         getr (sw_state (redR (Jalr 0 1 0) (redR (Addi 10 11 0) (reduce (getMachine (mpbase s3)))))) 12 =
           Utility.sll (ZToReg (Int.unsigned (T8Prod.kb 0)) : word) 16) /\
      exists m2 mc2 h22, s3 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
        RiscvMachine.getLog m2 = KOut.outlog 0 /\
        UT s3 (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = ZToReg 268509196) (fun m x => UEnv cfgP1 m x h22)
                 (KOut.outlog 1) h22)).
Proof.
  intros Hok Hregs s0 Hs0.
  destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  exact (T8ConsMsgFinalL.consumer_msg_final_log Hp m0 Hm0 Hinst (mach_img2 regs) h Hok DB Hhi eq_refl s0 Hs0).
Qed.

(** Sans hypothese sur [s0] : [T8StRetWitness.stret_exists] fournit un [s0] qui verifie [StRet], et la conclusion tient pour lui. *)
Theorem consumer_msg_final_reset_ex (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  exists s0, StRet (fst (exec_list boot_head regs h)) KImageHex.img_mem xs_img2 nil (hboot h) s0 /\
  exists m mc h2, s0 = G0 m mc h2 /\
    runsToNonDet.runsTo XS s0 (fun s3 =>
      (PRSCA (cs_of (Wd 0) ctxs_img qs_img) 0x3068 0x3030 0 s3 /\
       getr (reduce (getMachine (mpbase s3))) 11 = ZToReg (Int.unsigned (T8Prod.kb 0)) /\
       exists R, RXD Hp m0 1 R /\ SIMSCm Hp m0 R (T8Prod.kb 0) s3 /\
         PostCm Hp m0 R (T8Prod.kb 0) (sw_state (redR (Jalr 0 1 0) (redR (Addi 10 11 0) (reduce (getMachine (mpbase s3)))))) /\
         getr (sw_state (redR (Jalr 0 1 0) (redR (Addi 10 11 0) (reduce (getMachine (mpbase s3)))))) 12 =
           Utility.sll (ZToReg (Int.unsigned (T8Prod.kb 0)) : word) 16) /\
      exists m2 mc2 h22, s3 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
        RiscvMachine.getLog m2 = KOut.outlog 0 /\
        UT s3 (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = ZToReg 268509196) (fun m x => UEnv cfgP1 m x h22)
                 (KOut.outlog 1) h22)).
Proof.
  intros Hok Hregs.
  destruct (t8.T8StRetWitness.stret_exists h regs Hok) as (s0 & Hs0).
  exists s0. split; [exact Hs0 | exact (consumer_msg_final_reset h regs Hok Hregs s0 Hs0)].
Qed.

End FinalReset.

Print Assumptions consumer_msg_final_reset.
Print Assumptions consumer_msg_final_reset_ex.
