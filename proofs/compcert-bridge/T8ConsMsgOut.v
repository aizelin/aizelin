(** * T8 : chemin avec message du consommateur, effet machine du [sw] vers le port de sortie

    [cons_msg_out] : de la reprise après [sys_recv] (pc 0x3068, [x1 = 0x3030], [x11 = v <> 0xFFFFFFFF]), sous [UEnv cfgP1] et
    [Hled_img] (le port 0x1001200c est un périphérique de la plateforme), toute exécution de la machine privilégiée ([UTs],
    [runsTo XS]) atteint le trap de l'[ecall] de [sys_yield] (0x3074) avec le journal [mmioStoreEvent 0x1001200c (v << 16) :: lg] :
    le [sw] à 0x3044 est exécuté (PMP de [cfgP1] : [gate_mmio]) et écrit [v << 16] sur le port.  Ce résultat vient de
    [KernelUCons.cphase_after_recv] (chemin non déterministe [XS], tous les pas, [sw] compris).
    [cons_msg_out_b] : même énoncé pour la machine [mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User] et les hypothèses de
    départ de [T8ConsMsgSeg.segment_cons_msg] (plus [hw_ok h]) : même état de départ que ce segment.
    [cons_msg_out_first] : pour [v = msgw 0] (premier octet de [msg]) et le journal [outlog 0], le journal après le [sw] est
    [outlog 1] ([KOut.outlog], forme du journal de [KHwOutCore.hw_output]) ; [wk_0_msgw] : [T8ProdQueue.wk 0 = msgw 0].
    NON FAIT : le lien du journal initial à celui d'une exécution du système ([HInvO] de [KHwOut] : [getLog = outlog j] à la
    première reprise du consommateur). *)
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

Require KOut KImageHex2.
Require Import t8.T8ProdQueue t8.T8ConsMsgSeg.
Local Notation word := (bits 32).

Theorem cons_msg_out (regs : @Interface.map.rep Z word KCompile.localsL32) (mem : @Interface.map.rep word Init.Byte.byte KCompile.mem32) (xa : @XAddrs 32) (lg : list LogItem) (h : HW)
  (HE : UEnv cfgP1 mem xa h) (Hra : getReg regs 1 = pcZ 0x3030)
  (Hv : Utility.reg_eqb (getReg regs 11) (ZToReg (-1)) = false) :
  UTs (USt (pcZ 0x3068) regs mem xa lg h)
    (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = ZToReg 268509196) (fun m x => UEnv cfgP1 m x h)
       (mmioStoreEvent (n := 4) (pcZ 0x1001200c) (regToInt32 (Utility.sll (getReg regs 11) 16)) :: lg) h).
Proof.
  pose proof (cphase_after_recv KImageHex2.Hled_img regs mem xa lg h HE Hra) as H.
  unfold cons_out, cy_a in H. rewrite Hv in H. exact H.
Qed.

Lemma wk_0_msgw : wk 0 = msgw 0.
Proof. vm_compute. reflexivity. Qed.

Theorem cons_msg_out_first (regs : @Interface.map.rep Z word KCompile.localsL32) (mem : @Interface.map.rep word Init.Byte.byte KCompile.mem32) (xa : @XAddrs 32) (h : HW)
  (HE : UEnv cfgP1 mem xa h) (Hra : getReg regs 1 = pcZ 0x3030) (H11 : getReg regs 11 = msgw 0) :
  UTs (USt (pcZ 0x3068) regs mem xa (KOut.outlog 0) h)
    (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = ZToReg 268509196) (fun m x => UEnv cfgP1 m x h) (KOut.outlog 1) h).
Proof.
  assert (Hv : Utility.reg_eqb (getReg regs 11) (ZToReg (-1)) = false) by (rewrite H11; vm_compute; reflexivity).
  pose proof (cons_msg_out regs mem xa (KOut.outlog 0) h HE Hra Hv) as H.
  rewrite H11 in H. exact H.
Qed.

Theorem cons_msg_out_b (b : RiscvMachine.RiscvMachine) h mc (v : word) (Hok : @hw_ok 32 h)
  (HU : UEnv cfgP1 (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h)
  (Hpc : RiscvMachine.getPc b = pcZ 0x3068)
  (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4))
  (H1 : getr (reduce b) 1 = ZToReg 0x3030) (H11 : getr (reduce b) 11 = v)
  (Hv : Utility.reg_eqb v (ZToReg (-1)) = false) :
  UT (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User)
    (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = ZToReg 268509196) (fun m x => UEnv cfgP1 m x h)
       (mmioStoreEvent (n := 4) (pcZ 0x1001200c) (regToInt32 (Utility.sll v 16)) :: RiscvMachine.getLog b) h).
Proof.
  assert (E1 : getReg (RiscvMachine.getRegs b) 1 = pcZ 0x3030) by exact H1.
  assert (E11 : getReg (RiscvMachine.getRegs b) 11 = v) by exact H11.
  assert (Hv' : Utility.reg_eqb (getReg (RiscvMachine.getRegs b) 11) (ZToReg (-1)) = false) by (rewrite E11; exact Hv).
  pose proof (cons_msg_out (RiscvMachine.getRegs b) (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) (RiscvMachine.getLog b) h HU E1 Hv') as H.
  rewrite E11 in H.
  refine (H _ _).
  refine (conj Hok (ex_intro _ b (ex_intro _ mc (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))))))).
  rewrite Hnpc, Hpc. reflexivity.
Qed.

Print Assumptions cons_msg_out_b.

Print Assumptions cons_msg_out.
Print Assumptions wk_0_msgw.
Print Assumptions cons_msg_out_first.
