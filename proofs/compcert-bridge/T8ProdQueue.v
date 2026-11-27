(** * T8 : octets envoyés par le producteur (définitions)

    [wk i] : l'octet d'indice [i] de [msg] ; [sentb n] : les [n + 1] octets envoyés après [n] tours ([wk (nxtn j 0)]).  Les énoncés
    sur la file du noyau sont dans [T8ProdQueue2.producer_queue2] (journal [= sentb n], [n <= 3]) et
    [T8ProdQueue3.producer_queue_sub] (sous-suite, tout [n]).  L'ancien théorème conditionnel [producer_queue] et ses hypothèses
    [RoundJoint] (sans garde de capacité, fausse à file pleine) et [StartLog] sont retirés : [StartLog] est le cas [n = 0] de
    [producer_queue2] (journal [[wk 0]]). *)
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

Require Import t8.T8ProdSimEnd t8.T8RoundConA t8.T8RoundConB t8.T8KernelAct t8.T8MsgQueue.
Local Notation word := (bits 32).

(** Les octets envoyés par le producteur : l'octet envoyé quand l'indice de boucle vaut [i] est [kb i] (caractère [i] du tableau
    [msg], [T8Prod.kb]) ; le noyau le reçoit dans [a1] (registre 11). *)
Definition wk (i : Z) : word := ZToReg (Int.unsigned (T8Prod.kb i)).

(** Les [n + 1] octets envoyés après [n] tours de boucle : celui du premier [ecall] (indice 0), puis un par tour (indice [nxtn j 0]). *)
Definition sentb (n : nat) : list word := List.map (fun j => wk (nxtn j 0)) (List.seq 0 (S n)).

Lemma sentb_S n : sentb (S n) = (sentb n ++ [wk (nxtn (S n) 0)])%list.
Proof.
  unfold sentb. rewrite List.seq_S. rewrite List.map_app. reflexivity.
Qed.

Lemma sentb_0 : sentb 0 = [wk 0].
Proof. reflexivity. Qed.
