(** * T8 : l octet recu par le consommateur est la tete de la file 0 (generalisation de [T8ConsQ.wspec_cons_first])

    [wspec_cons_head] : au [sys_recv] du processus 1 (a7 = 2, a0 = 0 : endpoint 0), si la file 0 du noyau est [w :: r], l octet rendu dans a1
    est [w], quel que soit a1 avant l appel.  [wspec_cons_log] : si la file 0 est le suffixe [q] d un journal d envois [lg = del ++ q]
    (c est la forme que donnent [PRSL] et [T8ProdQueue2.producer_queue2] avec [lg = sentb n]), l octet rendu est l element [length del]
    du journal : le [(length del + 1)]-ieme octet envoye par le producteur. *)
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
Require KHwOutCore.
Local Notation word := (bits 32).


Lemma wspec_cons_head (qs : list (list word * list word)) (a w : word) (r : list word) (Hq : KOut.q1of qs = w :: r) :
  Wspec imgP 1%nat qs a (ZToReg 2 : word) (ZToReg 1 : word) = w.
Proof.
  unfold Wspec.
  replace (andb (Z.eqb (Zmod.unsigned (ZToReg 2 : word)) 2) (Nat.ltb (W2N (ZToReg 1 : word)) (pr_nen imgP))) with true by (vm_compute; reflexivity).
  replace (Nat.eqb (W2N (nth (W2N (ZToReg 1 : word)) (pr_dsts imgP) (bits.of_Z 32 0))) (W2N (nth 1%nat (pr_doms imgP) (bits.of_Z 32 0)))) with true
    by (vm_compute; reflexivity).
  replace (W2N (ZToReg 1 : word)) with 1%nat by (vm_compute; reflexivity).
  unfold KOut.q1of in Hq. rewrite Hq. reflexivity.
Qed.

Lemma wspec_cons_log (qs : list (list word * list word)) (a : word) (lg del q : list word) (Hlg : lg = (del ++ q)%list)
  (Hq : KOut.q1of qs = q) (w : word) (r : list word) (Hqw : q = w :: r) :
  Wspec imgP 1%nat qs a (ZToReg 2 : word) (ZToReg 1 : word) = w /\ nth (Datatypes.length del) lg (ZToReg 0 : word) = w.
Proof.
  split.
  - exact (wspec_cons_head qs a w r (eq_trans Hq Hqw)).
  - rewrite Hlg, Hqw. rewrite List.app_nth2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Print Assumptions wspec_cons_head.
Print Assumptions wspec_cons_log.
