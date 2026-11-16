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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3 t8.T8LinkSegCons.
Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8LinkSegModes t8.T8LinkSegModesC
  t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkConsB t8.T8LinkConsC3 t8.T8LinkConsLoop t8.T8RoundGen t8.T8RoundCon t8.T8ConsRound t8.T8EcallFirstRegs t8.T8LinkPriv8
  t8.T8Rz t8.T8LinkSegRz t8.T8TrapEntry t8.T8EcallStep t8.T8Link.
Require Import t8.T8EcallFirstProdBootEnv t8.T8EcallFirstProd t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain9 t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8ExecOutCongr t8.T8EcallLinkAsm.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).


(** * T8 : forme de l'état rendu par le noyau à chaque reprise (interface de la voie B)

    [econ_shape] / [econc_shape] : de [ECON] / [ECONC] on tire, sans aucune hypothèse sur la mémoire de CompCert, que l'état réduit de
    reprise [reduce m2] vaut l'état réduit [s_e] de l'[ecall] sauf [a1] : tous les registres [x < MB] hors [x11] sont ceux de [s_e], [x11] est
    la valeur rendue par le noyau, [pc] avance de 4.  Pour tout tour (producteur : [producer_rounds_con] ; consommateur : [consumer_rounds_nm]),
    c'est la forme que la simulation redémarrée à [reduce m2] doit retrouver ([srel] de l'état CompCert après l'appel externe). *)

Definition SHAPE (s_e s1 : st) (a1 : W) : Prop :=
  (forall x, 0 <= x < MB -> x <> 11 -> regs s1 x = regs s_e x) /\ regs s1 11 = a1 /\ pc s1 = Utility.add (pc s_e) (ZToReg 4).

Lemma confined_empty (UR : W -> Prop) : Confined UR (fun _ _ => 0) compcert.common.Memory.Mem.empty.
Proof.
  intros blk o n Hld. exfalso. apply compcert.common.Memory.Mem.load_valid_access in Hld.
  destruct Hld as (Hp & _). specialize (Hp o ltac:(cbn; lia)).
  exact (compcert.common.Memory.Mem.perm_empty blk o compcert.common.Memtype.Cur _ Hp).
Qed.

Theorem econ_shape e k x1 s2 : ECON e k x1 s2 ->
  exists m2 mc2 h22 s_e me, s2 = sP m2 mc2 (of_hw h22) User /\ EcallLink s_e me /\ pc s_e = ZToReg e /\ getr s_e 8 = ZToReg k /\ getr s_e 1 = ZToReg x1 /\ SHAPE s_e (reduce m2) (getReg (RiscvMachine.getRegs m2) 11).
Proof.
  intros (m2 & mc2 & h22 & s_e & me & E & Hl & Hp & H8 & H1 & Hc).
  exists m2, mc2, h22, s_e, me. refine (conj E (conj Hl (conj Hp (conj H8 (conj H1 _))))).
  destruct (Hc _ _ (confined_empty _)) as (A & B & C & _). exact (conj A (conj B C)).
Qed.

Theorem econc_shape e x1 s2 : ECONC e x1 s2 ->
  exists m2 mc2 h22 s_e me qs0, s2 = sP m2 mc2 (of_hw h22) User /\ EcallLink s_e me /\ pc s_e = ZToReg e /\
    getr s_e 1 = ZToReg x1 /\
    getReg (RiscvMachine.getRegs m2) 11 =
      Wspec imgP 1%nat qs0 (getReg (RiscvMachine.getRegs me) 11) (getReg (RiscvMachine.getRegs me) 17) (getReg (RiscvMachine.getRegs me) 10) /\
    SHAPE s_e (reduce m2) (getReg (RiscvMachine.getRegs m2) 11).
Proof.
  intros (m2 & mc2 & h22 & s_e & me & qs0 & E & Hl & Hp & H1 & Hw & Hc).
  exists m2, mc2, h22, s_e, me, qs0. refine (conj E (conj Hl (conj Hp (conj H1 (conj Hw _))))).
  destruct (Hc _ _ (confined_empty _)) as (A & B & C & _). exact (conj A (conj B C)).
Qed.

Print Assumptions econ_shape.
Print Assumptions econc_shape.
