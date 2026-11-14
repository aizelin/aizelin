(** * T8 (B1'', assemblage) : EcallLink et contrat du noyau pour la MÊME machine de trappe

    DÉMONTRÉ : [ecall_prod_contract] : depuis un état utilisateur [G0 m0 mc0 h0] de l'image, si le segment déterministe de
    [n] pas atteint [u] sur un [ecall] ([DetSteps], mode User, [Rpm] de sortie, [ufetchable]), alors il existe l'état de
    trappe [t] et une machine [m] avec [TrapState h0 (m, User) t], [EcallLink s m] ET le contrat du noyau
    ([runsTo XS t (… EcallLink s' m2 -> ecall_contract_conf …)]) pour ce même [m].  Composition de
    [T8EndT.ecall_end_to_end_conf_t] et de [T8EcallLinkFinal.ecall_link_prod_u]. *)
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
Require Import t8.T8KernelSp t8.T8KernelSpU t8.T8End t8.T8EndT t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallLinkAsm t8.T8EcallStep t8.T8EcallLinkFinal t8.T8RunsToDet.
Local Open Scope Z_scope.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).



Existing Instance FE310ExtSpec.FE310_mmio.

Theorem ecall_prod_contract cs curp ctxs qs R m0 mc0 h0
  (HD : Dyn imgP curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
  (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
  (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
  (Hctx : CtxAll (pr_npn imgP) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun imgP cs (cs_of curp ctxs qs))
  (Hdiff : cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))) <>
           cfg_of_snip (Zmod.unsigned (nth (36 * ((W2N curp + 1) mod pr_npn imgP)) ctxs (bits.of_Z 32 0))))
  (Hok : @hw_ok 32 h0) (s : st) n (mu : RiscvMachine.RiscvMachine) mcu
  (HDet : DetSteps KHwInv.XS n (G0 m0 mc0 h0) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h0) User))
  (HU : forall k m, (k < n)%nat -> DetSteps KHwInv.XS k (G0 m0 mc0 h0) m -> mpmode m = User)
  (HR : Rpm DomU (of_hw h0) User (start s) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h0) User))
  (Hf : ufetchable h0 (RiscvMachine.getPc mu) (RiscvMachine.getMem mu) (RiscvMachine.getXAddrs mu) (CSRInstruction Ecall))
  (Hal : Zmod.unsigned (RiscvMachine.getPc mu) mod 4 = 0) (HRz : Rz s) :
  exists t m mc,
    mpmode t = Machine /\ TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\ EcallLink s m /\
    runsToNonDet.runsTo XS t
      (fun s2 => exists m2 mc2 h22,
         s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
         (forall x, DomU x -> map.get (RiscvMachine.getMem m) x <> None /\ map.get (RiscvMachine.getMem m2) x <> None) /\
         getReg (RiscvMachine.getRegs m2) 11 =
           Wspec imgP (W2N curp) qs (getReg (RiscvMachine.getRegs m) 11) (getReg (RiscvMachine.getRegs m) 17) (getReg (RiscvMachine.getRegs m) 10) /\
         forall (addr : compcert.common.Values.block -> Z -> Z) (s' : st),
           EcallLink s' m2 ->
           ecall_contract_conf (Confined (fun a => OwnSt (h_pmpcfg0 h0) a \/ CodeReg a) addr) addr s (getReg (RiscvMachine.getRegs m2) 11) s').
Proof.
  pose proof (ecall_end_to_end_conf_t cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs Hdiff) as UT0.
  destruct (ecall_link_prod_u h0 s (G0 m0 mc0 h0) n mu mcu _ Hok HDet HU HR Hf Hal UT0
              (fun v Hv => proj1 Hv) HRz) as (t & Qt & HL).
  destruct Qt as (Hm & m & mc & TS & Hal_m & Hrt).
  exists t, m, mc. refine (conj Hm (conj TS (conj (HL m mc TS Hal_m) _))).
  eapply runsToNonDet.runsTo_weaken; [exact Hrt|].
  intros s2 (m2 & mc2 & h22 & Hs2 & Hdom & Hw & Hc).
  exists m2, mc2, h22. refine (conj Hs2 (conj Hdom (conj Hw _))).
  intros addr s' Ls'. exact (Hc addr s s' (HL m mc TS Hal_m) Ls').
Qed.

Print Assumptions ecall_prod_contract.
