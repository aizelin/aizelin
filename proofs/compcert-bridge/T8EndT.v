(** * T8 (B1'', raccord) : le contrat du noyau pour la machine de trappe [m] de l'état [t] de [phaseS]

    DÉMONTRÉ : [ecall_end_to_end_conf_t] : [UT (G0 …) (fun t => mode Machine /\ exists m mc, TrapState h0 (m, mc, User) t /\
    [pc m] aligné /\ runsTo XS t (… forall s s', EcallLink s m -> EcallLink s' m2 -> ecall_contract_conf …))].  La machine
    [m] est celle de la trappe de [t] (et non un [m] existentiel après le noyau) : avec [T8EcallLinkFinal.ecall_link_prod_u]
    et [T8TrapEntry.trap_entry_phase] on obtient [EcallLink s m] pour ce [m] exactement. *)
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
Require Import t8.T8KernelSp t8.T8KernelSpU t8.T8End.
Local Open Scope Z_scope.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).


Existing Instance FE310ExtSpec.FE310_mmio.

Section EndT.
  Theorem ecall_end_to_end_conf_t cs curp ctxs qs R m0 mc0 h0
    (HD : Dyn imgP curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
    (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
    (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
    (Hctx : CtxAll (pr_npn imgP) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun imgP cs (cs_of curp ctxs qs))
    (Hdiff : cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))) <>
             cfg_of_snip (Zmod.unsigned (nth (36 * ((W2N curp + 1) mod pr_npn imgP)) ctxs (bits.of_Z 32 0)))) :
    UT (G0 m0 mc0 h0)
      (fun t => mpmode t = Machine /\
         exists m mc,
           TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
           Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\
           runsToNonDet.runsTo XS t
             (fun s2 => exists m2 mc2 h22,
                s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
                (forall x, DomU x -> map.get (RiscvMachine.getMem m) x <> None /\ map.get (RiscvMachine.getMem m2) x <> None) /\
                getReg (RiscvMachine.getRegs m2) 11 =
                  Wspec imgP (W2N curp) qs (getReg (RiscvMachine.getRegs m) 11) (getReg (RiscvMachine.getRegs m) 17) (getReg (RiscvMachine.getRegs m) 10) /\
                forall (addr : compcert.common.Values.block -> Z -> Z) (s s' : st),
                  EcallLink s m -> EcallLink s' m2 ->
                  ecall_contract_conf (Confined (fun a => OwnSt (h_pmpcfg0 h0) a \/ CodeReg a) addr) addr s (getReg (RiscvMachine.getRegs m2) 11) s')).
  Proof.
    unfold UT. eapply runsToNonDet.runsTo_weaken;
      [exact (ecall_exec_t_img cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs Hdiff)|].
    intros t (Hm & m & mc & pcE & TS & Hpcm & Hsite & Hal & Hrt).
    refine (conj Hm _). exists m, mc.
    refine (conj TS (conj Hal _)).
    eapply runsToNonDet.runsTo_weaken; [exact Hrt|].
    intros s2 ((c1 & m2 & mc2 & h22 & Hs2 & Hr & Hsp & Hpc & Hmem & Hcode & Hdisj & Hdom & Hw) & _).
    exists m2, mc2, h22. refine (conj Hs2 (conj Hdom (conj Hw _))).
    intros addr s s' ((n & L1) & L2) ((n' & L3) & L4).
    apply (ecall_contract_conf_nxt _ _ s n _ s' n').
    exact (ecall_contract_conf_exec imgP (proj1 (proj2 (stat2_img E_pcode_ex))) (ltac:(vm_compute; discriminate) : 0x4000 <= pr_lo imgP)
             m m2 (h_pmpcfg0 h0) c1 Hr Hsp Hpc Hmem Hcode Hdisj addr _ _ L1 L3 (Rz_nxt _ n L2) (Rz_nxt _ n' L4)).
  Qed.
End EndT.

Print Assumptions ecall_end_to_end_conf_t.
