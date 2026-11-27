(** * T8 : l'état de reprise après le premier [ecall] du producteur (le tour suivant)

    [ecall_first_resume] : même départ que [ecall_first_contract] ; à la reprise [s2 = mkMPrivMachine m2 mc2 (of_hw h22) User],
    on a de plus [resume_facts] ([Dyn] du tour suivant [curp2 ctxs2 qs2 R2], [getNextPc m2 = getPc m2 + 4],
    [UEnv (h_pmpcfg0 h22) …], [DomU] en mémoire), et [EcallLink (reduce m2) m2] avec le contrat [ecall_contract_at] pour
    toute mémoire CompCert confinée.  Composition de [ecall1_link_final], [resume_facts] et [ecall_resume_prod]. *)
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


Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8ResumeFacts t8.T8EcallFirstContract.


Theorem ecall_first_resume (mb : RiscvMachine.RiscvMachine) (h : HW) :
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
             Dyn imgP curp2 ctxs2 qs2 R2 m2 mc2 h22 /\
             RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) /\
             UEnv (h_pmpcfg0 h22) (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) h22 /\
             (forall x, DomU x -> map.get (RiscvMachine.getMem m2) x <> None) /\
             EcallLink (reduce m2) m2 /\
             forall (addr : compcert.common.Values.block -> Z -> Z) (mm : compcert.common.Memory.Mem.mem),
               Confined (fun a => OwnSt (h_pmpcfg0 h2) a \/ CodeReg a) addr mm ->
               ecall_contract_at addr mm s' (getReg (RiscvMachine.getRegs m2) 11) (reduce m2)).
Proof.
  intros Hok DB Hhi s0 Hs0.
  destruct (ecall1_link_final mb h Hok DB Hhi s0 Hs0) as (m & mc & h2 & Hs & HD & s' & mu & mcu & t & DS & TS & Rmu & Hz & Hpc & Hrun).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  exists s', mu, mcu, t.
  assert (Hl : EcallLink s' mu) by (split; [exists (Utility.add (pc s') (ZToReg 4)); exact Rmu | exact Hz]).
  refine (conj DS (conj TS (conj Hl (conj Hpc _)))).
  eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
  intros s2 (Hex & HN).
  pose proof Hex as Hex0. destruct Hex0 as (c1x & Hx).
  destruct (resume_facts imgP (stat2_img E_pcode_ex) _ _ _ _ s2 c1x _ _ _ Hx HN)
    as (curp2 & ctxs2 & qs2 & R2 & m2r & mc2r & h22r & Es & HD2 & Hnpc2 & HE2 & Hdom2r).
  destruct Hex as (c1 & m2 & mc2 & h22 & Hs2 & Hr & Hsp & Hpc2 & Hmem & Hcode & Hdisj & Hdom & Hw).
  assert (Em : m2 = m2r) by (rewrite Hs2 in Es; exact (f_equal (fun x => getMachine (mpbase x)) Es)).
  subst m2r.
  assert (Hdom2 : forall a, DomU a -> exists y, map.get (RiscvMachine.getMem m2) a = Some y).
  { intros a Ha. destruct (map.get (RiscvMachine.getMem m2) a) as [y|] eqn:E; [exists y; reflexivity|].
    exfalso. exact (Hdom2r a Ha E). }
  destruct (reduce_Rm (MP := KCompile.mem32) (Regs := KCompile.localsL32) DomU m2 Hdom2) as (R2' & Z2).
  assert (Hl2 : EcallLink (reduce m2) m2) by (split; [exists (RiscvMachine.getNextPc m2); exact R2' | exact Z2]).
  exists curp2, ctxs2, qs2, R2, m2, mc2r, h22r.
  refine (conj Es (conj HD2 (conj Hnpc2 (conj HE2 (conj Hdom2r (conj Hl2 _)))))).
  intros addr mm Cf.
  refine (ecall_contract_at_of_conf _ addr mm s' _ (reduce m2) Cf _).
  destruct Hl as ((n & L1) & L2). destruct Hl2 as ((n' & L3) & L4).
  apply (ecall_contract_conf_nxt _ _ s' n _ (reduce m2) n').
  exact (ecall_contract_conf_exec imgP (proj1 (proj2 (stat2_img E_pcode_ex))) (ltac:(vm_compute; discriminate) : 0x4000 <= pr_lo imgP)
           mu m2 (h_pmpcfg0 h2) c1 Hr Hsp Hpc2 Hmem Hcode Hdisj addr _ _ L1 L3 (Rz_nxt _ n L2) (Rz_nxt _ n' L4)).
Qed.

Print Assumptions ecall_first_resume.
