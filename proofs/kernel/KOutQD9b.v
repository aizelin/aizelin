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
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys processor.KernelUIdle.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR processor.KernelPmpProc coqutil.Byte riscv.Utility.runsToNonDet.

Require Import processor.KernelPmpProc processor.KernelUSysR processor.KernelProg processor.KernelAnd.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KUConNodeP KOutP KOutQ KStepIF KGoodIB KHwInvI.

Require Import KLoopI KSafeGI KCfgInj KExitCsr KIrqCycle KGood2I KNodeInv KUserAl KNodeInvA KSafeGOI KStepIA KTrapG KChain6. 
Require Import KSiteExt KCfgInj KUserPC.
Require Import KImageHex KImageHex2 KReset KFinalC KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KStepIB KStepIC KSiteExtImg KIrqMem KIrqPend KMemU KNodeInvL KResumeB KFrameL4c KStepID KStepIBn KStepIF KStepIG KIsoMem KMemHi KHiNone KFrameL4 KSafeO KSafeGI KSafeGOI KGoodIB KNodeInv KNodeInvA KUserAl KXProg KStepIGH KLogU KXsProg KTrapG KStepI KStepIA KGood2I KLoopI KHwInvI KHwMem KHwMie KIrqPhase KIrqDrive.
Require Import processor.KernelUnch processor.KernelUserNI processor.KernelPmpSnip.
Require Import KOutQW.
Require Import KOutQS KOutQT KOutQI KOutQI2 KOutQI3 KOutQK.
Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Require Import KUConProl KUConProlQI KOutQJ KOutQN KHwOutD KOutQD KOutQL.
Open Scope Z_scope. Close Scope ilist_scope. Close Scope string_scope.
Local Notation word := (bits 32).
Require Import KOutQD2 KOutQD3 KOutQO KHwOutQ KOutQD7.
Require Import KOutQD6.
Require Import KChain10 KOutQM KOutQD4 KOutQD5 KOutQD8 KOutQD9.

Lemma unsigned_pcZ_b a : 0 <= a < 2 ^ 32 -> Zmod.unsigned (pcZ a) = a.
Proof. intros H. unfold pcZ, ZToReg. rewrite Zmod.unsigned_of_Z. apply Z.mod_small. exact H. Qed.

(** Le consommateur (processus 2) courant et [pmpcfg0 = cfgP0] (c.-à-d. [ArmedHW]) sont incompatibles : [PmpPc] du pc de [rp]. *)
Lemma armed_not_cons k curp ctxs qs m0 h0 a :
  AutoXT k curp ctxs qs m0 a -> tt_t a = 2%nat -> h_pmpcfg0 h0 = cfgP0 -> PmpPc (RiscvMachine.getPc m0) h0 -> False.
Proof.
  destruct a as [ [ [ [ [ [ [t py] cp] hv] rp] rv] q0n] q1n].
  intros (Ht & HR & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8) Ht2 Hc Hp. cbn [tt_t] in Ht2. subst t.
  assert (Hrp : rp = 0x1C00 \/ rp = 0x1C10 \/ rp = 0x1C24).
  { destruct HR as [HR | HR].
    - exact (proj1 (proj2 (proj2 (proj2 (proj2 (Rch_facts _ _ _ _ _ _ _ _ HR)))))).
    - cbn [In] in HR. repeat (destruct HR as [HR | HR]; [ inversion HR; subst; left; reflexivity | ]). contradiction. }
  unfold PmpPc, CfgOfPc in Hp. rewrite Hc in Hp. destruct Hp as (A & B & C).
  assert (Hw : W2N curp = 2%nat) by lia.
  rewrite (proj1 (Q3 Hw)), unsigned_pcZ_b in A by (destruct Hrp as [Za | [Zb | Zc] ]; lia).
  specialize (A ltac:(destruct Hrp as [Za | [Zb | Zc] ]; lia)). unfold cfgP0, cfgP2 in A. lia.
Qed.

Section StepQD9b.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem relay_turn_G s : Good2L imgP cs_img s -> AXst 2%nat s -> Unch img_mem xs_img2 s -> IrqOffI s -> ArmedS s -> HiNone s ->
    exists cp, runsTo XSI s (PreM (fun s' => (((Good2L imgP cs_img s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                    ArmedS s' /\ HiNone s') /\
                                    QInfoXT 0%nat (0%nat, false, cp, false, 0x1C10, false, 0%nat, 0%nat) s')).
  Proof.
    intros Hg HAX HU HO Harm Hhn.
    destruct (AXst_QInfoXT 2%nat s HAX) as (cp & rp & HQ).
    exfalso.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & Habs).
    destruct HQ as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    rewrite Hs in Hs2. injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    pose proof (Harm curp ctxs qs R m0 mc0 h0 Hs HD) as ((Hc0 & _) & _).
    exact (armed_not_cons 0%nat curp ctxs qs m0 h0 _ HA eq_refl Hc0 Hpcc).
  Qed.
End StepQD9b.
