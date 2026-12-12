(** * Prologue du producteur, depuis l'état initial réel (c2, point (4)) : [RchA] ajoute le multiplet initial absent de [RL]. *)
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
Require Import KChain10 KOutQL.
Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).
Local Open Scope sep_scope.
Local Notation memT := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
Require Import KUConProl KUConProlQI KOutQJ KOutQN KHwOutD.


(** * Lot D : l'invariant « avant le premier envoi » [AXs] et l'entrée d'interruption du prologue (pure).

    [AXs s] : le consommateur (t = 1) ou le relais (t = 2) est courant, le producteur est sauvé AVANT son premier envoi :
    soit dans le prologue ([PrologCtx], pc 0x2000..0x202c), soit en 0x2030..0x2074 ([PCtxW], site 0x2074, index 0) ;
    journal vide, files vides, multiplet dans [RchX]. *)
Definition ProdSavedX (ctxs : list word) : Prop :=
  (exists n j, PCtxW ctxs n j /\ psite n = 0x2074 /\ px8 n j = 0) \/ (exists n, PrologCtx ctxs n).

(** Les champs de l'état (k = 0, hv = rv = faux, files vides), producteur sauvé. *)
Definition QXfld (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) (cp rp : Z) : Prop :=
  (W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ cp /\ (cp = 0x3068 -> getReg (RiscvMachine.getRegs m0) 11 = hvreg 0 false)) /\
  (W2N curp <> 1%nat -> ctxw ctxs 1 32 = pcZ cp /\ (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg 0 false)) /\
  (W2N curp = 2%nat -> RiscvMachine.getPc m0 = pcZ rp /\ (rp = 0x1C10 -> getReg (RiscvMachine.getRegs m0) 11 = rvreg 0 false 0%nat false)) /\
  (W2N curp <> 2%nat -> ctxw ctxs 2 32 = pcZ rp /\ (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg 0 false 0%nat false)) /\
  ProdSavedX ctxs /\ q0of qs = [] /\ q1of qs = [].

Definition AXsInfo (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0 cp rp,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    RiscvMachine.getLog m0 = outlog 0 /\ (W2N curp = 1%nat \/ W2N curp = 2%nat) /\
    RchX (W2N curp) false cp false rp false 0%nat 0%nat /\ QXfld curp ctxs qs m0 cp rp.

Definition AXs (s : MPrivMachine) : Prop := QQIF cs_img s /\ AXsInfo s.

(** Le contrat de [IrqBody]/[IrqExtra] depuis un état de producteur (processus 0) remplit [QXfld] au processus 1. *)
Theorem irq_post_AXs_fld curp ctxs qs sl curp' ctxs' qs' m cp rp :
  W2N curp = 0%nat -> W2N curp' = 1%nat ->
  ((ctxw ctxs 1 32 = pcZ cp /\ (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg 0 false)) /\
   (ctxw ctxs 2 32 = pcZ rp /\ (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg 0 false 0%nat false)) /\
   q0of qs = [] /\ q1of qs = []) ->
  IrqExtra curp ctxs qs sl curp' ctxs' qs' m -> ProdSavedX ctxs' -> QXfld curp' ctxs' qs' m cp rp.
Proof.
  intros H0 H1 ((Hc1 & Hc11) & (Hc2 & Hc211) & Hq0 & Hq1) (E1 & E2 & E3 & E3b & E4) HP.
  rewrite H0 in E4. destruct (E4 ltac:(lia)) as (Hpc & Hr11). rewrite H1 in Hpc, Hr11.
  rewrite H0 in E1. 
  refine (conj (fun _ => conj _ _) (conj (fun H => False_ind _ (H H1)) (conj (fun E => _) (conj (fun _ => conj _ _) (conj HP (conj _ _)))))).
  - rewrite Hpc, (E2 1%nat 32%nat ltac:(lia) ltac:(lia)). exact Hc1.
  - intros E. rewrite Hr11, (E2 1%nat 11%nat ltac:(lia) ltac:(lia)). exact (Hc11 E).
  - exfalso. lia.
  - rewrite (E2 2%nat 32%nat ltac:(lia) ltac:(lia)). exact Hc2.
  - intros E. rewrite (E2 2%nat 11%nat ltac:(lia) ltac:(lia)). exact (Hc211 E).
  - rewrite E3. exact Hq0.
  - rewrite E3b. exact Hq1.
Qed.

Print Assumptions irq_post_AXs_fld.
