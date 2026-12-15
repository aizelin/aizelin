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
Require Import processor.KernelMem.
Require Import KUConProl KUConProlQI KOutQJ KOutQN KHwOutD KOutQD KOutQO KHwOutQ.

(** * Lot D, (1b) : l'invariant de nœud du prologue [PNodeX] (producteur avant le premier envoi : site 0x2074, indice 0). *)
Local Notation M := (free action result).
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Section PrologX.
  Definition PNodeX (lg : list LogItem) (h : HW) (u : MPrivMachine) : Prop :=
    ProlNode lg h u \/ exists mem xa, UEnv cfgP0 mem xa h /\ ProdNodeQ mem xa lg h 0x2074 0 u.

  Lemma nodePX lg h n' regs' mem xa pc t :
    UEnv cfgP0 mem xa h -> USt pc regs' mem xa lg h t -> pc = pcZ n' -> ProlPc n' -> ProlRegs n' regs' ->
    PNodeX lg h t \/ mpmode t = Machine.
  Proof. intros HE Ht -> Hp Hr. left. left. exists n', regs', mem, xa. exact (conj Hp (conj Hr (conj HE Ht))). Qed.

  Lemma nodeDX lg h n' i' regs' mem xa pc t :
    UEnv cfgP0 mem xa h -> USt pc regs' mem xa lg h t -> pc = pcZ n' -> ProdPcOK n' (getReg regs' 8) i' -> ProdRegsW n' regs' i' ->
    psite n' = 0x2074 -> px8 n' i' = 0 -> PNodeX lg h t \/ mpmode t = Machine.
  Proof.
    intros HE Ht -> Hp Hr Hs Hx. left. right. exists mem, xa. refine (conj HE _).
    exists n', i', regs'. exact (conj Hp (conj Hr (conj Ht (conj Hs Hx)))).
  Qed.

  Local Ltac spP :=
    repeat match goal with
    | H : (?a = ?b \/ ?c) -> _ |- _ => first [ specialize (H ltac:(lia)) | clear H ]
    end.

  Local Ltac rwrP := repeat (match goal with H : getReg ?r _ = _ |- _ => rewrite H end).

  Local Ltac clP := rsimp; rwrP;
    try (first [ reflexivity | (repeat rewrite add_ZToReg32; reflexivity) | (unfold pcZ; repeat rewrite add_ZToReg32; reflexivity) ]).

  Local Ltac prP := unfold ProlRegs; split; intros; first [ (exfalso; lia) | clP ].

  Local Ltac stpP ST k Hu HC HX :=
    eapply stw; [ (eapply ST; [ | exact Hu]); pfetN HC HX k | ].

  Local Ltac nxtPX HE n' := intros t Ht; eapply (nodePX _ _ n'); [ exact HE | exact Ht | vm_compute; reflexivity | unfold ProlPc; lia | prP ].

  Lemma prolnodeX_succ lg h u :
    ProlNode lg h u -> sat_step (run1 RV32IM : M unit) u (fun t => PNodeX lg h t \/ mpmode t = Machine).
  Proof.
    intros (n & regs & mem & xa & Hp & (R1 & R2) & HE & Hu).
    pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    destruct Hp as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ].
    - (* 0x2000 *) spP. stpP ST_auipc 0%nat Hu HC HX. nxtPX HE 0x2004.
    - (* 0x2004 *) spP. stpP ST_addi 1%nat Hu HC HX. nxtPX HE 0x2008.
    - (* 0x2008 *) spP.
      eapply stw; [ (eapply ST_jal; [ | | exact Hu]); [ pfetN HC HX 2%nat | idtac ] | ]; [ vm_compute; reflexivity | ].
      nxtPX HE 0x2018.
    - (* 0x2018 *) spP. stpP ST_addi 6%nat Hu HC HX. nxtPX HE 0x201c.
    - (* 0x201c *) spP. stpP ST_addi 7%nat Hu HC HX. nxtPX HE 0x2020.
    - (* 0x2020 *) spP.
      eapply stw; [ eapply (ST_sw_stack regs mem xa lg h (pcZ 0x2020) 30 0 24560);
        [ exact HE | pfetN HC HX 8%nat | assumption | lia | lia | reflexivity | exact Hu ] | ].
      intros t (mem' & xa' & HE' & Ht). eapply (nodePX _ _ 0x2024 _ mem' xa');
        [ exact HE' | exact Ht | vm_compute; reflexivity | unfold ProlPc; lia | prP ].
    - (* 0x2024 *) spP.
      eapply stw; [ eapply (ST_sw_stack regs mem xa lg h (pcZ 0x2024) 1 4 24560);
        [ exact HE | pfetN HC HX 9%nat | assumption | lia | lia | reflexivity | exact Hu ] | ].
      intros t (mem' & xa' & HE' & Ht). eapply (nodePX _ _ 0x2028 _ mem' xa');
        [ exact HE' | exact Ht | vm_compute; reflexivity | unfold ProlPc; lia | prP ].
    - (* 0x2028 *) spP.
      eapply stw; [ eapply (ST_sw_stack regs mem xa lg h (pcZ 0x2028) 8 8 24560);
        [ exact HE | pfetN HC HX 10%nat | assumption | lia | lia | reflexivity | exact Hu ] | ].
      intros t (mem' & xa' & HE' & Ht). eapply (nodePX _ _ 0x202c _ mem' xa');
        [ exact HE' | exact Ht | vm_compute; reflexivity | unfold ProlPc; lia | prP ].
    - (* 0x202c : addi s0, x0, 0 -> nœud du producteur en 0x2030, s0 = 0 *) spP.
      stpP ST_addi 11%nat Hu HC HX.
      intros t Ht. eapply (nodeDX _ _ 0x2030 0);
        [ exact HE | exact Ht | vm_compute; reflexivity | | | vm_compute; reflexivity | vm_compute; reflexivity ].
      + apply pokA; [ lia | lia | clP ].
      + unfold ProdRegsW, ProdRegs, SendPc; repeat split; intros; exfalso; lia.
  Qed.

  Lemma pnodeX_succ lg h u :
    PNodeX lg h u -> sat_step (run1 RV32IM : M unit) u (fun t => PNodeX lg h t \/ mpmode t = Machine).
  Proof.
    intros [Hp | (mem & xa & HE & Hn)].
    - exact (prolnodeX_succ lg h u Hp).
    - eapply stw; [ exact (prodnodeq_succ mem xa lg h _ _ u HE Hn) | ].
      intros t [Ht | Ht]; [ left; right; exists mem, xa; exact (conj HE Ht) | right; exact Ht ].
  Qed.

  Theorem pnodeX_step lg h u mid :
    PNodeX lg h u -> mpmode u = User -> sat_step (run1 RV32IM : M unit) u mid ->
    sat_step (run1 RV32IM : M unit) u (fun t => mid t /\ (PNodeX lg h t \/ mpmode t = Machine)).
  Proof.
    intros Hn Hmu Hs.
    exact (proj2 (UStep_and u mid _ (conj Hmu Hs) (conj Hmu (pnodeX_succ lg h u Hn)))).
  Qed.

  (** Le contexte sauvé depuis un nœud [PNodeX] : producteur sauvé avant son premier envoi. *)
  Theorem PNodeX_ctx lg h u ctxs : PNodeX lg h u -> SavedFromSp ctxs u -> ProdSavedX ctxs.
  Proof.
    intros [Hp | (mem & xa & HE & (n & i & regs & Hp & Hr & (Hok & m & mc & -> & Hpc & Hnp & Hrg & _) & Hsi & Hx))] (HS & H2).
    - right. destruct Hp as (n & regs & mem & xa & Hn & Hr & HE & (Hok & m & mc & -> & Hpc & Hnp & Hrg & _)).
      destruct HS as (Hc & Hs). cbn in Hc, Hs, H2. exists n.
      refine (conj _ (conj Hn (ex_intro _ regs (conj _ (conj _ Hr))))).
      + rewrite Hc. exact Hpc.
      + intros r Hin. rewrite (Hs r Hin). rewrite Hrg. reflexivity.
      + rewrite H2. rewrite Hrg. reflexivity.
    - left. destruct HS as (Hc & Hs). cbn in Hc, Hs. exists n, i.
      refine (conj (conj _ (ex_intro _ regs (conj _ (conj Hp Hr)))) (conj Hsi Hx)).
      + rewrite Hc. exact Hpc.
      + intros r Hin. rewrite (Hs r Hin). rewrite Hrg. reflexivity.
  Qed.
End PrologX.

Print Assumptions pnodeX_step.
Print Assumptions PNodeX_ctx.
