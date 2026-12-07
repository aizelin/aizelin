(** * Prologue du producteur et alignement du contexte sauvé (c2, point (4), étape (b3)).

    - [SlotAligned_entry], [SlotAligned_irq] : le mot 32 du contexte 0 écrit par la pile d'entrée ([entry_ctxs]) est [mepc],
      aligné sur 4 par [hw_ok] ; une interruption laisse [ctxs] inchangé ([ctxs_k_irq]).  [PendingB_PCtxW_entry] : [PendingB 0]
      + nœud [ProdNode] + [ctxs = entry_ctxs ..] donne [PCtxW].
    - [ProlPc]/[ProlRegs] : pc 0x2000, 0x2004, 0x2008, 0x2018, 0x201c, 0x2020-0x202c ; sp = 0x6000 de 0x2004 à 0x201c, 0x5ff0
      de 0x2020 à 0x202c.  [prol_run] : contrat par pc (comme [KUConPcP]) jusqu'au trap de 0x2074 avec [SendRp /\ SendV 0].
    - [ProlNode]/[PNode] : invariant de nœud du prologue (la mémoire change : elle est existentielle, [UEnv cfgP0] conservé) ;
      [pnode_step] : un pas depuis [PNode] mène à [PNode] ou au mode M (le pas 0x202c mène à un [ProdNode] en 0x2030, s0 = 0).
    - [PNode_ctx] : le contexte sauvé est un [PCtxW] ou un [PrologCtx].  [ProdOK_send]/[ProdOK_yield] : les registres au trap
      de 0x2074/0x2094 ([SendRp], [YieldRp]) donnent [ProdPcOK]/[ProdRegsW] en 0x2078/0x2098 (ra = 0x2048/0x206c). *)

Require Import Coq.Lists.List.
Import ListNotations.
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

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope. Open Scope bool_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.
Require Import KOutQW processor.KernelMem.

Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation M := (free action result).
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

Ltac pfetP HC HX k :=
  split;
  [ eapply (fetchable_nth _ _ prod_prog (pcZ 0x2000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
  | match goal with
    | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
        apply (gate_code_fetch c h0 n); [first [left; split; [reflexivity | lia] | right; split; [reflexivity | lia] ] | exact Hp]
    end ].

Ltac pstartP HE :=
  pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).

Section Prol.
  Local Notation UTaddi := (UT_addi (width := 32)).
  Local Notation UTauipc := (UT_auipc (width := 32)).
  Local Notation UTjal := (UT_jal (width := 32)).

  (** ** Alignement du mot 32 du contexte sauvé *)
  Lemma SlotAligned_entry regs h ctxs0 :
    (35 <= length ctxs0)%nat -> @hw_ok 32 h -> SlotAligned (entry_ctxs 0 regs h ctxs0).
  Proof.
    intros Hl (_ & _ & Hu & Hal & _). unfold SlotAligned, ctxw.
    rewrite (nth_entry_32 0 regs h ctxs0 ltac:(lia)).
    rewrite unsigned_ZToReg32; [exact Hal | exact Hu].
  Qed.

  Lemma SlotAligned_irq regs h ctxs0 ctxs' :
    (35 <= length ctxs0)%nat -> @hw_ok 32 h ->
    irq_of (entry_ctxs 0 regs h ctxs0) 0 = true -> ctxs_k 0 (entry_ctxs 0 regs h ctxs0) ctxs' -> SlotAligned ctxs'.
  Proof.
    intros Hl Hh Hi Hk. rewrite (ctxs_k_irq _ _ _ Hi Hk). exact (SlotAligned_entry _ _ _ Hl Hh).
  Qed.

  Theorem PendingB_PCtxW_entry ctxs m0 u cs0 hu mem xa lg h regs hh ctxs0 :
    PendingB 0 ctxs m0 u cs0 hu -> (35 <= length ctxs0)%nat -> @hw_ok 32 hh -> ctxs = entry_ctxs 0 regs hh ctxs0 ->
    ProdNode mem xa lg h u -> exists n j, PCtxW ctxs n j.
  Proof.
    intros HP Hl Hh E HN. subst ctxs. exact (PendingB_PCtxW _ _ _ _ _ _ _ _ _ HP (SlotAligned_entry _ _ _ Hl Hh) HN).
  Qed.

  (** ** Le prologue : pc et registres *)
  Definition ProlPc (n : Z) : Prop :=
    n = 0x2000 \/ n = 0x2004 \/ n = 0x2008 \/ n = 0x2018 \/ n = 0x201c \/ n = 0x2020 \/ n = 0x2024 \/ n = 0x2028 \/ n = 0x202c.

  Definition ProlRegs (n : Z) (r : regsT) : Prop :=
    ((n = 0x2004 \/ n = 0x2008 \/ n = 0x2018 \/ n = 0x201c) -> getReg r 2 = ZToReg 24576) /\
    ((n = 0x2020 \/ n = 0x2024 \/ n = 0x2028 \/ n = 0x202c) -> getReg r 2 = ZToReg 24560).

  Definition PQ (lg : list LogItem) (h : HW) : MPrivMachine -> Prop :=
    TrapAt 0x2074 (fun r => SendRp r /\ SendV 0 r) (fun m x => UEnv cfgP0 m x h) lg h.

  Lemma L202c regs mem xa lg h : UEnv cfgP0 mem xa h -> UTs (USt (pcZ 0x202c) regs mem xa lg h) (PQ lg h).
  Proof.
    intros HE. pstartP HE.
    eapply UTaddi; [pfetP HC HX 11%nat | ]. pcn 0x2030.
    refine (UTs_weak _ _ _ (phase_loop_top _ _ _ _ _ 0 HE _ _) _).
    - rsimp. repeat rewrite add_ZToReg32. reflexivity.
    - lia.
    - intros t (m & mc & Ht & Hpc & Hr & (Em & Ex) & Hl). exists m, mc.
      refine (conj Ht (conj Hpc (conj Hr (conj _ Hl)))). rewrite Em, Ex. exact HE.
  Qed.

  Lemma L2028 regs mem xa lg h : UEnv cfgP0 mem xa h -> getReg regs 2 = ZToReg 24560 ->
    UTs (USt (pcZ 0x2028) regs mem xa lg h) (PQ lg h).
  Proof.
    intros HE Hsp. pstartP HE.
    eapply (sw_stack_u cfgP0 _ _ _ _ _ _ 8 8 24560); [exact HE | pfetP HC HX 10%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem1 xa1 HE1. pcn 0x202c. exact (L202c _ _ _ _ _ HE1).
  Qed.

  Lemma L2024 regs mem xa lg h : UEnv cfgP0 mem xa h -> getReg regs 2 = ZToReg 24560 ->
    UTs (USt (pcZ 0x2024) regs mem xa lg h) (PQ lg h).
  Proof.
    intros HE Hsp. pstartP HE.
    eapply (sw_stack_u cfgP0 _ _ _ _ _ _ 1 4 24560); [exact HE | pfetP HC HX 9%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem1 xa1 HE1. pcn 0x2028. exact (L2028 _ _ _ _ _ HE1 Hsp).
  Qed.

  Lemma L2020 regs mem xa lg h : UEnv cfgP0 mem xa h -> getReg regs 2 = ZToReg 24560 ->
    UTs (USt (pcZ 0x2020) regs mem xa lg h) (PQ lg h).
  Proof.
    intros HE Hsp. pstartP HE.
    eapply (sw_stack_u cfgP0 _ _ _ _ _ _ 30 0 24560); [exact HE | pfetP HC HX 8%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem1 xa1 HE1. pcn 0x2024. exact (L2024 _ _ _ _ _ HE1 Hsp).
  Qed.

  Lemma L201c regs mem xa lg h : UEnv cfgP0 mem xa h -> getReg regs 2 = ZToReg 24576 ->
    UTs (USt (pcZ 0x201c) regs mem xa lg h) (PQ lg h).
  Proof.
    intros HE Hsp. pstartP HE.
    eapply UTaddi; [pfetP HC HX 7%nat | ]. pcn 0x2020.
    eapply L2020; [exact HE | rsimp; rewrite Hsp; rewrite add_ZToReg32; reflexivity].
  Qed.

  Lemma L2018 regs mem xa lg h : UEnv cfgP0 mem xa h -> getReg regs 2 = ZToReg 24576 ->
    UTs (USt (pcZ 0x2018) regs mem xa lg h) (PQ lg h).
  Proof.
    intros HE Hsp. pstartP HE.
    eapply UTaddi; [pfetP HC HX 6%nat | ]. pcn 0x201c.
    eapply L201c; [exact HE | rsimp; exact Hsp].
  Qed.

  Lemma L2008 regs mem xa lg h : UEnv cfgP0 mem xa h -> getReg regs 2 = ZToReg 24576 ->
    UTs (USt (pcZ 0x2008) regs mem xa lg h) (PQ lg h).
  Proof.
    intros HE Hsp. pstartP HE.
    eapply UTjal; [pfetP HC HX 2%nat | vm_compute; reflexivity | ]. pcn 0x2018.
    eapply L2018; [exact HE | rsimp; exact Hsp].
  Qed.

  Lemma L2004 regs mem xa lg h : UEnv cfgP0 mem xa h -> getReg regs 2 = ZToReg 24576 ->
    UTs (USt (pcZ 0x2004) regs mem xa lg h) (PQ lg h).
  Proof.
    intros HE Hsp. pstartP HE.
    eapply UTaddi; [pfetP HC HX 1%nat | ]. pcn 0x2008.
    eapply L2008; [exact HE | rsimp; rewrite Hsp; rewrite add_ZToReg32; reflexivity].
  Qed.

  Theorem prol_run n regs mem xa lg h :
    UEnv cfgP0 mem xa h -> ProlPc n -> ProlRegs n regs ->
    UTs (USt (pcZ n) regs mem xa lg h) (PQ lg h).
  Proof.
    intros HE Hp (R1 & R2).
    destruct Hp as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ].
    - exact (phase_start regs mem xa lg h HE).
    - apply L2004; [exact HE | apply R1; lia].
    - apply L2008; [exact HE | apply R1; lia].
    - apply L2018; [exact HE | apply R1; lia].
    - apply L201c; [exact HE | apply R1; lia].
    - apply L2020; [exact HE | apply R2; lia].
    - apply L2024; [exact HE | apply R2; lia].
    - apply L2028; [exact HE | apply R2; lia].
    - apply L202c; exact HE.
  Qed.

  (** ** Les nœuds *)
  Definition ProlNode (lg : list LogItem) (h : HW) (u : MPrivMachine) : Prop :=
    exists n regs mem xa, ProlPc n /\ ProlRegs n regs /\ UEnv cfgP0 mem xa h /\ USt (pcZ n) regs mem xa lg h u.

  Definition PNode (lg : list LogItem) (h : HW) (u : MPrivMachine) : Prop :=
    ProlNode lg h u \/ exists mem xa, UEnv cfgP0 mem xa h /\ ProdNode mem xa lg h u.

  Lemma nodeP lg h n' regs' mem xa pc t :
    UEnv cfgP0 mem xa h -> USt pc regs' mem xa lg h t -> pc = pcZ n' -> ProlPc n' -> ProlRegs n' regs' ->
    PNode lg h t \/ mpmode t = Machine.
  Proof. intros HE Ht -> Hp Hr. left. left. exists n', regs', mem, xa. exact (conj Hp (conj Hr (conj HE Ht))). Qed.

  Lemma nodeD lg h n' i' regs' mem xa pc t :
    UEnv cfgP0 mem xa h -> USt pc regs' mem xa lg h t -> pc = pcZ n' -> ProdPcOK n' (getReg regs' 8) i' -> ProdRegsW n' regs' i' ->
    PNode lg h t \/ mpmode t = Machine.
  Proof.
    intros HE Ht -> Hp Hr. left. right. exists mem, xa. refine (conj HE _).
    exists n', i', regs'. exact (conj Hp (conj Hr Ht)).
  Qed.

  (** Un pas [sw sp, rs2, off] vers la pile : mémoire et adresses exécutables changent, [UEnv] est conservé. *)
  Lemma ST_sw pc regs mem xa lg h rs1 rs2 imm mem' s :
    ufetchable h pc mem xa (IInstruction (Sw rs1 rs2 imm)) ->
    pmp_gate Execute (of_hw h) User Store (regToZ_unsigned (Utility.add (getReg regs rs1) (ZToReg imm))) 4 = true ->
    Memory.store_bytes 4 mem (Utility.add (getReg regs rs1) (ZToReg imm)) (regToInt32 (getReg regs rs2)) = Some mem' ->
    USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s
      (USt (Zmod.add pc 4) regs mem' (invalidateWrittenXAddrs 4 (Utility.add (getReg regs rs1) (ZToReg imm)) xa) lg h).
  Proof.
    intros Hf Hg Hs Hu. refine (ST_tail _ _ _ _ _ _ _ _ _ Hf _ Hu).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestrN m Hpc Hnp Hr Hm Hx.
    uprepN. cbv [Spec.VirtualMemory.translate DefaultRiscvState]. uloopN.
    rewrite (sat_storeWord_exec _ _ mem');
      [ cbn beta; uloopN | exact Hg | cbn [RiscvMachine.getMem RiscvMachine.withLeakageEvent]; exact Hs ].
    ufin2N.
  Qed.

  Lemma ST_sw_stack regs mem xa lg h pc rs2 off sp0 s :
    UEnv cfgP0 mem xa h -> ufetchable h pc mem xa (IInstruction (Sw 2 rs2 off)) -> getReg regs 2 = ZToReg sp0 ->
    0x4000 <= sp0 + off -> sp0 + off + 4 <= 0x6000 -> (sp0 + off) mod 4 = 0 -> USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s
      (fun t => exists mem' xa', UEnv cfgP0 mem' xa' h /\ USt (Zmod.add pc 4) regs mem' xa' lg h t).
  Proof.
    intros HE Hf Hsp H1 H2 Hm4 Hu. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    destruct (ram_load4_Z mem (sp0 + off) Hram ltac:(lia) ltac:(lia)) as (z & Hz4).
    assert (Hg : pmp_gate Execute (of_hw h) User Store (regToZ_unsigned (Utility.add (getReg regs 2) (ZToReg off))) 4 = true).
    { rewrite Hsp, add_ZToReg32. apply (gate_data cfgP0); [exact Hpmp | right; reflexivity | left; split; [reflexivity | split; lia] | lia]. }
    assert (Hs : Memory.store_bytes 4 mem (Utility.add (getReg regs 2) (ZToReg off)) (regToInt32 (getReg regs rs2)) =
      Some (Map.Memory.unchecked_store_bytes mem (ZToReg (sp0 + off) : word) (LittleEndianList.le_split 4 (Zmod.unsigned (regToInt32 (getReg regs rs2)))))).
    { rewrite Hsp, add_ZToReg32. exact (store4_ok _ _ _ _ Hz4). }
    eapply stw; [ exact (ST_sw pc regs mem xa lg h 2 rs2 off _ s Hf Hg Hs Hu) | ].
    intros t Ht. rewrite Hsp, add_ZToReg32 in Ht.
    refine (ex_intro _ _ (ex_intro _ _ (conj _ Ht))).
    assert (Hu' : Zmod.unsigned (ZToReg (sp0 + off) : word) = sp0 + off)
      by (apply unsigned_ZToReg32; change (2 ^ 32) with 4294967296; lia).
    apply (UEnv_store cfgP0); [exact HE | apply LittleEndianList.length_le_split | rewrite Hu'; (Z.div_mod_to_equations; lia) | rewrite Hu'; lia | rewrite Hu'; lia].
  Qed.

  Ltac spP :=
    repeat match goal with
    | H : (?a = ?b \/ ?c) -> _ |- _ => first [ specialize (H ltac:(lia)) | clear H ]
    end.

  Ltac rwrP := repeat (match goal with H : getReg ?r _ = _ |- _ => rewrite H end).

  Ltac clP := rsimp; rwrP;
    try (first [ reflexivity | (repeat rewrite add_ZToReg32; reflexivity) | (unfold pcZ; repeat rewrite add_ZToReg32; reflexivity) ]).

  Ltac prP := unfold ProlRegs; split; intros; first [ (exfalso; lia) | clP ].

  Ltac stpP ST k Hu HC HX :=
    eapply stw; [ (eapply ST; [ | exact Hu]); pfetN HC HX k | ].

  Ltac nxtP HE n' := intros t Ht; eapply (nodeP _ _ n'); [ exact HE | exact Ht | vm_compute; reflexivity | unfold ProlPc; lia | prP ].

  Lemma prolnode_succ lg h u :
    ProlNode lg h u -> sat_step (run1 RV32IM : M unit) u (fun t => PNode lg h t \/ mpmode t = Machine).
  Proof.
    intros (n & regs & mem & xa & Hp & (R1 & R2) & HE & Hu).
    pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    destruct Hp as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ].
    - (* 0x2000 *) spP. stpP ST_auipc 0%nat Hu HC HX. nxtP HE 0x2004.
    - (* 0x2004 *) spP. stpP ST_addi 1%nat Hu HC HX. nxtP HE 0x2008.
    - (* 0x2008 *) spP.
      eapply stw; [ (eapply ST_jal; [ | | exact Hu]); [ pfetN HC HX 2%nat | idtac ] | ]; [ vm_compute; reflexivity | ].
      nxtP HE 0x2018.
    - (* 0x2018 *) spP. stpP ST_addi 6%nat Hu HC HX. nxtP HE 0x201c.
    - (* 0x201c *) spP. stpP ST_addi 7%nat Hu HC HX. nxtP HE 0x2020.
    - (* 0x2020 *) spP.
      eapply stw; [ eapply (ST_sw_stack regs mem xa lg h (pcZ 0x2020) 30 0 24560);
        [ exact HE | pfetN HC HX 8%nat | assumption | lia | lia | reflexivity | exact Hu ] | ].
      intros t (mem' & xa' & HE' & Ht). eapply (nodeP _ _ 0x2024 _ mem' xa');
        [ exact HE' | exact Ht | vm_compute; reflexivity | unfold ProlPc; lia | prP ].
    - (* 0x2024 *) spP.
      eapply stw; [ eapply (ST_sw_stack regs mem xa lg h (pcZ 0x2024) 1 4 24560);
        [ exact HE | pfetN HC HX 9%nat | assumption | lia | lia | reflexivity | exact Hu ] | ].
      intros t (mem' & xa' & HE' & Ht). eapply (nodeP _ _ 0x2028 _ mem' xa');
        [ exact HE' | exact Ht | vm_compute; reflexivity | unfold ProlPc; lia | prP ].
    - (* 0x2028 *) spP.
      eapply stw; [ eapply (ST_sw_stack regs mem xa lg h (pcZ 0x2028) 8 8 24560);
        [ exact HE | pfetN HC HX 10%nat | assumption | lia | lia | reflexivity | exact Hu ] | ].
      intros t (mem' & xa' & HE' & Ht). eapply (nodeP _ _ 0x202c _ mem' xa');
        [ exact HE' | exact Ht | vm_compute; reflexivity | unfold ProlPc; lia | prP ].
    - (* 0x202c : addi s0, x0, 0 -> nœud du producteur en 0x2030, s0 = 0 *) spP.
      stpP ST_addi 11%nat Hu HC HX.
      intros t Ht. eapply (nodeD _ _ 0x2030 0);
        [ exact HE | exact Ht | vm_compute; reflexivity | | ].
      + apply pokA; [ lia | lia | clP ].
      + unfold ProdRegsW, ProdRegs, SendPc; repeat split; intros; exfalso; lia.
  Qed.

  Lemma pnode_succ lg h u :
    PNode lg h u -> sat_step (run1 RV32IM : M unit) u (fun t => PNode lg h t \/ mpmode t = Machine).
  Proof.
    intros [Hp | (mem & xa & HE & Hn)].
    - exact (prolnode_succ lg h u Hp).
    - eapply stw; [ exact (prodnode_succ mem xa lg h u HE Hn) | ].
      intros t [Ht | Ht]; [ left; right; exists mem, xa; exact (conj HE Ht) | right; exact Ht ].
  Qed.

  Theorem pnode_step lg h u mid :
    PNode lg h u -> mpmode u = User -> sat_step (run1 RV32IM : M unit) u mid ->
    sat_step (run1 RV32IM : M unit) u (fun t => mid t /\ (PNode lg h t \/ mpmode t = Machine)).
  Proof.
    intros Hn Hmu Hs.
    exact (proj2 (UStep_and u mid _ (conj Hmu Hs) (conj Hmu (pnode_succ lg h u Hn)))).
  Qed.

  (** ** Entrée d'interruption et contexte sauvé *)
  Lemma ProlNode_irq lg h u :
    ProlNode lg h u ->
    exists n regs, ProlPc n /\ ProlRegs n regs /\
      RiscvMachine.getRegs (getMachine (mpbase u)) = regs /\
      RiscvMachine.getPc (getMachine (mpbase u)) = pcZ n /\
      RiscvMachine.getRegs (getMachine (mpbase (irq_entry u))) = regs /\
      r_mepc (mpcsrs (irq_entry u)) = Z.land (regToZ_unsigned (pcZ n)) (-4) /\ mpmode (irq_entry u) = Machine.
  Proof.
    intros (n & regs & mem & xa & Hp & Hr & HE & (Hok & m & mc & -> & Hpc & Hnp & Hrg & _)).
    exists n, regs. refine (conj Hp (conj Hr _)). cbn in Hpc, Hrg |- *.
    refine (conj Hrg (conj Hpc (conj _ (conj _ eq_refl)))).
    - cbv [irq_entry]. cbn. destruct m as [r0 p0 n0 m0 x0 l0 t0]. cbn in Hrg |- *. exact Hrg.
    - cbv [irq_entry irq_final]. cbn. rewrite Hpc. reflexivity.
  Qed.

  Definition PrologCtx (ctxs : list word) (n : Z) : Prop :=
    ctxw ctxs 0 32 = pcZ n /\ ProlPc n /\
    exists regs : regsT, (forall r, In r save_regs -> getReg regs r = ctxw ctxs 0 (Z.to_nat r)) /\
      getReg regs 2 = ctxw ctxs 0 2 /\ ProlRegs n regs.

  Definition SavedFromSp (ctxs : list word) (u : MPrivMachine) : Prop :=
    SavedFrom ctxs u /\ ctxw ctxs 0 2 = getReg (RiscvMachine.getRegs (getMachine (mpbase u))) 2.

  Lemma PendingB_SavedFromSp ctxs m0 u cs0 hu :
    PendingB 0 ctxs m0 u cs0 hu -> SlotAligned ctxs -> SavedFromSp ctxs u.
  Proof.
    intros HP Hal. refine (conj (PendingB_SavedFrom _ _ _ _ _ HP Hal) _).
    destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H2). symmetry. exact H2.
  Qed.

  Theorem PNode_ctx lg h u ctxs :
    PNode lg h u -> SavedFromSp ctxs u -> (exists n j, PCtxW ctxs n j) \/ (exists n, PrologCtx ctxs n).
  Proof.
    intros [Hp | (mem & xa & HE & Hn)] (HS & H2).
    - right. destruct Hp as (n & regs & mem & xa & Hn & Hr & HE & (Hok & m & mc & -> & Hpc & Hnp & Hrg & _)).
      destruct HS as (Hc & Hs). cbn in Hc, Hs, H2. exists n.
      refine (conj _ (conj Hn (ex_intro _ regs (conj _ (conj _ Hr))))).
      + rewrite Hc. exact Hpc.
      + intros r Hin. rewrite (Hs r Hin). rewrite Hrg. reflexivity.
      + rewrite H2. rewrite Hrg. reflexivity.
    - left. destruct (ProdNode_PCtxW mem xa lg h u ctxs Hn HS) as (n & j & Hc). exists n, j. exact Hc.
  Qed.

  (** ** Registres au trap : contexte du producteur en 0x2078 / 0x2098 *)
  Lemma ProdOK_send r s :
    SendRp r -> getReg r 8 = ZToReg s -> 0 <= s <= 19 -> ProdPcOK 0x2078 (getReg r 8) s /\ ProdRegsW 0x2078 r s.
  Proof.
    intros (_ & Hra & _) H8 Hs. split.
    - apply pokA; [ exact Hs | lia | exact H8 ].
    - unfold ProdRegsW, ProdRegs, SendPc; repeat split; intros; first [ (exfalso; lia) | exact Hra ].
  Qed.

  Lemma ProdOK_yield r s :
    YieldRp r -> getReg r 8 = ZToReg s -> 0 <= s <= 19 ->
    exists j, ProdPcOK 0x2098 (getReg r 8) j /\ ProdRegsW 0x2098 r j.
  Proof.
    intros (_ & Hra & _) H8 Hs.
    assert (Hj : exists j, 0 <= j <= 19 /\ nextz j = s).
    { destruct (Z.eqb s 0) eqn:E.
      - apply Z.eqb_eq in E. subst s. exists 19. split; [lia | reflexivity].
      - apply Z.eqb_neq in E. exists (s - 1). split; [lia|].
        unfold nextz. destruct (Z.eqb (s - 1) 19) eqn:E2; [apply Z.eqb_eq in E2; lia | lia]. }
    destruct Hj as (j & Hj & Hnj). exists j. split.
    - apply pokC; [ exact Hj | lia | rewrite Hnj; exact H8 ].
    - unfold ProdRegsW, ProdRegs, SendPc; repeat split; intros; first [ (exfalso; lia) | exact Hra ].
  Qed.

  (** Le contexte sauvé au trap de 0x2074 (premier envoi : [phase_start], s = 0) : [PCtxW] en 0x2078 avec ra = 0x2048. *)
  Lemma PCtxW_send ctxs r s :
    SendRp r -> getReg r 8 = ZToReg s -> 0 <= s <= 19 ->
    ctxw ctxs 0 32 = pcZ 0x2078 -> (forall x, In x save_regs -> getReg r x = ctxw ctxs 0 (Z.to_nat x)) ->
    PCtxW ctxs 0x2078 s.
  Proof.
    intros Hs H8 Hr Hc Hsv. destruct (ProdOK_send r s Hs H8 Hr) as (A & B).
    exact (conj Hc (ex_intro _ r (conj Hsv (conj A B)))).
  Qed.

  Lemma PCtxW_yield ctxs r s :
    YieldRp r -> getReg r 8 = ZToReg s -> 0 <= s <= 19 ->
    ctxw ctxs 0 32 = pcZ 0x2098 -> (forall x, In x save_regs -> getReg r x = ctxw ctxs 0 (Z.to_nat x)) ->
    exists j, PCtxW ctxs 0x2098 j.
  Proof.
    intros Hs H8 Hr Hc Hsv. destruct (ProdOK_yield r s Hs H8 Hr) as (j & A & B).
    exists j. exact (conj Hc (ex_intro _ r (conj Hsv (conj A B)))).
  Qed.
End Prol.

Print Assumptions SlotAligned_irq.
Print Assumptions PendingB_PCtxW_entry.
Print Assumptions prol_run.
Print Assumptions pnode_step.
Print Assumptions PNode_ctx.
Print Assumptions ProlNode_irq.
Print Assumptions PCtxW_send.
Print Assumptions PCtxW_yield.
