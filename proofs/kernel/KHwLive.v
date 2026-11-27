(** * C7 (complément) : la vivacité de la sortie, vue du processeur Kami.

    [KLive.system_output_live] (C7) démontre la vivacité sur la machine de spécification depuis le reset.
    [KHwOut.hw_output] (C6) relie toute trace du processeur pipeliné [p4mm] à une machine [s] qui vérifie [HInvO] :
    il existe une machine ombre [s0] (mêmes registres, mémoire, CSR, mode et journal ; adresses exécutables en moins,
    [XLeM]) telle que [SysInvO s0] — toute exécution depuis [s0] atteint un bon état [GoodO k].

    Ici : [runsTo_xle] transporte une exécution « toute exécution atteint » de la machine ombre à la machine de Kami
    ([KernelXLe.sat_xle]) ; [hinvO_live] : depuis tout état qui vérifie [HInvO], pour tout [n], toute exécution atteint
    un état de journal [outlog k] avec [k >= n] ; **[hw_output_live]** : pour toute trace de [p4mm] depuis la mise sous
    tension, la machine reliée a pour journal [outlog j] (C6) et, pour tout [n], toute exécution de la spécification
    depuis cette machine écrit au moins [n] caractères.  Autrement dit, quel que soit le point où le matériel en est, la
    suite de la sortie est inévitable au niveau de la spécification.

    Ce qui reste hors de la preuve : que le processeur exécute effectivement des instructions.  La sémantique de Kami
    ([Behavior]) admet des pas vides et le raffinement [p4mm_priv_sound] est une inclusion de traces ; l'absence
    d'interblocage du pipeline n'est pas démontrée (écart consigné dans docs/tcb.md, constaté en simulation). *)

Require Import Coq.Lists.List Coq.micromega.Lia.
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
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized compiler.GoFlatToRiscv.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.OfListWord coqutil.Word.LittleEndianList coqutil.Lift1Prop coqutil.Datatypes.PropSet.
Require Import KImageLayout KImageStat KChain8 KImageBoot KLayout KExist KImageMem KImageEx.
Require Import KImageWords KImageHex KImageHex2 KSafeImg KFinal.
Require Import processor.KernelMT processor.KernelBootRT.
Require Import KReset KRTEmbedQ KChain9.

Open Scope Z_scope.
Local Open Scope list_scope.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Platform.FE310ExtSpec riscv.Platform.MetricLogging riscv.Platform.RiscvMachine.
Require Import Kami.Syntax Kami.Semantics.
Require Import processor.KamiRiscv processor.KamiPrivEnd processor.Consistency.
Require Import processor.KernelXLe processor.KernelUnch processor.KernelIrq processor.KernelIrqRun.
Require Import processor.KernelUSysR.
Require Import KHwInv KHwMem KHwIrq KHw KChain10 KOut KHwOut KLive.

Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** La machine ombre a le même journal que la machine de Kami. *)
Lemma XLeM_log (s0 s : MPrivMachine) : XLeM s0 s -> logOf s0 = logOf s.
Proof.
  intros ((Hb & _) & _). unfold logOf. rewrite Hb.
  destruct (getMachine (mpbase s)). reflexivity.
Qed.

(** Transport d'une exécution « toute exécution atteint » de la machine ombre [s0] à la machine de Kami [s]
    (adresses exécutables en plus) : chaque pas de [s] est le pas de [s0] correspondant ([KernelXLe.sat_xle]). *)
Lemma runsTo_xle (s0 s : MPrivMachine) (P : MPrivMachine -> Prop) :
  XLeM s0 s -> runsTo XS s0 P -> runsTo XS s (fun t => exists t0, XLeM t0 t /\ P t0).
Proof.
  intros Hl H. revert s Hl. induction H as [s0 P HP | s0 P mid Hstep Hmid IH]; intros s Hl.
  - apply runsToDone. exists s0. exact (conj Hl HP).
  - apply (runsToStep _ _ _ (fun t => exists t0, XLeM t0 t /\ mid t0)).
    + unfold XS, sat_step in *. exact (sat_xle _ s0 s (fun _ => mid) mid Hl Hstep).
    + intros t (t0 & Hl0 & Hm). exact (IH t0 Hm t Hl0).
Qed.

(** Depuis un état qui vérifie l'invariant de sortie : pour tout [n], toute exécution atteint un bon état d'au moins
    [n] caractères ([KLive.goodO_reach_n]). *)
Lemma sysinvO_live (s0 : MPrivMachine) : SysInvO s0 ->
  forall n, runsTo XS s0 (fun u => exists k, (n <= k)%nat /\ GoodO k u).
Proof.
  intros HS n. eapply runsTo_trans; [exact HS|].
  intros u (k & Hk). eapply runsTo_weaken; [exact (goodO_reach_n n k u Hk)|].
  intros v Hv. exists (n + k)%nat. split; [lia | exact Hv].
Qed.

(** Depuis tout état de la machine de Kami qui vérifie [HInvO] : pour tout [n], toute exécution atteint un état dont le
    journal est [outlog k] avec [k >= n]. *)
Lemma hinvO_live (s : MPrivMachine) : HInvO s ->
  forall n, runsTo XS s (fun u => exists k, (n <= k)%nat /\ logOf u = outlog k).
Proof.
  intros (s0 & Hl & HS & _ & _) n.
  eapply runsTo_weaken; [exact (runsTo_xle s0 s _ Hl (sysinvO_live s0 HS n))|].
  intros u (u0 & Hl0 & k & Hk & Hg). exists k. split; [exact Hk|].
  rewrite <- (XLeM_log u0 u Hl0).
  destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & _ & _ & _ & _ & _ & _ & _ & Hlog & _). exact Hlog.
Qed.

(** ** Le théorème : la sortie du processeur pipeliné est un préfixe du message (C6) et sa suite est inévitable (C7).
    Pour toute trace [t] de [p4mm] depuis la mise sous tension : la machine [s] reliée à [t] a pour journal [outlog j]
    et, pour tout [n], toute exécution de la spécification depuis [s] atteint un état de journal [outlog k], [k >= n]. *)
Theorem hw_output_live :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 12 15 Hi1 Hi2 img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine) (j : nat),
      KamiLabelSeqR t t' /\ HInvO s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))) /\
      RiscvMachine.getLog (getMachine (mpbase s)) = outlog j /\
      forall n, runsTo XS s (fun u => exists k, (n <= k)%nat /\ RiscvMachine.getLog (getMachine (mpbase u)) = outlog k).
Proof.
  intros t mFinal Hb.
  destruct (hw_output t mFinal Hb) as (t' & s & j & Ht & Hs & Hr & Hj).
  exists t', s, j. refine (conj Ht (conj Hs (conj Hr (conj Hj _)))).
  intros n. exact (hinvO_live s Hs n).
Qed.
