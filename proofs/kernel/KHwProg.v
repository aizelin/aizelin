(** * T14.5 : la sortie du processeur pipeliné progresse, [p4mm_output_progress].

    Toute trace du processeur pipeliné Kami [p4mm] depuis la mise sous tension, mémoire initialisée avec l'image, se
    prolonge (une suite finie de pas de la sémantique de Kami) en une trace dont les événements MMIO sont exactement les
    [j] premiers caractères du message ([outlog j]), avec [j] aussi grand qu'on veut.  C'est l'énoncé visé par T14
    (docs/t14-progres-pipeline.md §1) ; la forme « toute trace assez longue » est fausse (la sémantique de Kami admet
    un pas vide à tout état).

    Méthode.  [KHwLive.hinvO_live] (C7) dit que depuis la machine reliée à la trace, toute exécution de la
    spécification écrit au moins [n] caractères, mais sans interruptions ([XS]).  [liveI_ev] refait ce raisonnement
    sur la machine ombre avec les interruptions ([pstep], [KamiHwProg.Ev]) : l'invariant [IrqOff] de la machine ombre
    exclut toute interruption prise, comme dans [KHwOut.hinvO_step].  [KamiHwProg.p4mm_spec_progress] (partie
    matérielle : T14.3, T14.4, T-priv) transporte alors chaque pas de la spécification en une suite de pas de [p4mm].

    Axiomes : [propositional_extensionality], [functional_extensionality_dep], [eq_rect_eq] (ceux de [hw_output_live]). *)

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
Require Import KHwInv KHwMem KHwIrq KHw KChain10 KOut KHwOut KLive KHwLive.
Require processor.KamiHwProg.

Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Depuis une machine ombre [s0] dont toute exécution sans interruption atteint [Q0], avec [Unch] et [IrqOff] :
    depuis toute machine [s] au-dessus d'elle ([XLeM]), toute exécution avec interruptions ([pstep]) atteint une
    machine au-dessus d'un état de [Q0]. *)
Lemma liveI_ev (Q0 : MPrivMachine -> Prop) : forall s0, runsTo XS s0 Q0 ->
  forall s, XLeM s0 s -> Unch img_mem xs_img2 s0 -> IrqOff s0 ->
  KamiHwProg.Ev (fun u => exists u0, XLeM u0 u /\ Q0 u0) s.
Proof.
  intros s0 H. induction H as [s0 P HP | s0 P mid Hstep Hmid IH]; intros s Hl HU HI.
  - apply KamiHwProg.EvDone. exists s0. exact (conj Hl HP).
  - apply (KamiHwProg.EvStep _ s (fun s' => exists t0, XLeM t0 s' /\ mid t0 /\ Unch img_mem xs_img2 t0 /\ IrqOff t0)).
    + intros b.
      assert (H0 : sat_step_irq b (run1 RV32IM : M unit) s0 (fun t => mid t /\ Unch img_mem xs_img2 t /\ IrqOff t)).
      { split; [ intros Ht; exfalso; exact (irq_off_not_taken b s0 HI Ht) | ].
        unfold XS, sat_step in Hstep.
        pose proof (sat_unch (Hw := eq_refl) img_mem xs_img2 _ s0 _ _ HU Hstep) as H2.
        pose proof (run1_irq s0 _ (fetchok_of_unch s0 HU) H2) as H3.
        unfold sat_step in *. eapply sat_weaken; [ | | exact H3 ].
        - intros r t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2].
          split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ]
                 | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
        - intros t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2].
          split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ]
                 | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ]. }
      exact (step_irq_xle b _ s0 s _ Hl H0).
    + intros s' (t0 & Hl0 & Hm & HU0 & HI0). exact (IH t0 Hm s' Hl0 HU0 HI0).
Qed.

(** Depuis tout état qui vérifie [HInvO] : pour tout [n], toute exécution avec interruptions atteint un état de journal
    [outlog k], [k >= n]. *)
Lemma hinvO_ev (n : nat) (s : MPrivMachine) : HInvO s ->
  KamiHwProg.Ev (fun u => exists k, (n <= k)%nat /\ logOf u = outlog k) s.
Proof.
  intros (s0 & Hl & HS & HU & HI).
  eapply KamiHwProg.Ev_weaken; [exact (liveI_ev _ s0 (sysinvO_live s0 HS n) s Hl HU HI)|].
  intros u (u0 & Hl0 & k & Hk & Hg). exists k. split; [exact Hk|].
  rewrite <- (XLeM_log u0 u Hl0).
  destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & _ & _ & _ & _ & _ & _ & _ & Hlog & _). exact Hlog.
Qed.

(** ** Le théorème T14.5 : toute trace du processeur pipeliné se prolonge en une trace qui écrit au moins [n]
    caractères du message, et rien d'autre. *)
Theorem p4mm_output_progress :
  forall (n : nat) (o : RegsT) (t : list LabelT),
    Behavior (KamiRiscv.p4mm 14 16 Hi1 Hi2 img_vec) o t ->
    exists (o' : RegsT) (t' : list LabelT) (t2 : list KamiRiscvStep.Event) (j : nat),
      Multistep (KamiRiscv.p4mm 14 16 Hi1 Hi2 img_vec) o o' t' /\
      KamiLabelSeqR (t' ++ t) t2 /\ KamiRiscvStep.traces_related t2 (outlog j) /\ (n <= j)%nat.
Proof.
  intros n o t Hb.
  destruct (KamiHwProg.p4mm_spec_progress 14 16 Hi1 Hi2 Hm1 Hm2 Hm3 img_vec KCompile.localsL32_ok KCompile.mem32_ok
              HInvO (fun u => exists k, (n <= k)%nat /\ logOf u = outlog k)
              hinvO_reset (fun s Hs b => hinvO_step s Hs b) (fun s Hs => hinvO_ev n s Hs) o t Hb)
    as (o' & t' & s' & te & Hms & Hseq & Htr & k & Hk & Hlog).
  exists o', t', te, k. split; [exact Hms|]. split; [exact Hseq|]. split; [|exact Hk].
  unfold logOf in Hlog. rewrite <- Hlog. exact Htr.
Qed.

(** ** Sûreté (C6) et progrès (T14.5) réunis, sur les traces du processeur pipeliné : toute trace depuis la mise sous
    tension écrit un préfixe du message répété et rien d'autre, et se prolonge en une trace qui en écrit au moins [n]
    caractères, pour tout [n]. *)
Theorem hw_output_progress :
  forall (o : RegsT) (t : list LabelT),
    Behavior (KamiRiscv.p4mm 14 16 Hi1 Hi2 img_vec) o t ->
    (exists (t2 : list KamiRiscvStep.Event) (j : nat),
        KamiLabelSeqR t t2 /\ KamiRiscvStep.traces_related t2 (outlog j)) /\
    (forall n : nat, exists (o' : RegsT) (t' : list LabelT) (t2 : list KamiRiscvStep.Event) (j : nat),
        Multistep (KamiRiscv.p4mm 14 16 Hi1 Hi2 img_vec) o o' t' /\
        KamiLabelSeqR (t' ++ t) t2 /\ KamiRiscvStep.traces_related t2 (outlog j) /\ (n <= j)%nat).
Proof.
  intros o t Hb. split.
  - destruct (hw_output t o Hb) as (t2 & s & j & Ht & _ & Hr & Hj).
    exists t2, j. split; [exact Ht|]. rewrite <- Hj. exact Hr.
  - intros n. exact (p4mm_output_progress n o t Hb).
Qed.
