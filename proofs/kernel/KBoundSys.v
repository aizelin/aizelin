(** * T14 lot 4 : assemblage conditionnel de la borne en cycles sur la sortie.

    Voir docs/t14-borne-cycles.md.  Sous l'hypothèse nommée [KernelBound Bk] (non démontrée) et la propriété matérielle de
    SymbiYosys. *)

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
Require Import KHwInv KHwMem KHwIrq KHw KChain10 KOut KHwOut.

Open Scope Z_scope.
Local Open Scope list_scope.

Require Import KLive.
Require Import processor.KernelCount processor.KernelAnd processor.KernelUSysN KBound.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).
Local Open Scope nat_scope.

(** ** Des phases comptées vers les pas [XS] *)
Lemma runsToN_step_mono {S : Type} (st1 st2 : S -> (S -> Prop) -> Prop) :
  (forall s mid, st1 s mid -> st2 s mid) -> forall n s P, runsToN st1 n s P -> runsToN st2 n s P.
Proof.
  intros H n s P Hr. induction Hr as [n s P HP | n s P mid Hs Hmid IH].
  - exact (rtnDone _ _ _ _ HP).
  - exact (rtnStep _ _ _ _ mid (H _ _ Hs) IH).
Qed.

Lemma UStep_XS s mid : UStep s mid -> XS s mid.
Proof. intros [_ H]. exact H. Qed.

Lemma RTstep_XS s mid : RTstep s mid -> XS s mid.
Proof.
  unfold RTstep, XS, sat_step. intros [_ Hs].
  eapply sat_weaken; [ | | exact Hs]; [intros r s' H'; exact H' | intros s' Hf; contradiction].
Qed.

(** ** L'hypothèse sur le cycle du noyau (non démontrée : lots 3a et 3c de docs/t14-borne-cycles.md)

    [CyclePost k s] : la fin d'un cycle (phase utilisateur puis noyau) depuis le bon état [s] : un bon état de même rang
    de mesure plus petite, ou [GoodO (k + 1)].  [Bounded b k s t] : depuis l'état de trap [t], si toute exécution
    atteint [CyclePost k s] (c'est [goodO_step_m]), alors elle l'atteint en au plus [b] pas (la première fois : [runsToN]
    s'arrête dès que la postcondition tient).  [KernelBound b] : à la fin de toute phase utilisateur depuis un bon état,
    l'état de trap vérifie [Bounded]. *)
Definition CyclePost (k : nat) (s : MPrivMachine) : MPrivMachine -> Prop :=
  fun s' => (GoodO k s' /\ (muS k s' < muS k s)%nat) \/ GoodO (S k) s'.

Definition Bounded (b : nat) (k : nat) (s t : MPrivMachine) : Prop :=
  RT t (CyclePost k s) -> runsToN RTstep b t (CyclePost k s).

Definition KernelBound (b : nat) : Prop :=
  forall k s, GoodO k s -> UT s (fun t => t.(mpmode) = Machine /\ Bounded b k s t).

Section Count.
  Variable Bk : nat.
  Hypothesis HK : KernelBound Bk.

  (** Une phase utilisateur (au plus 17 instructions, [user_UTN]) puis un cycle du noyau (au plus [Bk] pas, hypothèse). *)
  Theorem goodO_step_cnt k s : GoodO k s ->
    runsToN XS (17 + Bk) s (CyclePost k s).
  Proof.
    intros Hg.
    pose proof (goodO_step_m Hled_img k s Hg) as HUT.
    pose proof (HK k s Hg) as HKt.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpcc & Hlog & HA).
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 (stat2_img E_pcode_ex) HD Hhi) as HE0.
    assert (Hok0 : @hw_ok 32 h0) by (destruct HD as (_ & _ & _ & _ & Hok & _); exact (proj1 Hok)).
    assert (HC : runsToN UStep 17 s (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t)).
    { refine (user_UTN Hled_img (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu s _).
      rewrite Hs. refine (conj Hok0 (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    pose proof (runsToN_and_UT 17 s _ _ (fun t Ht => TrapAny_mode _ _ _ Ht) (fun t Ht => proj1 Ht) HC HUT) as H1.
    pose proof (runsToN_and_UT 17 s _ _ (fun t Ht => proj1 (proj2 Ht)) (fun t Ht => proj1 Ht) H1 HKt) as H2.
    eapply runsToN_step_mono in H2; [|exact UStep_XS].
    pose proof (runsToN_trans XS 17 Bk s _ (CyclePost k s) H2) as H3.
    apply H3. intros t (((_ & _) & (_ & HRT)) & (_ & HB)).
    exact (runsToN_step_mono _ _ RTstep_XS _ _ _ (HB HRT)).
  Qed.

  Lemma goodO_reach_mN d : forall k s, GoodO k s -> (muS k s <= d)%nat -> runsToN XS (d * (17 + Bk)) s (GoodO (S k)).
  Proof.
    induction d as [|d IH]; intros k s Hg Hm.
    - exfalso. pose proof (mu_bounds k (RiscvMachine.getRegs (getMachine (mpbase s))) (RiscvMachine.getPc (getMachine (mpbase s)))) as Hb. unfold muS in Hm. lia.
    - change (S d * (17 + Bk)) with ((17 + Bk) + d * (17 + Bk)).
      refine (runsToN_trans XS (17 + Bk) (d * (17 + Bk)) s _ _ (goodO_step_cnt k s Hg) _).
      intros u [(Hu & Hlt) | Hu].
      + exact (IH k u Hu ltac:(lia)).
      + exact (rtnDone _ _ _ _ Hu).
  Qed.

  (** Au plus douze phases (mesure [mu]) : un caractère de plus en au plus [12 (17 + Bk)] pas de la spécification. *)
  Theorem goodO_reach_cnt k s : GoodO k s -> runsToN XS (12 * (17 + Bk)) s (GoodO (S k)).
  Proof.
    intros Hg. apply (goodO_reach_mN 12 k s Hg).
    pose proof (mu_bounds k (RiscvMachine.getRegs (getMachine (mpbase s))) (RiscvMachine.getPc (getMachine (mpbase s)))) as Hb. unfold muS. lia.
  Qed.

  Theorem goodO_reach_n_cnt n : forall k s, GoodO k s -> runsToN XS (n * (12 * (17 + Bk))) s (GoodO (n + k)).
  Proof.
    induction n as [|n IH]; intros k s Hg; [exact (rtnDone _ _ _ _ Hg)|].
    change (S n * (12 * (17 + Bk))) with ((12 * (17 + Bk)) + n * (12 * (17 + Bk))).
    refine (runsToN_trans XS (12 * (17 + Bk)) (n * (12 * (17 + Bk))) s _ _ (goodO_reach_cnt k s Hg) _).
    intros t Ht. replace (S n + k)%nat with (n + S k)%nat by lia. exact (IH (S k) t Ht).
  Qed.

  (** En cycles, sous l'hypothèse [KernelBound Bk] ET sous la propriété matérielle de verif/formal/top_gap_props.v
      (un retrait au moins tous les 9 cycles, résultat de SymbiYosys, pas de Rocq) : [ret] décrit les cycles de
      retrait ; le lien « un retrait = un pas de la spécification » reste hors de ce fichier (docs/t14-borne-cycles.md
      §3).  Les [12 (17 + Bk)] pas d'un caractère se retirent avant le cycle [c + 9 · 12 (17 + Bk)]. *)
  Theorem output_char_cycles (ret : nat -> Prop) :
    (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j) ->
    forall k s, GoodO k s ->
      runsToN XS (12 * (17 + Bk)) s (GoodO (S k)) /\
      forall c, exists d, Retire ret c (12 * (17 + Bk)) d /\ d <= c + 9 * (12 * (17 + Bk)).
  Proof.
    intros Hgap k s Hg. split; [exact (goodO_reach_cnt k s Hg)|].
    intros c. exact (gap_deadline ret Hgap (12 * (17 + Bk)) c).
  Qed.
End Count.

