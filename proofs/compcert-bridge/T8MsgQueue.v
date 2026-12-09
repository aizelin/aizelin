(** * T8 : file du noyau apres un tour : correspondance avec l octet envoye (a1 du site de l ecall) *)
(** * T8 : [ecall_exec_act] : [ecall_exec_t] avec, en plus, les deux phases abstraites exportees

    Copie de [T8KernelSpU.ecall_exec_t] (qui reste inchange) dont la conclusion remplace [NextRound] par [NextRoundA] :
    memes temoins, plus [MsgExtra] : pour chacune des deux phases du tour, la relation [agree_abs] entre l'etat
    abstrait apres la phase et le pas abstrait [decode_k (entry_ctxs p regs h ctxs)] applique a l'etat avant la phase.
    Pour la phase du processus courant, [regs] est exactement le jeu de registres de la machine [m] du site de
    l'[ecall] (celui que [EcallLink] identifie a l'etat reduit de CompCert). *)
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
Set Default Timeout 60.
Require Import t8.T8KernelAct.
Local Open Scope Z_scope.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation enq_q qs b := (if Nat.ltb (List.length (fst (nth 0 qs ([], [])))) 4 then (fst (nth 0 qs ([], [])) ++ [b])%list else fst (nth 0 qs ([], []))) (only parsing).

Section Q.
  Variable P : Params.
  Hypothesis HP_nen : pr_nen P = 2%nat.
  Hypothesis HP_capn : pr_capn P = 4%nat.
  Hypothesis HP_npn : pr_npn P = 3%nat.
  Hypothesis HP_dom0 : W2N (nth 0 (pr_doms P) (bits.of_Z 32 0)) = 0%nat.
  Hypothesis HP_dom1 : W2N (nth 1 (pr_doms P) (bits.of_Z 32 0)) = 1%nat.
  Hypothesis HP_dom2 : W2N (nth 2 (pr_doms P) (bits.of_Z 32 0)) = 2%nat.
  Hypothesis HP_src0 : W2N (nth 0 (pr_srcs P) (bits.of_Z 32 0)) = 0%nat.
  Hypothesis HP_src1 : W2N (nth 1 (pr_srcs P) (bits.of_Z 32 0)) = 2%nat.
  Hypothesis HP_dst0 : W2N (nth 0 (pr_dsts P) (bits.of_Z 32 0)) = 2%nat.
  Hypothesis HP_dst1 : W2N (nth 1 (pr_dsts P) (bits.of_Z 32 0)) = 1%nat.

  Local Notation stpI := (AbsKernel.step (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
         (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (pr_capn P)).

  (** Le processus 0 envoie sur l'endpoint 0 : le message (son mot local) est ajoute en queue si la file n'est pas pleine. *)
  Lemma stp_send0 (s : @AbsKernel.State word) :
    AbsKernel.mbox (stpI s (AbsKernel.Act 0 (AbsKernel.Send 0))) 0 =
    (if Nat.ltb (List.length (AbsKernel.mbox s 0)) 4 then (AbsKernel.mbox s 0 ++ [AbsKernel.locals s 0])%list else AbsKernel.mbox s 0).
  Proof.
    cbn [AbsKernel.step]. rewrite HP_capn, HP_src0, HP_dom0. cbn [Nat.eqb].
    destruct (Nat.ltb (List.length (AbsKernel.mbox s 0)) 4); cbn [AbsKernel.mbox]; unfold AbsKernel.upd; cbn; reflexivity.
  Qed.

  (** Une action du processus 1 (le consommateur) : la file 0 est inchangee (il ne reçoit que sur l'endpoint 1, il n'envoie sur aucun). *)
  Lemma phase1_mbox0 (s : @AbsKernel.State word) (ctx : list word) :
    AbsKernel.mbox (stpI s (decode ctx 1 (pr_nen P))) 0 = AbsKernel.mbox s 0.
  Proof.
    unfold decode. cbv zeta. rewrite HP_nen.
    destruct (andb (Z.eqb (Zmod.unsigned (nth (36 * 1 + 17) ctx (bits.of_Z 32 0))) 1) (Nat.ltb (W2N (nth (36 * 1 + 10) ctx (bits.of_Z 32 0))) 2)) eqn:E1.
    - apply Bool.andb_true_iff in E1. destruct E1 as (_ & E1). apply Nat.ltb_lt in E1.
      destruct (W2N (nth (36 * 1 + 10) ctx (bits.of_Z 32 0))) as [ | [ | e ] ]; [ | | lia ].
      + cbn [AbsKernel.step]. rewrite HP_src0, HP_dom1. cbn [Nat.eqb]. reflexivity.
      + cbn [AbsKernel.step]. rewrite HP_src1, HP_dom1. cbn [Nat.eqb]. reflexivity.
    - destruct (andb (Z.eqb (Zmod.unsigned (nth (36 * 1 + 17) ctx (bits.of_Z 32 0))) 2) (Nat.ltb (W2N (nth (36 * 1 + 10) ctx (bits.of_Z 32 0))) 2)) eqn:E2.
      + apply Bool.andb_true_iff in E2. destruct E2 as (_ & E2). apply Nat.ltb_lt in E2.
        destruct (W2N (nth (36 * 1 + 10) ctx (bits.of_Z 32 0))) as [ | [ | e ] ]; [ | | lia ].
        * cbn [AbsKernel.step]. rewrite HP_dst0, HP_dom1. cbn [Nat.eqb]. reflexivity.
        * cbn [AbsKernel.step]. rewrite HP_dst1, HP_dom1. cbn [Nat.eqb].
          destruct (AbsKernel.mbox s 1) as [ | m r ]; cbn [AbsKernel.mbox]; unfold AbsKernel.upd; cbn; reflexivity.
      + cbn [AbsKernel.step AbsKernel.mbox]. reflexivity.
  Qed.

  (** Une action du processus 2 (le relais) : la file 0 est inchangee, ou perd sa tete (reception sur l'endpoint 0) ; l'envoi sur l'endpoint 1 ne touche que la file 1. *)
  Lemma phase1_mbox0_k (s : @AbsKernel.State word) (ctx : list word) :
    AbsKernel.mbox (stpI s (decode_k ctx 1 (pr_nen P))) 0 = AbsKernel.mbox s 0.
  Proof.
    unfold decode_k. destruct (irq_of ctx 1).
    - cbn [AbsKernel.step AbsKernel.mbox]. reflexivity.
    - apply phase1_mbox0.
  Qed.

  Lemma phase2_mbox0 (s : @AbsKernel.State word) (ctx : list word) :
    AbsKernel.mbox (stpI s (decode ctx 2 (pr_nen P))) 0 = AbsKernel.mbox s 0 \/
    exists m r, AbsKernel.mbox s 0 = m :: r /\ AbsKernel.mbox (stpI s (decode ctx 2 (pr_nen P))) 0 = r.
  Proof.
    unfold decode. cbv zeta. rewrite HP_nen.
    destruct (andb (Z.eqb (Zmod.unsigned (nth (36 * 2 + 17) ctx (bits.of_Z 32 0))) 1) (Nat.ltb (W2N (nth (36 * 2 + 10) ctx (bits.of_Z 32 0))) 2)) eqn:E1.
    - apply Bool.andb_true_iff in E1. destruct E1 as (_ & E1). apply Nat.ltb_lt in E1.
      destruct (W2N (nth (36 * 2 + 10) ctx (bits.of_Z 32 0))) as [ | [ | e ] ]; [ | | lia ].
      + left. cbn [AbsKernel.step]. rewrite HP_src0, HP_dom2. cbn [Nat.eqb]. reflexivity.
      + left. cbn [AbsKernel.step]. rewrite HP_src1, HP_dom2. cbn [Nat.eqb].
        destruct (Nat.ltb _ _); cbn [AbsKernel.mbox]; unfold AbsKernel.upd; cbn; reflexivity.
    - destruct (andb (Z.eqb (Zmod.unsigned (nth (36 * 2 + 17) ctx (bits.of_Z 32 0))) 2) (Nat.ltb (W2N (nth (36 * 2 + 10) ctx (bits.of_Z 32 0))) 2)) eqn:E2.
      + apply Bool.andb_true_iff in E2. destruct E2 as (_ & E2). apply Nat.ltb_lt in E2.
        destruct (W2N (nth (36 * 2 + 10) ctx (bits.of_Z 32 0))) as [ | [ | e ] ]; [ | | lia ].
        * cbn [AbsKernel.step]. rewrite HP_dst0, HP_dom2. cbn [Nat.eqb].
          destruct (AbsKernel.mbox s 0) as [ | m r ] eqn:Em.
          -- left. congruence.
          -- right. exists m, r. split; [congruence | cbn [AbsKernel.mbox]; unfold AbsKernel.upd; cbn; reflexivity].
        * left. cbn [AbsKernel.step]. rewrite HP_dst1, HP_dom2. cbn [Nat.eqb]. reflexivity.
      + left. cbn [AbsKernel.step AbsKernel.mbox]. reflexivity.
  Qed.

  Lemma phase2_mbox0_k (s : @AbsKernel.State word) (ctx : list word) :
    AbsKernel.mbox (stpI s (decode_k ctx 2 (pr_nen P))) 0 = AbsKernel.mbox s 0 \/
    exists m r, AbsKernel.mbox s 0 = m :: r /\ AbsKernel.mbox (stpI s (decode_k ctx 2 (pr_nen P))) 0 = r.
  Proof.
    unfold decode_k. destruct (irq_of ctx 2).
    - left. cbn [AbsKernel.step AbsKernel.mbox]. reflexivity.
    - apply phase2_mbox0.
  Qed.

  Lemma third_phase regsD h3 ctxs2 qs2 ctxs3 qs3 :
    PhaseAg P 2 regsD h3 ctxs2 qs2 ctxs3 qs3 ->
    fst (nth 0 qs3 ([], [])) = fst (nth 0 qs2 ([], [])) \/
    exists m r, fst (nth 0 qs2 ([], [])) = m :: r /\ fst (nth 0 qs3 ([], [])) = r.
  Proof.
    intros [_ M3].
    assert (Hn0 : (0 < pr_nen P)%nat) by (rewrite HP_nen; exact (Nat.lt_0_succ 1)).
    specialize (M3 0%nat Hn0). cbn [AbsKernel.mbox absOf] in M3.
    destruct (phase2_mbox0_k (absOf (entry_ctxs 2 regsD h3 ctxs2) qs2) (entry_ctxs 2 regsD h3 ctxs2)) as [Hu | (m & r & Hm & Hr)].
    - left. rewrite M3. cbn [absOf AbsKernel.mbox] in Hu. exact Hu.
    - right. exists m, r. cbn [absOf AbsKernel.mbox] in Hm, Hr. refine (conj Hm _). rewrite M3. exact Hr.
  Qed.

  Lemma decode_entry_send (regs : regsT) h ctxs :
    (36 * 0 + 35 <= List.length ctxs)%nat -> irq_of (entry_ctxs 0 regs h ctxs) 0 = false -> Zmod.unsigned (getReg regs 17) = 1 -> W2N (getReg regs 10) = 0%nat ->
    decode_k (entry_ctxs 0 regs h ctxs) 0 (pr_nen P) = AbsKernel.Act 0 (AbsKernel.Send 0).
  Proof.
    intros Hl Hirq H17 H10. rewrite (decode_k_sync _ _ _ Hirq).
    pose proof (nth_entry_saved 0 regs h ctxs 17 Hl (in_save_regs 17 ltac:(lia) ltac:(discriminate))) as E17.
    pose proof (nth_entry_saved 0 regs h ctxs 10 Hl (in_save_regs 10 ltac:(lia) ltac:(discriminate))) as E10.
    change (Z.to_nat 17) with 17%nat in E17. change (Z.to_nat 10) with 10%nat in E10.
    unfold decode. cbv zeta. rewrite HP_nen.
    change (36 * 0 + 17)%nat with 17%nat in E17 |- *. change (36 * 0 + 10)%nat with 10%nat in E10 |- *.
    rewrite E17, E10, H17, H10. reflexivity.
  Qed.

  Lemma ent11 (regs : regsT) h ctxs : (36 * 0 + 35 <= List.length ctxs)%nat ->
    nth (36 * 0 + 11) (entry_ctxs 0 regs h ctxs) (bits.of_Z 32 0) = getReg regs 11.
  Proof.
    intros Hl.
    pose proof (nth_entry_saved 0 regs h ctxs 11 Hl (in_save_regs 11 ltac:(lia) ltac:(discriminate))) as E11.
    exact E11.
  Qed.

  Lemma first_phase (regs : regsT) h1 ctxs qs ctxs1 qs1 (b : word) :
    (36 * 0 + 35 <= List.length ctxs)%nat -> irq_of (entry_ctxs 0 regs h1 ctxs) 0 = false -> Zmod.unsigned (getReg regs 17) = 1 -> W2N (getReg regs 10) = 0%nat ->
    nth (36 * 0 + 11) (entry_ctxs 0 regs h1 ctxs) (bits.of_Z 32 0) = b ->
    PhaseAg P 0 regs h1 ctxs qs ctxs1 qs1 ->
    fst (nth 0 qs1 ([], [])) = enq_q qs b.
  Proof.
    intros Hl Hirq H17 H10 Hb [_ M1]. subst b.
    pose proof (M1 0%nat (ltac:(rewrite HP_nen; exact (Nat.lt_0_succ 1)) : (0 < pr_nen P)%nat)) as M2.
    assert (X1 : AbsKernel.mbox (absOf ctxs1 qs1) 0 = fst (nth 0 qs1 ([], []))) by reflexivity.
    assert (X2 : AbsKernel.locals (absOf (entry_ctxs 0 regs h1 ctxs) qs) 0 = nth (36 * 0 + 11) (entry_ctxs 0 regs h1 ctxs) (bits.of_Z 32 0)) by reflexivity.
    assert (X3 : AbsKernel.mbox (absOf (entry_ctxs 0 regs h1 ctxs) qs) 0 = fst (nth 0 qs ([], []))) by reflexivity.
    pose proof (stp_send0 (absOf (entry_ctxs 0 regs h1 ctxs) qs)) as S0.
    rewrite X3, X2 in S0.
    assert (X4 : fst (nth 0 qs1 ([], [])) = AbsKernel.mbox (stpI (absOf (entry_ctxs 0 regs h1 ctxs) qs) (AbsKernel.Act 0 (AbsKernel.Send 0))) 0)
      by (rewrite <- X1; exact (eq_trans M2 (f_equal (fun a => AbsKernel.mbox (stpI (absOf (entry_ctxs 0 regs h1 ctxs) qs) a) 0) (decode_entry_send regs h1 ctxs Hl Hirq H17 H10)))).
    exact (eq_trans X4 S0).
  Qed.

  Lemma second_phase regsC h2 ctxs1 qs1 ctxs2 qs2 :
    PhaseAg P 1 regsC h2 ctxs1 qs1 ctxs2 qs2 ->
    fst (nth 0 qs2 ([], [])) = fst (nth 0 qs1 ([], [])).
  Proof.
    intros [_ M2].
    assert (Hn0 : (0 < pr_nen P)%nat) by (rewrite HP_nen; exact (Nat.lt_0_succ 1)).
    specialize (M2 0%nat Hn0). cbn [AbsKernel.mbox absOf] in M2.
    rewrite M2. exact (phase1_mbox0_k (absOf (entry_ctxs 1 regsC h2 ctxs1) qs1) (entry_ctxs 1 regsC h2 ctxs1)).
  Qed.

  Theorem msg_round_enq_gen curp ctxs qs (regs : regsT) ctxs3 qs3 :
    W2N curp = 0%nat -> (36 * 0 + 35 <= List.length ctxs)%nat ->
    Zmod.unsigned (getReg regs 17) = 1 -> W2N (getReg regs 10) = 0%nat ->
    MsgExtra P curp ctxs qs regs ctxs3 qs3 ->
    fst (nth 0 qs3 ([], [])) = enq_q qs (getReg regs 11) \/
    exists m r, enq_q qs (getReg regs 11) = m :: r /\ fst (nth 0 qs3 ([], [])) = r.
  Proof.
    intros H0 Hl H17 H10 (h1 & ctxs1 & qs1 & curp1 & regsC & h2 & ctxs2 & qs2 & curp2 & regsD & h3 & Hc1 & Hc2 & P1 & P2 & P3 & Hirq).
    rewrite H0, HP_npn in Hc1. cbn in Hc1. rewrite Hc1 in P2. rewrite H0 in P1. rewrite H0 in Hirq.
    rewrite Hc1, HP_npn in Hc2. cbn in Hc2. rewrite Hc2 in P3.
    pose proof (first_phase regs h1 ctxs qs ctxs1 qs1 (getReg regs 11) Hl Hirq H17 H10 (ent11 regs h1 ctxs Hl) P1) as Hq1.
    pose proof (second_phase regsC h2 ctxs1 qs1 ctxs2 qs2 P2) as S2.
    rewrite <- Hq1.
    destruct (third_phase regsD h3 ctxs2 qs2 ctxs3 qs3 P3) as [Hu | (m & r & Hm & Hr)].
    - left. exact (eq_trans Hu S2).
    - right. exists m, r. exact (conj (eq_trans (eq_sym S2) Hm) Hr).
  Qed.
  Lemma ent17 (regs : regsT) h ctxs : (36 * 0 + 35 <= List.length ctxs)%nat ->
    nth (36 * 0 + 17) (entry_ctxs 0 regs h ctxs) (bits.of_Z 32 0) = getReg regs 17.
  Proof.
    intros Hl.
    pose proof (nth_entry_saved 0 regs h ctxs 17 Hl (in_save_regs 17 ltac:(lia) ltac:(discriminate))) as E.
    exact E.
  Qed.

  Lemma ent10 (regs : regsT) h ctxs : (36 * 0 + 35 <= List.length ctxs)%nat ->
    nth (36 * 0 + 10) (entry_ctxs 0 regs h ctxs) (bits.of_Z 32 0) = getReg regs 10.
  Proof.
    intros Hl.
    pose proof (nth_entry_saved 0 regs h ctxs 10 Hl (in_save_regs 10 ltac:(lia) ltac:(discriminate))) as E.
    exact E.
  Qed.

  (** Le processus 0 ne touche la file 0 que par un envoi sur l'endpoint 0. *)
  Lemma phase0_other (s : @AbsKernel.State word) (ctx : list word) :
    ~ (Zmod.unsigned (nth (36 * 0 + 17) ctx (bits.of_Z 32 0)) = 1 /\ W2N (nth (36 * 0 + 10) ctx (bits.of_Z 32 0)) = 0%nat) ->
    AbsKernel.mbox (stpI s (decode ctx 0 (pr_nen P))) 0 = AbsKernel.mbox s 0.
  Proof.
    intros Hn. unfold decode. cbv zeta. rewrite HP_nen.
    destruct (andb (Z.eqb (Zmod.unsigned (nth (36 * 0 + 17) ctx (bits.of_Z 32 0))) 1) (Nat.ltb (W2N (nth (36 * 0 + 10) ctx (bits.of_Z 32 0))) 2)) eqn:E1.
    - apply Bool.andb_true_iff in E1. destruct E1 as (E1a & E1). apply Z.eqb_eq in E1a. apply Nat.ltb_lt in E1.
      destruct (W2N (nth (36 * 0 + 10) ctx (bits.of_Z 32 0))) as [ | [ | e ] ] eqn:Ee; [ | | lia ].
      + exfalso. exact (Hn (conj E1a eq_refl)).
      + cbn [AbsKernel.step]. rewrite HP_src1, HP_dom0. cbn [Nat.eqb]. reflexivity.
    - destruct (andb (Z.eqb (Zmod.unsigned (nth (36 * 0 + 17) ctx (bits.of_Z 32 0))) 2) (Nat.ltb (W2N (nth (36 * 0 + 10) ctx (bits.of_Z 32 0))) 2)) eqn:E2.
      + apply Bool.andb_true_iff in E2. destruct E2 as (_ & E2). apply Nat.ltb_lt in E2.
        destruct (W2N (nth (36 * 0 + 10) ctx (bits.of_Z 32 0))) as [ | [ | e ] ]; [ | | lia ].
        * cbn [AbsKernel.step]. rewrite HP_dst0, HP_dom0. cbn [Nat.eqb]. reflexivity.
        * cbn [AbsKernel.step]. rewrite HP_dst1, HP_dom0. cbn [Nat.eqb]. reflexivity.
      + cbn [AbsKernel.step AbsKernel.mbox]. reflexivity.
  Qed.

  Lemma phase0_other_k (s : @AbsKernel.State word) (ctx : list word) :
    ~ (Zmod.unsigned (nth (36 * 0 + 17) ctx (bits.of_Z 32 0)) = 1 /\ W2N (nth (36 * 0 + 10) ctx (bits.of_Z 32 0)) = 0%nat) ->
    AbsKernel.mbox (stpI s (decode_k ctx 0 (pr_nen P))) 0 = AbsKernel.mbox s 0.
  Proof.
    intros Hn. unfold decode_k. destruct (irq_of ctx 0).
    - cbn [AbsKernel.step AbsKernel.mbox]. reflexivity.
    - exact (phase0_other s ctx Hn).
  Qed.

  Lemma first_phase_other (regs : regsT) h1 ctxs qs ctxs1 qs1 :
    (36 * 0 + 35 <= List.length ctxs)%nat ->
    ~ (Zmod.unsigned (getReg regs 17) = 1 /\ W2N (getReg regs 10) = 0%nat) ->
    PhaseAg P 0 regs h1 ctxs qs ctxs1 qs1 ->
    fst (nth 0 qs1 ([], [])) = fst (nth 0 qs ([], [])).
  Proof.
    intros Hl Hn [_ M1].
    pose proof (M1 0%nat (ltac:(rewrite HP_nen; exact (Nat.lt_0_succ 1)) : (0 < pr_nen P)%nat)) as M2.
    assert (X1 : AbsKernel.mbox (absOf ctxs1 qs1) 0 = fst (nth 0 qs1 ([], []))) by reflexivity.
    assert (X3 : AbsKernel.mbox (absOf (entry_ctxs 0 regs h1 ctxs) qs) 0 = fst (nth 0 qs ([], []))) by reflexivity.
    pose proof (phase0_other_k (absOf (entry_ctxs 0 regs h1 ctxs) qs) (entry_ctxs 0 regs h1 ctxs)
      (fun H => Hn (conj (eq_trans (f_equal Zmod.unsigned (eq_sym (ent17 regs h1 ctxs Hl))) (proj1 H))
                         (eq_trans (f_equal W2N (eq_sym (ent10 regs h1 ctxs Hl))) (proj2 H))))) as Hd.
    exact (eq_trans (eq_sym X1) (eq_trans M2 (eq_trans Hd X3))).
  Qed.

  Theorem msg_round_gen curp ctxs qs (regs : regsT) ctxs3 qs3 :
    W2N curp = 0%nat -> (36 * 0 + 35 <= List.length ctxs)%nat ->
    MsgExtra P curp ctxs qs regs ctxs3 qs3 ->
    let q' := (if andb (Z.eqb (Zmod.unsigned (getReg regs 17)) 1) (Nat.eqb (W2N (getReg regs 10)) 0)
               then enq_q qs (getReg regs 11) else fst (nth 0 qs ([], []))) in
    fst (nth 0 qs3 ([], [])) = q' \/ exists m r, q' = m :: r /\ fst (nth 0 qs3 ([], [])) = r.
  Proof.
    intros H0 Hl (h1 & ctxs1 & qs1 & curp1 & regsC & h2 & ctxs2 & qs2 & curp2 & regsD & h3 & Hc1 & Hc2 & P1 & P2 & P3 & Hirq) q'.
    rewrite H0, HP_npn in Hc1. cbn in Hc1. rewrite Hc1 in P2. rewrite H0 in P1. rewrite H0 in Hirq.
    rewrite Hc1, HP_npn in Hc2. cbn in Hc2. rewrite Hc2 in P3.
    assert (Hq1 : fst (nth 0 qs1 ([], [])) = q').
    { subst q'. destruct (Z.eqb (Zmod.unsigned (getReg regs 17)) 1) eqn:Ea; destruct (Nat.eqb (W2N (getReg regs 10)) 0) eqn:Eb; cbn [andb].
      - apply Z.eqb_eq in Ea. apply Nat.eqb_eq in Eb.
        exact (first_phase regs h1 ctxs qs ctxs1 qs1 (getReg regs 11) Hl Hirq Ea Eb (ent11 regs h1 ctxs Hl) P1).
      - apply (first_phase_other regs h1 ctxs qs ctxs1 qs1 Hl); [ | exact P1 ].
        intros (_ & H); apply Nat.eqb_neq in Eb; exact (Eb H).
      - apply (first_phase_other regs h1 ctxs qs ctxs1 qs1 Hl); [ | exact P1 ].
        intros (H & _); apply Z.eqb_neq in Ea; exact (Ea H).
      - apply (first_phase_other regs h1 ctxs qs ctxs1 qs1 Hl); [ | exact P1 ].
        intros (H & _); apply Z.eqb_neq in Ea; exact (Ea H). }
    pose proof (second_phase regsC h2 ctxs1 qs1 ctxs2 qs2 P2) as S2.
    destruct (third_phase regsD h3 ctxs2 qs2 ctxs3 qs3 P3) as [Hu | (m & r & Hm & Hr)].
    - left. exact (eq_trans Hu (eq_trans S2 Hq1)).
    - right. exists m, r. exact (conj (eq_trans (eq_sym (eq_trans S2 Hq1)) Hm) Hr).
  Qed.
End Q.

Lemma imgP_nen : pr_nen imgP = 2%nat. Proof. reflexivity. Qed.
Lemma imgP_capn : pr_capn imgP = 4%nat. Proof. reflexivity. Qed.
Lemma imgP_npn : pr_npn imgP = 3%nat. Proof. reflexivity. Qed.
Lemma imgP_dom0 : W2N (nth 0 (pr_doms imgP) (bits.of_Z 32 0)) = 0%nat. Proof. vm_compute. reflexivity. Qed.
Lemma imgP_dom1 : W2N (nth 1 (pr_doms imgP) (bits.of_Z 32 0)) = 1%nat. Proof. vm_compute. reflexivity. Qed.
Lemma imgP_dom2 : W2N (nth 2 (pr_doms imgP) (bits.of_Z 32 0)) = 2%nat. Proof. vm_compute. reflexivity. Qed.
Lemma imgP_src0 : W2N (nth 0 (pr_srcs imgP) (bits.of_Z 32 0)) = 0%nat. Proof. vm_compute. reflexivity. Qed.
Lemma imgP_src1 : W2N (nth 1 (pr_srcs imgP) (bits.of_Z 32 0)) = 2%nat. Proof. vm_compute. reflexivity. Qed.
Lemma imgP_dst0 : W2N (nth 0 (pr_dsts imgP) (bits.of_Z 32 0)) = 2%nat. Proof. vm_compute. reflexivity. Qed.
Lemma imgP_dst1 : W2N (nth 1 (pr_dsts imgP) (bits.of_Z 32 0)) = 1%nat. Proof. vm_compute. reflexivity. Qed.

(** Le tour d'un [ecall] d'envoi du processus 0 sur l'endpoint 0 : la file 0 apres le tour est la file d'avant augmentee de l'octet
    envoye (le mot a1 des registres du site de l'[ecall]) si elle n'etait pas pleine ; en plus, le processus 1 a pu en retirer la tete. *)
Theorem msg_round_enq curp ctxs qs (regs : regsT) ctxs3 qs3 :
  W2N curp = 0%nat -> (36 * 0 + 35 <= List.length ctxs)%nat ->
  Zmod.unsigned (getReg regs 17) = 1 -> W2N (getReg regs 10) = 0%nat ->
  MsgExtra imgP curp ctxs qs regs ctxs3 qs3 ->
  fst (nth 0 qs3 ([], [])) = enq_q qs (getReg regs 11) \/
  exists m r, enq_q qs (getReg regs 11) = m :: r /\ fst (nth 0 qs3 ([], [])) = r.
Proof.
  exact (msg_round_enq_gen imgP imgP_nen imgP_capn imgP_npn imgP_dom0 imgP_dom1 imgP_dom2 imgP_src0 imgP_src1 imgP_dst0 imgP_dst1 curp ctxs qs regs ctxs3 qs3).
Qed.

Print Assumptions msg_round_enq.

(** Version generale : file 0 apres le tour d'un processus 0 dont les registres au site de l'[ecall] sont [regs] : l'octet a1 est ajoute si
    c'est un envoi (a7 = 1) sur l'endpoint 0 (a0 = 0), sinon la file est inchangee par le processus 0 ; le processus 1 peut en retirer la tete. *)
Theorem msg_round curp ctxs qs (regs : regsT) ctxs3 qs3 :
  W2N curp = 0%nat -> (36 * 0 + 35 <= List.length ctxs)%nat ->
  MsgExtra imgP curp ctxs qs regs ctxs3 qs3 ->
  let q' := (if andb (Z.eqb (Zmod.unsigned (getReg regs 17)) 1) (Nat.eqb (W2N (getReg regs 10)) 0)
             then enq_q qs (getReg regs 11) else fst (nth 0 qs ([], []))) in
  fst (nth 0 qs3 ([], [])) = q' \/ exists m r, q' = m :: r /\ fst (nth 0 qs3 ([], [])) = r.
Proof.
  exact (msg_round_gen imgP imgP_nen imgP_capn imgP_npn imgP_dom0 imgP_dom1 imgP_dom2 imgP_src0 imgP_src1 imgP_dst0 imgP_dst1 curp ctxs qs regs ctxs3 qs3).
Qed.

Print Assumptions msg_round.
