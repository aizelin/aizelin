(** * Deux exécutions : les actions abstraites d'une phase ne dépendent que des registres à la trap.

    [phase_acts_congr] : [KChain8.phase_acts] (l'action [Compute] portant le mot a1 sauvegardé, puis l'action décodée) ne lit
    que les cases a0, a1 et a7 du bloc du processus courant, que [entry_ctxs] remplit avec les registres à la trap :
    elle ne dépend ni du reste des contextes (donc pas de ceux des autres processus) ni de la mémoire. *)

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
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR processor.KernelPmpProc coqutil.Byte riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
Require Import KChain9 KUCon KUConImg.
Require KOut.
Section TwoRun.
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
  Lemma In_save_regs_10 : In 10 save_regs.
  Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.
  Lemma In_save_regs_11 : In 11 save_regs.
  Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.
  Lemma In_save_regs_17 : In 17 save_regs.
  Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.

  Lemma irq_of_entry_val p (regs : regsT) (h : HW) (c : list word) :
    (36 * p + 35 <= length c)%nat -> irq_of (entry_ctxs p regs h c) p = is_irq (ZToReg (h_mcause h)).
  Proof.
    intros Hc. pose proof (length_saves_save_list p regs c Hc) as Hl1.
    unfold irq_of, entry_ctxs.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_same by solve_len2.
    reflexivity.
  Qed.

  Lemma irq_of_entry_eq p (regs : regsT) (h : HW) (ctxs1 ctxs2 : list word) :
    (36 * p + 35 <= length ctxs1)%nat -> (36 * p + 35 <= length ctxs2)%nat ->
    irq_of (entry_ctxs p regs h ctxs1) p = irq_of (entry_ctxs p regs h ctxs2) p.
  Proof.
    intros H1 H2. rewrite (irq_of_entry_val p regs h ctxs1 H1), (irq_of_entry_val p regs h ctxs2 H2). reflexivity.
  Qed.

  Lemma phase_acts_congr p (regs : regsT) (h : HW) (ctxs1 ctxs2 : list word) nen :
    (36 * p + 35 <= length ctxs1)%nat -> (36 * p + 35 <= length ctxs2)%nat ->
    phase_acts p regs h ctxs1 nen = phase_acts p regs h ctxs2 nen.
  Proof.
    intros H1 H2. unfold phase_acts, decode_k. rewrite (irq_of_entry_eq p regs h ctxs1 ctxs2 H1 H2). unfold decode.
    pose proof (nth_entry_saved p regs h ctxs1 11 H1 In_save_regs_11) as A1.
    pose proof (nth_entry_saved p regs h ctxs2 11 H2 In_save_regs_11) as A2.
    pose proof (nth_entry_saved p regs h ctxs1 10 H1 In_save_regs_10) as B1.
    pose proof (nth_entry_saved p regs h ctxs2 10 H2 In_save_regs_10) as B2.
    pose proof (nth_entry_saved p regs h ctxs1 17 H1 In_save_regs_17) as C1.
    pose proof (nth_entry_saved p regs h ctxs2 17 H2 In_save_regs_17) as C2.
    change (Z.to_nat 11) with 11%nat in A1, A2. change (Z.to_nat 10) with 10%nat in B1, B2.
    change (Z.to_nat 17) with 17%nat in C1, C2.
    rewrite A1, A2, B1, B2, C1, C2. reflexivity.
  Qed.
End TwoRun.

Section TwoRunVals.
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).

  (** Les registres a0, a1, a7 à la trap d'un des six points de reprise : le numéro d'appel est fixé par le point de
      reprise, a1 par a1 (ou s0) au départ de la phase, et a0 pour les appels qui le lisent. *)
  Lemma valsat_regs (pc : word) (regs1 regs2 : regsT) pcE1 pcE2 (r1 r2 : regsT) :
    (pc = pcZ 0x2000 \/ pc = pcZ 0x2078 \/ pc = pcZ 0x2098 \/ pc = pcZ 0x3000 \/ pc = pcZ 0x3068 \/ pc = pcZ 0x3078 \/
     pc = pcZ 0x1C00 \/ pc = pcZ 0x1C10 \/ pc = pcZ 0x1C24) ->
    getReg regs1 8 = getReg regs2 8 -> getReg regs1 11 = getReg regs2 11 ->
    ValsAt pc regs1 pcE1 r1 -> ValsAt pc regs2 pcE2 r2 ->
    getReg r1 17 = getReg r2 17 /\ getReg r1 11 = getReg r2 11 /\
    (Zmod.unsigned (getReg r1 17) = 1 \/ Zmod.unsigned (getReg r1 17) = 2 -> getReg r1 10 = getReg r2 10).
  Proof.
    intros Hpc H8 H11 V1 V2.
    destruct V1 as (a1 & b1 & c1 & d1 & e1 & f1 & g1). destruct V2 as (a2 & b2 & c2 & d2 & e2 & f2 & g2).
    destruct Hpc as [E | [E | [E | [E | [E | [E | [E | [E | E] ] ] ] ] ] ] ].
    - destruct (a1 E) as (_ & (R17a & _) & (_ & R10a & R11a)). destruct (a2 E) as (_ & (R17b & _) & (_ & R10b & R11b)).
      refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
    - destruct (b1 E) as (_ & (R17a & _) & (_ & R11a)). destruct (b2 E) as (_ & (R17b & _) & (_ & R11b)).
      refine (conj _ (conj _ _)); [congruence | congruence | ].
      intros [H | H]; rewrite R17a in H; vm_compute in H; discriminate H.
    - destruct (c1 E) as (_ & (R17a & _) & (R8a & R10a & R11a)). destruct (c2 E) as (_ & (R17b & _) & (R8b & R10b & R11b)).
      rewrite H8 in R11a. refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
    - destruct (d1 (or_introl E)) as (_ & (R17a & _) & (R10a & R11a)). destruct (d2 (or_introl E)) as (_ & (R17b & _) & (R10b & R11b)).
      refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
    - destruct (e1 E) as (_ & (R17a & _) & R11a). destruct (e2 E) as (_ & (R17b & _) & R11b).
      refine (conj _ (conj _ _)); [congruence | congruence | ].
      intros [H | H]; rewrite R17a in H; vm_compute in H; discriminate H.
    - destruct (d1 (or_intror E)) as (_ & (R17a & _) & (R10a & R11a)). destruct (d2 (or_intror E)) as (_ & (R17b & _) & (R10b & R11b)).
      refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
    - destruct (f1 (or_introl E)) as (_ & R17a & R10a & R11a). destruct (f2 (or_introl E)) as (_ & R17b & R10b & R11b).
      refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
    - destruct (Utility.reg_eqb (getReg regs1 11) (ZToReg (-1))) eqn:Hb.
      + destruct ((proj1 (g1 E)) ltac:(first [exact Hb | reflexivity])) as (_ & R17a & R10a & R11a).
        assert (Hb2 : Utility.reg_eqb (getReg regs2 11) (ZToReg (-1)) = true) by (rewrite <- H11; exact Hb).
        destruct ((proj1 (g2 E)) Hb2) as (_ & R17b & R10b & R11b).
        refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
      + destruct ((proj2 (g1 E)) ltac:(first [exact Hb | reflexivity])) as (_ & R17a & R10a & R11a).
        assert (Hb2 : Utility.reg_eqb (getReg regs2 11) (ZToReg (-1)) = false) by (rewrite <- H11; exact Hb).
        destruct ((proj2 (g2 E)) Hb2) as (_ & R17b & R10b & R11b).
        refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
    - destruct (f1 (or_intror E)) as (_ & R17a & R10a & R11a). destruct (f2 (or_intror E)) as (_ & R17b & R10b & R11b).
      refine (conj _ (conj _ _)); [congruence | congruence | intros _; congruence].
  Qed.

  (** Les actions de la phase ne dépendent que de a1, a7 et, pour les appels, de a0 aux registres de la trap. *)
  Lemma phase_acts_regs p (regs1 regs2 : regsT) (h1 h2 : HW) (ctxs1 ctxs2 : list word) nen :
    (36 * p + 35 <= length ctxs1)%nat -> (36 * p + 35 <= length ctxs2)%nat ->
    is_irq (ZToReg (h_mcause h1)) = is_irq (ZToReg (h_mcause h2)) ->
    getReg regs1 11 = getReg regs2 11 -> getReg regs1 17 = getReg regs2 17 ->
    (Zmod.unsigned (getReg regs1 17) = 1 \/ Zmod.unsigned (getReg regs1 17) = 2 -> getReg regs1 10 = getReg regs2 10) ->
    phase_acts p regs1 h1 ctxs1 nen = phase_acts p regs2 h2 ctxs2 nen.
  Proof.
    intros L1 L2 Eirq E11 E17 E10. unfold phase_acts, decode_k.
    rewrite (irq_of_entry_val p regs1 h1 ctxs1 L1), (irq_of_entry_val p regs2 h2 ctxs2 L2), Eirq. unfold decode.
    pose proof (nth_entry_saved p regs1 h1 ctxs1 11 L1 In_save_regs_11) as A1.
    pose proof (nth_entry_saved p regs2 h2 ctxs2 11 L2 In_save_regs_11) as A2.
    pose proof (nth_entry_saved p regs1 h1 ctxs1 10 L1 In_save_regs_10) as B1.
    pose proof (nth_entry_saved p regs2 h2 ctxs2 10 L2 In_save_regs_10) as B2.
    pose proof (nth_entry_saved p regs1 h1 ctxs1 17 L1 In_save_regs_17) as C1.
    pose proof (nth_entry_saved p regs2 h2 ctxs2 17 L2 In_save_regs_17) as C2.
    change (Z.to_nat 11) with 11%nat in A1, A2. change (Z.to_nat 10) with 10%nat in B1, B2.
    change (Z.to_nat 17) with 17%nat in C1, C2.
    rewrite A1, A2, B1, B2, C1, C2. rewrite <- E17, <- E11.
    destruct (Z.eqb (Zmod.unsigned (getReg regs1 17)) 1) eqn:Ea.
    - apply Z.eqb_eq in Ea. rewrite <- (E10 (or_introl Ea)). reflexivity.
    - destruct (Z.eqb (Zmod.unsigned (getReg regs1 17)) 2) eqn:Eb.
      + apply Z.eqb_eq in Eb. rewrite <- (E10 (or_intror Eb)). reflexivity.
      + reflexivity.
  Qed.
End TwoRunVals.

Section TwoRunCanon.
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).

  (** L'action décodée, écrite sur les valeurs de a7, a0 (voir [Kernel.decode]). *)
  Definition decode_v (p : nat) (a7 a0 : word) (nen : nat) : AbsKernel.Action (V := word) :=
    let e := W2N a0 in
    if andb (Z.eqb (Zmod.unsigned a7) 1) (Nat.ltb e nen) then AbsKernel.Act p (AbsKernel.Send e)
    else if andb (Z.eqb (Zmod.unsigned a7) 2) (Nat.ltb e nen) then AbsKernel.Act p (AbsKernel.Recv e)
    else AbsKernel.Act p (AbsKernel.Compute (fun v => v)).

  Definition actsC (p : nat) (a7 a0 a1 : word) (nen : nat) : list (AbsKernel.Action (V := word)) :=
    [AbsKernel.Act p (AbsKernel.Compute (fun _ => a1)); decode_v p a7 a0 nen].

  Lemma phase_acts_C p (regs : regsT) (h : HW) (ctxs : list word) nen :
    (36 * p + 35 <= length ctxs)%nat -> is_irq (ZToReg (h_mcause h)) = false ->
    phase_acts p regs h ctxs nen = actsC p (getReg regs 17) (getReg regs 10) (getReg regs 11) nen.
  Proof.
    intros L Hni. unfold phase_acts, decode_k, actsC, decode_v. rewrite (irq_of_entry_val p regs h ctxs L), Hni. unfold decode.
    pose proof (nth_entry_saved p regs h ctxs 11 L In_save_regs_11) as A.
    pose proof (nth_entry_saved p regs h ctxs 10 L In_save_regs_10) as B.
    pose proof (nth_entry_saved p regs h ctxs 17 L In_save_regs_17) as C.
    change (Z.to_nat 11) with 11%nat in A. change (Z.to_nat 10) with 10%nat in B. change (Z.to_nat 17) with 17%nat in C.
    rewrite A, B, C. reflexivity.
  Qed.

  (** (a7, a0, a1) à la trap selon le point de reprise [pc], s0 et a1 au départ de la phase. *)
  Definition canon_regs (pc r8 r11 : word) : word * word * word :=
    let z := Zmod.unsigned pc in
    if Z.eqb z 0x2000 then (ZToReg 1, ZToReg 0, msgw 0)
    else if Z.eqb z 0x2078 then (ZToReg 0, ZToReg 0, r11)
    else if Z.eqb z 0x2098 then (ZToReg 1, ZToReg 0, msgw (Zmod.unsigned r8))
    else if orb (Z.eqb z 0x3000) (Z.eqb z 0x3078) then (ZToReg 2, ZToReg 1, ZToReg (-1))
    else if Z.eqb z 0x3068 then (ZToReg 0, ZToReg 0, cy_a r11)
    else if orb (Z.eqb z 0x1C00) (Z.eqb z 0x1C24) then (ZToReg 2, ZToReg 0, ZToReg (-1))
    else if Z.eqb z 0x1C10 then (if Utility.reg_eqb r11 (ZToReg (-1)) then (ZToReg 2, ZToReg 0, ZToReg (-1)) else (ZToReg 1, ZToReg 1, r11))
    else (ZToReg 0, ZToReg 0, ZToReg 0).

  Definition canon_acts (p : nat) (pc r8 r11 : word) (nen : nat) : list (AbsKernel.Action (V := word)) :=
    match canon_regs pc r8 r11 with (a70, a1) => match a70 with (a7, a0) => actsC p a7 a0 a1 nen end end.

  Lemma decode_v_a7_0 p a0 a0' nen : decode_v p (ZToReg 0) a0 nen = decode_v p (ZToReg 0) a0' nen.
  Proof. unfold decode_v. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia). reflexivity. Qed.

  (** Aux six points de reprise, les actions d'une phase sont celles du canon : elles ne dépendent que de [pc], s0 et a1
      au départ de la phase. *)
  Lemma phase_acts_canon (pc : word) (regs0 : regsT) pcE (r : regsT) p (h : HW) (ctxs : list word) nen :
    (pc = pcZ 0x2000 \/ pc = pcZ 0x2078 \/ pc = pcZ 0x2098 \/ pc = pcZ 0x3000 \/ pc = pcZ 0x3068 \/ pc = pcZ 0x3078 \/
     pc = pcZ 0x1C00 \/ pc = pcZ 0x1C10 \/ pc = pcZ 0x1C24) ->
    ValsAt pc regs0 pcE r -> (36 * p + 35 <= length ctxs)%nat -> is_irq (ZToReg (h_mcause h)) = false ->
    phase_acts p r h ctxs nen = canon_acts p pc (getReg regs0 8) (getReg regs0 11) nen.
  Proof.
    intros Hpc V L Hni. rewrite (phase_acts_C p r h ctxs nen L Hni). unfold canon_acts.
    destruct V as (a1 & b1 & c1 & d1 & e1 & f1 & g1).
    assert (Hu : forall v, 0 <= v < 2 ^ 32 -> Zmod.unsigned (pcZ v) = v)
      by (intros v Hv; unfold pcZ; apply unsigned_ZToReg32; exact Hv).
    destruct Hpc as [E | [E | [E | [E | [E | [E | [E | [E | E] ] ] ] ] ] ] ].
    - destruct (a1 E) as (_ & (R17 & _) & (_ & R10 & R11)).
      subst pc. unfold canon_regs. rewrite (Hu 0x2000 ltac:(lia)). cbv [Z.eqb Pos.eqb orb actsC]. rewrite R17, R10, R11. reflexivity.
    - destruct (b1 E) as (_ & (R17 & _) & (_ & R11)).
      subst pc. unfold canon_regs. rewrite (Hu 0x2078 ltac:(lia)). cbv [Z.eqb Pos.eqb orb actsC]. rewrite R17, R11. rewrite (decode_v_a7_0 p (getReg r 10) (ZToReg 0) nen). reflexivity.
    - destruct (c1 E) as (_ & (R17 & _) & (R8 & R10 & R11)).
      subst pc. unfold canon_regs. rewrite (Hu 0x2098 ltac:(lia)). cbv [Z.eqb Pos.eqb orb actsC]. rewrite R17, R10, R11. reflexivity.
    - destruct (d1 (or_introl E)) as (_ & (R17 & _) & (R10 & R11)).
      subst pc. unfold canon_regs. rewrite (Hu 0x3000 ltac:(lia)). cbv [Z.eqb Pos.eqb orb actsC]. rewrite R17, R10, R11. reflexivity.
    - destruct (e1 E) as (_ & (R17 & _) & R11).
      subst pc. unfold canon_regs. rewrite (Hu 0x3068 ltac:(lia)). cbv [Z.eqb Pos.eqb orb actsC]. rewrite R17, R11. rewrite (decode_v_a7_0 p (getReg r 10) (ZToReg 0) nen). reflexivity.
    - destruct (d1 (or_intror E)) as (_ & (R17 & _) & (R10 & R11)).
      subst pc. unfold canon_regs. rewrite (Hu 0x3078 ltac:(lia)). cbv [Z.eqb Pos.eqb orb actsC]. rewrite R17, R10, R11. reflexivity.
    - destruct (f1 (or_introl E)) as (_ & R17 & R10 & R11).
      subst pc. unfold canon_regs. rewrite (Hu 0x1C00 ltac:(lia)). cbv [Z.eqb Pos.eqb orb actsC]. rewrite R17, R10, R11. reflexivity.
    - destruct (g1 E) as (G1t & G1f).
      subst pc. unfold canon_regs. rewrite (Hu 0x1C10 ltac:(lia)).
      destruct (Utility.reg_eqb (getReg regs0 11) (ZToReg (-1))) eqn:Hb.
      + destruct (G1t ltac:(first [exact Hb | reflexivity])) as (_ & R17 & R10 & R11).
        cbv [Z.eqb Pos.eqb orb actsC]. rewrite R17, R10, R11. reflexivity.
      + destruct (G1f ltac:(first [exact Hb | reflexivity])) as (_ & R17 & R10 & R11).
        cbv [Z.eqb Pos.eqb orb actsC]. rewrite R17, R10, R11. reflexivity.
    - destruct (f1 (or_intror E)) as (_ & R17 & R10 & R11).
      subst pc. unfold canon_regs. rewrite (Hu 0x1C24 ltac:(lia)). cbv [Z.eqb Pos.eqb orb actsC]. rewrite R17, R10, R11. reflexivity.
  Qed.
End TwoRunCanon.

Section TwoRunPhase.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** Les six points de reprise des processus 0 et 1 (le processus 2 n'a pas d'action canonique : son a1 n'est pas fixé
      par le point de reprise). *)
  Definition SixPc (pc : word) : Prop :=
    pc = pcZ 0x2000 \/ pc = pcZ 0x2078 \/ pc = pcZ 0x2098 \/ pc = pcZ 0x3000 \/ pc = pcZ 0x3068 \/ pc = pcZ 0x3078 \/
    pc = pcZ 0x1C00 \/ pc = pcZ 0x1C10 \/ pc = pcZ 0x1C24.

  Lemma dyn_len (P : Params) curp ctxs qs R m0 mc0 h0 : Dyn P curp ctxs qs R m0 mc0 h0 ->
    Datatypes.length ctxs = (36 * pr_npn P)%nat /\ (W2N curp < pr_npn P)%nat.
  Proof.
    intros H. destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Dyn] in H. destruct H as (Hl1 & Hl2 & Hcur & _). cbn [pr_npn]. exact (conj Hl1 Hcur).
  Qed.

  (** Une phase complète, avec les actions abstraites de la phase fixées par son état de départ : le point de reprise,
      s0 et a1 (et rien d'autre : ni les contextes des autres processus, ni la mémoire). *)
  Theorem good2_stepC (P : Params) : Stat2 P -> KSafeGWA P ->
    forall curp ctxs qs R m0 mc0 h0,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
      CtxAll (pr_npn P) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> SixPc (RiscvMachine.getPc m0) ->
      UT (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
        (fun t => t.(mpmode) = Machine /\
           RT t (fun s' => logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) /\
                           NextWA P curp ctxs qs t s' /\
                           exists b_in h', t = mkMPrivMachine b_in (of_hw h') Machine /\
                             phase_acts (W2N curp) (getRegs b_in) h' ctxs (pr_nen P) =
                             canon_acts (W2N curp) (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 8)
                               (getReg (RiscvMachine.getRegs m0) 11) (pr_nen P))).
  Proof.
    intros HS2 HKS curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Hsix.
    pose proof HD as HD0. destruct (dyn_len _ _ _ _ _ _ _ _ HD) as (Hl1 & Hcur).
    unfold UT. eapply runsToNonDet.runsTo_weaken;
      [exact (KOut.good2_stepW Hled P HS2 HKS curp ctxs qs R m0 mc0 h0 HD0 Hpmp Hhi Hnpc Hu Hctx Hpcc)|].
    intros t (Hm & HTV & HRT). split; [exact Hm|].
    unfold RT in *. eapply runsToNonDet.runsTo_weaken; [exact HRT|].
    intros s' (Hl & HN). refine (conj Hl (conj HN _)).
    destruct HN as (b_in & h' & curp' & ctxs' & qs' & R' & m & mc & h2 & Ht & _).
    exists b_in, h'. refine (conj Ht _).
    destruct HTV as (m1 & mc1 & pcE & HTS & Hpcm & HV).
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & Hcr & _ & Ht2 & _ & _ & Hregs' & _).
    pose proof (eq_trans (eq_sym Ht) Ht2) as Hbt.
    assert (Hbin : b_in = mkMetricRiscvMachine mach' mc') by exact (f_equal mpbase Hbt).
    assert (Hr : getRegs b_in = RiscvMachine.getRegs m1) by (rewrite Hbin; cbn; exact Hregs').
    rewrite Hr.
    assert (Hlen : (36 * W2N curp + 35 <= Datatypes.length ctxs)%nat) by (rewrite Hl1; lia).
    assert (Hni : is_irq (ZToReg (h_mcause h')) = false).
    { pose proof (mci_of_trap h' _ _ _ cause info (f_equal mpcsrs Hbt) Hcr) as Hc31.
      apply is_irq_small. pose proof (bit31_small _ Hc31) as Hs.
      change (Zmod.unsigned (Zmod.of_Z (2 ^ 32) (h_mcause h')) < 2 ^ 31). rewrite Zmod.unsigned_of_Z. exact Hs. }
    exact (phase_acts_canon (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) pcE (RiscvMachine.getRegs m1)
             (W2N curp) h' ctxs (pr_nen P) Hsix HV Hlen Hni).
  Qed.
End TwoRunPhase.
