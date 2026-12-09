(** * T8 (relais) : [auto_next_w], variante de [KOut.auto_next] qui garde les témoins de [NextW]

    [KOut.auto_next] conclut [GoodO k' s'] dont les témoins existentiels (processus, contextes, files, machine) ne sont
    pas reliés, dans l'énoncé, à ceux de [NextW] (la tactique [good] les unifie dans la preuve, l'énoncé les perd).
    Ici les témoins de [NextW] sont des paramètres ([NextWB] : le corps de [NextW]) et la conclusion porte sur eux :
    journal [outlog k'] et [Auto k'] de l'état [(curp', ctxs', qs', m)] même de [NextW].  Preuves copiées de
    [KOut.nextw_digest] et [KOut.auto_next] (noyau inchangé) ; seuls l'énoncé, l'appel du digest et la tactique [good]
    changent. *)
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

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
Require Import KChain9 KUCon KUConImg.
Require Import KOut.
Local Notation stepI := KOut.stepI.

(** Le corps de [NextW], témoins en paramètres. *)
Definition NextWB (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word)) (t s : MPrivMachine)
  b_in (h' : HW) (curp' : word) (ctxs' : list word) (qs' : list (list word * list word))
  (R' : mem32 -> Prop) (m : RiscvMachine.RiscvMachine) (mc : Platform.MetricLogging.MetricLog) (h2 : HW) : Prop :=
    t = mkMPrivMachine b_in (of_hw h') Machine /\
    (s = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn P curp' ctxs' qs' R' m mc h2 /\
     PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
     RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
     USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8) /\
     CtxAll (pr_npn P) ctxs' /\ PmpPc (RiscvMachine.getPc m) h2 /\ AbsRun P (cs_of curp ctxs qs) (cs_of curp' ctxs' qs')) /\
    W2N curp' = ((W2N curp + 1) mod pr_npn P)%nat /\
    (length qs' = pr_nen P /\
     agree_abs (pr_npn P) (pr_nen P) (absOf ctxs' qs')
       (AbsKernel.step (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
          (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (pr_capn P)
          (absOf (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) qs)
          (decode_k (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) (W2N curp) (pr_nen P)))) /\
    ctxs_k (W2N curp) (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) ctxs' /\

    RiscvMachine.getPc m = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp' + 32) ctxs' (bits.of_Z 32 0))) (-4)) /\
    (forall r, In r save_regs -> getReg (RiscvMachine.getRegs m) r = nth (36 * W2N curp' + Z.to_nat r) ctxs' (bits.of_Z 32 0)).
Lemma NextW_NextWB P curp ctxs qs t s : NextW P curp ctxs qs t s ->
  exists b_in h' curp' ctxs' qs' R' m mc h2, NextWB P curp ctxs qs t s b_in h' curp' ctxs' qs' R' m mc h2.
Proof. intros (b & h' & c' & x' & q' & R' & m & mc & h2 & H). exists b, h', c', x', q', R', m, mc, h2. exact H. Qed.

Lemma NextWB_NextW P curp ctxs qs t s b_in h' curp' ctxs' qs' R' m mc h2 :
  NextWB P curp ctxs qs t s b_in h' curp' ctxs' qs' R' m mc h2 -> NextW P curp ctxs qs t s.
Proof. intros H. exists b_in, h', curp', ctxs', qs', R', m, mc, h2. exact H. Qed.

Definition GoodOW (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word)) (m : RiscvMachine.RiscvMachine) : Prop :=
  RiscvMachine.getLog m = outlog k /\ Auto k curp ctxs qs m.

(** Le digest de [KOut.nextw_digest], sur les témoins donnés. *)
Lemma nextw_digest_w curp ctxs qs R m0 mc0 h0 t s' b_in h' curp' ctxs' qs' R' m mc h2 :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  NextWB imgP curp ctxs qs t s' b_in h' curp' ctxs' qs' R' m mc h2 ->
  exists r pcE E,
    ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) pcE r /\
    (forall x, In x save_regs -> ctxw E (W2N curp) (Z.to_nat x) = getReg r x) /\
    ctxw E (W2N curp) 32 = ZToReg (Z.land (Zmod.unsigned (pcZ pcE)) (-4)) /\
    (forall q i, q <> W2N curp -> (i < 36)%nat -> ctxw E q i = ctxw ctxs q i) /\
    (s' = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn imgP curp' ctxs' qs' R' m mc h2 /\
     PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
     RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
     USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8) /\
     CtxAll (pr_npn imgP) ctxs' /\ PmpPc (RiscvMachine.getPc m) h2) /\
    (W2N curp < 3)%nat /\ W2N curp' = ((W2N curp + 1) mod 3)%nat /\
    agree_abs 3 2 (absOf ctxs' qs') (stepI (absOf E qs) (decode E (W2N curp) 2)) /\
    (forall q i, (q < 3)%nat -> (i < 36)%nat -> i <> 11%nat -> (q <> W2N curp \/ i <> 32%nat) ->
       ctxw ctxs' q i = ctxw E q i) /\
    ctxw ctxs' (W2N curp) 32 = Zmod.add (ctxw E (W2N curp) 32) (bits.of_Z 32 4) /\
    RiscvMachine.getPc m = ZToReg (Z.land (Zmod.unsigned (ctxw ctxs' (W2N curp') 32)) (-4)) /\
    (forall x, In x save_regs -> getReg (RiscvMachine.getRegs m) x = ctxw ctxs' (W2N curp') (Z.to_nat x)).
Proof.
  intros HD (mu & mcu & pcE & HTS & Hpcu & HV)
    (Ht & HG & Hq' & (Hlq & Hag) & Hck & Hpc & Hregs).
  pose proof HD as HD0. cbv [Dyn imgP] in HD.
  destruct HD as (Hl1 & Hl2 & Hcur & _).
  destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & (Hc0 & Hc1) & _ & Ht' & _ & _ & Hr' & _ & _ & _).
  rewrite Ht in Ht'. injection Ht' as Hb. cbn [mpbase getMachine] in Hr'.
  assert (Hbr : getRegs b_in = RiscvMachine.getRegs mu) by (rewrite Hb; exact Hr').
  assert (Hmepc : h_mepc h' = Z.land (Zmod.unsigned (pcZ pcE)) (-4)).
  { match goal with H : h_mepc h' = _ |- _ => rewrite H end. rewrite Hpcu. reflexivity. }
  set (p := W2N curp) in *.
  assert (Hp : (p < 3)%nat) by exact Hcur.
  assert (HlE : (36 * p + 35 <= length ctxs)%nat) by (rewrite Hl1; lia).
  assert (Hirq : irq_of (entry_ctxs p (getRegs b_in) h' ctxs) p = false).
  { apply irq_of_entry; [exact HlE|]. match goal with H : bitSlice (h_mcause h') 31 32 = _ |- _ => rewrite H end.
    rewrite riscv.Utility.BitSlice.bitSlice_alt by lia. change (2 ^ (32 - 31)) with 2. change (2 ^ 31) with 2147483648 in Hc1.
    Z.div_mod_to_equations. lia. }
  pose proof (ctxs_k_sync _ _ _ Hirq Hck) as (Htl & Htu & Htpc).
  rewrite (decode_k_sync _ _ _ Hirq) in Hag.
  assert (HlenE : length (entry_ctxs p (getRegs b_in) h' ctxs) = 108%nat) by (rewrite length_entry_ctxs by exact HlE; exact Hl1).
  destruct HG as (Hs & HD' & Hpm & Hhi & Hnp & Hu & HC & Hpp & _).
  exists (RiscvMachine.getRegs mu), pcE, (entry_ctxs p (getRegs b_in) h' ctxs).
  refine (conj HV (conj _ (conj _ (conj _ (conj (conj Hs (conj HD' (conj Hpm (conj Hhi (conj Hnp (conj Hu (conj HC Hpp)))))))
    (conj Hp (conj Hq' (conj Hag (conj _ (conj _ (conj Hpc Hregs))))))))))).
  - intros x Hx. unfold ctxw. rewrite <- Hbr. exact (nth_entry_saved p (getRegs b_in) h' ctxs x HlE Hx).
  - unfold ctxw. rewrite (nth_entry_32 p (getRegs b_in) h' ctxs HlE), Hmepc. reflexivity.
  - intros q i Hq Hi. unfold ctxw. exact (nth_entry_other p q i (getRegs b_in) h' ctxs HlE (fun E => Hq (eq_sym E)) Hi).
  - intros q i Hq Hi Hn11 Hqi. unfold ctxw. apply Htu.
    + rewrite HlenE. lia.
    + rewrite mod36 by exact Hi. exact Hn11.
    + intro E. destruct Hqi as [Hqi|Hqi]; [apply Hqi|apply Hqi]; nia.
  - unfold ctxw. exact Htpc.
Qed.

(** [KOut.auto_next] avec les témoins de [NextW] en paramètres. *)
Lemma auto_next_w k curp ctxs qs R m0 mc0 h0 t s' b_in h' curp' ctxs' qs' R' m mc h2 :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> Auto k curp ctxs qs m0 ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (outlog k) ->
  NextWB imgP curp ctxs qs t s' b_in h' curp' ctxs' qs' R' m mc h2 ->
  (GoodOW k curp' ctxs' qs' m /\ (muS k s' < mu k (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0))%nat) \/ GoodOW (S k) curp' ctxs' qs' m.
Proof.
  intros HD HA HTV Hlog HB.
  destruct (nextw_digest_w curp ctxs qs R m0 mc0 h0 t s' b_in h' curp' ctxs' qs' R' m mc h2 HD HTV HB) as
    (r & pcE & E & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HC & Hpp).
  assert (Hlg : RiscvMachine.getLog m = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (outlog k))
    by (rewrite <- Hlog, Hs'; reflexivity).
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  unfold Auto in HA. cbv zeta in HA.
  set (pc0 := RiscvMachine.getPc m0) in *. set (rg := RiscvMachine.getRegs m0) in *.
  pose proof (HEs 17 In_sr17) as E17. pose proof (HEs 10 In_sr10) as E10. pose proof (HEs 11 In_sr11) as E11.
  pose proof (HEs 8 In_save_regs_8) as E8.
  pose proof (Hregs 8 In_save_regs_8) as R8. pose proof (Hregs 11 In_sr11) as R11.
  change (Z.to_nat 17) with 17%nat in E17. change (Z.to_nat 10) with 10%nat in E10.
  change (Z.to_nat 11) with 11%nat in E11, R11. change (Z.to_nat 8) with 8%nat in E8, R8.
  Ltac kpW Hkeep q j := rewrite (Hkeep q j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(first [left; lia | right; lia])).
  Ltac goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp :=
    match goal with |- GoodOW _ _ _ _ _ => refine (conj _ _) end.
  (* le contexte [q] (autre que le processus courant) garde sa valeur de la case [j] *)
  Ltac coldW Hkeep HEo q j Hcq :=
    kpW Hkeep q j; rewrite (HEo q j ltac:(lia) ltac:(lia)), Hcq; reflexivity.
  (* le pc du processus suivant, lu dans son contexte *)
  Ltac pcnW Hpc Hcur' Hkeep HEo q Hcq := rewrite Hpc, Hcur'; coldW Hkeep HEo q 32%nat Hcq.
  (* la case a1 d'un autre processus, par l'accord abstrait *)
  Ltac coneW HEo Hloc q Hcq := exact (eq_trans (Hloc q ltac:(lia)) (eq_trans (HEo q 11%nat ltac:(lia) ltac:(lia)) Hcq)).
  Ltac cone2W HEo Hloc q Hcq := exact (eq_trans (Hloc q ltac:(lia) ltac:(lia)) (eq_trans (HEo q 11%nat ltac:(lia) ltac:(lia)) Hcq)).
  Ltac mududW Hs' := rewrite Hs'; unfold muS; cbn [mpbase getMachine].
  destruct HA as
    [ (Hc & Hpc0 & Hk & Hq0 & Hq1 & Hc1 & Hc2)
    | [ (Hc & Hpc0 & Hk & Hq0 & Hq1 & Hc0 & Hc8 & Hc2)
    | [ (Hc & Hpc0 & Hk & Hq0 & Hq1 & Hc0 & Hc8 & Hc1 & Hc111)
    | [ (Hc & Hpc0 & Hk & Hr8 & Hq0 & Hq1 & Hc1 & Hc111 & Hc2 & Hc211)
    | [ (Hc & Hpc0 & Hk & Hr11 & Hq0 & Hq1 & Hc0 & Hc8 & Hc2 & Hc211)
    | [ (Hc & Hpc0 & Hr11 & Hq0 & Hq1 & Hc0 & Hc8 & Hc1)
    | [ (Hc & Hpc0 & Hr8 & Hq0 & Hq1 & Hc1 & Hc2)
    | [ (Hc & Hpc0 & Hq0 & Hq1 & Hc0 & Hc8 & Hc2)
    | [ (Hc & Hpc0 & Hq0 & Hq1 & Hc0 & Hc8 & Hc1 & Hc111)
    | [ (Hc & Hpc0 & Hr8 & Hq0 & Hq1 & Hc1 & Hc111 & Hc2 & Hc211)
    |   (Hc & Hpc0 & Hr11 & Hq0 & Hq1 & Hc0 & Hc8 & Hc2 & Hc211) ] ] ] ] ] ] ] ] ] ].
  - (* A -> B : send du producteur *)
    subst k.
    destruct (V1 Hpc0) as (-> & (H17 & _) & (H8 & H10 & H11)).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_send E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_send ctxs' E qs' qs Hag Hq0) as (Hq0' & Hq1' & Hl).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x3000) by (pcnW Hpc Hcur' Hkeep HEo 1%nat Hc1).
    left. split; cycle 1.
    { mududW Hs'. rewrite Hpcn, Hpc0, mu_3000, mu_2000. lia. }
    goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; left. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * rewrite Hq0'. f_equal. exact (eq_trans E11 H11).
      * rewrite Hq1'. exact Hq1.
      * rewrite H32, HE32. reflexivity.
      * kpW Hkeep 0%nat 8%nat. rewrite E8. exact H8.
      * coldW Hkeep HEo 2%nat 32%nat Hc2.
  - (* B -> GB : recv du consommateur sur une file vide (sentinelle) *)
    subst k.
    destruct (V4 (or_introl Hpc0)) as (-> & (H17 & _) & (H10 & H11)).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_recv E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_recv_empty ctxs' E qs' qs Hag Hq1) as (Hq1' & Hq0' & Hl).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x1C00) by (pcnW Hpc Hcur' Hkeep HEo 2%nat Hc2).
    left. split; cycle 1.
    { mududW Hs'. rewrite Hpcn, Hpc0, mu_1C00, mu_3000. lia. }
    goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; left. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * rewrite Hq0'. exact Hq0.
      * exact Hq1'.
      * coldW Hkeep HEo 0%nat 32%nat Hc0.
      * coldW Hkeep HEo 0%nat 8%nat Hc8.
      * rewrite H32, HE32. reflexivity.
      * exact (eq_trans (Hl 1%nat ltac:(lia)) (eq_trans E11 H11)).
  - (* GB -> T4 : recv du relais, la file 0 porte le premier caractère *)
    subst k.
    destruct (V6 (or_introl Hpc0)) as (-> & H17 & H10 & H11).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_recv_r E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_recv_r ctxs' E qs' qs _ Hag Hq0) as (Hq0' & Hq1' & H83 & Hl).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x2078) by (pcnW Hpc Hcur' Hkeep HEo 0%nat Hc0).
    assert (Hrn : getReg (RiscvMachine.getRegs m) 8 = ZToReg 0) by (rewrite R8, Hcur'; coldW Hkeep HEo 0%nat 8%nat Hc8).
    left. split; cycle 1.
    { mududW Hs'. rewrite Hpcn, Hpc0, (mu_2078_t _ _ eq_refl Hrn), mu_1C00. lia. }
    goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; left. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * exact Hrn.
      * rewrite Hq0'. reflexivity.
      * rewrite Hq1'. exact Hq1.
      * coldW Hkeep HEo 1%nat 32%nat Hc1.
      * cone2W HEo Hl 1%nat Hc111.
      * rewrite H32, HE32. reflexivity.
      * exact H83.
  - (* T4 -> T5 : yield du producteur *)
    subst k.
    destruct (V2 Hpc0) as (-> & (H17 & _) & (HY & HY11)).
    rewrite Hr8, unsigned_imod in HY.
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_yield E 0 (eq_trans E17 H17)) in Hag.
    destruct (agree_yield ctxs' E qs' qs 0 Hag) as (Hq0' & Hq1' & Hloc).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x3068) by (pcnW Hpc Hcur' Hkeep HEo 1%nat Hc1).
    assert (Hrn : getReg (RiscvMachine.getRegs m) 11 = ZToReg (-1)).
    { rewrite R11, Hcur'. coneW HEo Hloc 1%nat Hc111. }
    left. split; cycle 1.
    { mududW Hs'. rewrite Hpcn, Hpc0, (mu_3068_n _ _ Hrn), (mu_2078_t _ _ eq_refl Hr8). lia. }
    goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; right; left. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * exact Hrn.
      * rewrite Hq0'. exact Hq0.
      * rewrite Hq1'. exact Hq1.
      * rewrite H32, HE32. reflexivity.
      * kpW Hkeep 0%nat 8%nat. rewrite E8. rewrite nextz_mod in HY. exact HY.
      * coldW Hkeep HEo 2%nat 32%nat Hc2.
      * coneW HEo Hloc 2%nat Hc211.
  - (* T5 -> S6 : le consommateur cède (la sentinelle ne s'écrit pas) *)
    subst k.
    destruct (V5 Hpc0) as (-> & (H17 & _) & _).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_yield E 1 (eq_trans E17 H17)) in Hag.
    destruct (agree_yield ctxs' E qs' qs 1 Hag) as (Hq0' & Hq1' & Hloc).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x1C10) by (pcnW Hpc Hcur' Hkeep HEo 2%nat Hc2).
    left. split; cycle 1.
    { mududW Hs'. rewrite Hpcn, Hpc0, mu_1C10, (mu_3068_n _ _ Hr11). lia. }
    goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. unfold phase_log. rewrite reg_eqb_refl32, Hr11. unfold cons_out. rewrite reg_eqb_refl32. reflexivity.
    + right; right; right; right; right; left. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * rewrite R11, Hcur'. coneW HEo Hloc 2%nat Hc211.
      * rewrite Hq0'. exact Hq0.
      * rewrite Hq1'. exact Hq1.
      * coldW Hkeep HEo 0%nat 32%nat Hc0.
      * coldW Hkeep HEo 0%nat 8%nat Hc8.
      * rewrite H32, HE32. reflexivity.
  - (* S6 -> S1 : le relais envoie [msgw i] sur l'endpoint 1 *)
    assert (Hne : Utility.reg_eqb (getReg rg 11) (ZToReg (-1)) = false) by (rewrite Hr11; apply msgw_ne_mod).
    destruct (V7 Hpc0) as (_ & Hf). destruct (Hf Hne) as (-> & H17 & H10 & H11).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_send_r E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_send_r ctxs' E qs' qs Hag Hq1) as (Hq1' & Hq0' & Hl).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x2098) by (pcnW Hpc Hcur' Hkeep HEo 0%nat Hc0).
    left. split; cycle 1.
    { mududW Hs'. rewrite Hpcn, Hpc0, mu_2098, mu_1C10. lia. }
    goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; right; right; right; left. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * rewrite R8, Hcur'. coldW Hkeep HEo 0%nat 8%nat Hc8.
      * rewrite Hq0'. exact Hq0.
      * rewrite Hq1'. f_equal. exact (eq_trans E11 (eq_trans H11 Hr11)).
      * coldW Hkeep HEo 1%nat 32%nat Hc1.
      * rewrite H32, HE32. reflexivity.
  - (* S1 -> S2 : le producteur envoie [msgw i1] sur l'endpoint 0 *)
    destruct (V3 Hpc0) as (-> & (H17 & _) & HSV).
    unfold SendV in HSV. rewrite Hr8, unsigned_imod in HSV. destruct HSV as (H8 & H10 & H11).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_send E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_send ctxs' E qs' qs Hag Hq0) as (Hq0' & Hq1' & Hl).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x3078) by (pcnW Hpc Hcur' Hkeep HEo 1%nat Hc1).
    left. split; cycle 1.
    { mududW Hs'. rewrite Hpcn, Hpc0, mu_3078, mu_2098. lia. }
    goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; right; right; right; right; left. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * rewrite Hq0'. f_equal. exact (eq_trans E11 H11).
      * rewrite Hq1'. exact Hq1.
      * rewrite H32, HE32. reflexivity.
      * kpW Hkeep 0%nat 8%nat. rewrite E8. exact H8.
      * coldW Hkeep HEo 2%nat 32%nat Hc2.
  - (* S2 -> S3 : le consommateur reçoit [msgw i] sur l'endpoint 1 *)
    destruct (V4 (or_intror Hpc0)) as (-> & (H17 & _) & (H10 & H11)).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_recv E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_recv ctxs' E qs' qs _ Hag Hq1) as (Hq1' & Hq0' & H47 & Hl).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x1C24) by (pcnW Hpc Hcur' Hkeep HEo 2%nat Hc2).
    left. split; cycle 1.
    { mududW Hs'. rewrite Hpcn, Hpc0, mu_1C24, mu_3078. lia. }
    goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; right; right; right; right; right; left. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * rewrite Hq0'. exact Hq0.
      * exact Hq1'.
      * coldW Hkeep HEo 0%nat 32%nat Hc0.
      * coldW Hkeep HEo 0%nat 8%nat Hc8.
      * rewrite H32, HE32. reflexivity.
      * exact H47.
  - (* S3 -> S4 : le relais reçoit [msgw i1] sur l'endpoint 0 *)
    destruct (V6 (or_intror Hpc0)) as (-> & H17 & H10 & H11).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_recv_r E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_recv_r ctxs' E qs' qs _ Hag Hq0) as (Hq0' & Hq1' & H83 & Hl).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x2078) by (pcnW Hpc Hcur' Hkeep HEo 0%nat Hc0).
    assert (Hrn : getReg (RiscvMachine.getRegs m) 8 = ZToReg (Z.of_nat (S k mod 20))).
    { rewrite R8, Hcur'. coldW Hkeep HEo 0%nat 8%nat Hc8. }
    left. split; cycle 1.
    { mududW Hs'. rewrite Hpcn, Hpc0, mu_1C24.
      rewrite (mu_2078_s _ _).
      - lia.
      - destruct k as [|k']; [right | left; lia].
        rewrite Hrn. vm_compute. reflexivity. }
    goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; right; right; right; right; right; right; left. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * exact Hrn.
      * rewrite Hq0'. reflexivity.
      * rewrite Hq1'. exact Hq1.
      * coldW Hkeep HEo 1%nat 32%nat Hc1.
      * cone2W HEo Hl 1%nat Hc111.
      * rewrite H32, HE32. reflexivity.
      * exact H83.
  - (* S4 -> S5 : yield du producteur *)
    destruct (V2 Hpc0) as (-> & (H17 & _) & (HY & HY11)).
    rewrite Hr8, unsigned_imod in HY.
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_yield E 0 (eq_trans E17 H17)) in Hag.
    destruct (agree_yield ctxs' E qs' qs 0 Hag) as (Hq0' & Hq1' & Hloc).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x3068) by (pcnW Hpc Hcur' Hkeep HEo 1%nat Hc1).
    assert (Hrn : getReg (RiscvMachine.getRegs m) 11 = msgw (Z.of_nat (k mod 20))).
    { rewrite R11, Hcur'. coneW HEo Hloc 1%nat Hc111. }
    left. split; cycle 1.
    { mududW Hs'. rewrite Hpcn, Hpc0, (mu_3068_s _ _ _ Hrn).
      rewrite (mu_2078_s _ _).
      - lia.
      - destruct k as [|k']; [right | left; lia].
        rewrite Hr8. vm_compute. reflexivity. }
    goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; right; right; right; right; right; right; right. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * exact Hrn.
      * rewrite Hq0'. exact Hq0.
      * rewrite Hq1'. exact Hq1.
      * rewrite H32, HE32. reflexivity.
      * kpW Hkeep 0%nat 8%nat. rewrite E8. rewrite nextz_mod in HY. exact HY.
      * coldW Hkeep HEo 2%nat 32%nat Hc2.
      * coneW HEo Hloc 2%nat Hc211.
  - (* S5 -> S6 : le consommateur écrit [msgw i] puis cède *)
    destruct (V5 Hpc0) as (-> & (H17 & _) & _).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_yield E 1 (eq_trans E17 H17)) in Hag.
    destruct (agree_yield ctxs' E qs' qs 1 Hag) as (Hq0' & Hq1' & Hloc).
    assert (Hpcn : RiscvMachine.getPc m = pcZ 0x1C10) by (pcnW Hpc Hcur' Hkeep HEo 2%nat Hc2).
    right. goodW Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. unfold phase_log. rewrite reg_eqb_refl32, Hr11. reflexivity.
    + right; right; right; right; right; left. repeat split.
      * exact Hcur'.
      * exact Hpcn.
      * rewrite R11, Hcur'. coneW HEo Hloc 2%nat Hc211.
      * rewrite Hq0'. exact Hq0.
      * rewrite Hq1'. exact Hq1.
      * coldW Hkeep HEo 0%nat 32%nat Hc0.
      * coldW Hkeep HEo 0%nat 8%nat Hc8.
      * rewrite H32, HE32. reflexivity.
Qed.
