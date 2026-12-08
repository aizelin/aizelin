(** * (b2-i) : les cas de pas de [AutoQI] (consommateur, processus 2, producteur). *)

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

Require Import KLoopI KSafeGI KCfgInj KExitCsr KIrqCycle KGood2I KNodeInv KUserAl KNodeInvA KSafeGOI KStepIA KTrapG KChain6. 
Require Import KOutQW.
Require Import KOutQS KOutQT.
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
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Require Import KOutQI.

Lemma al_pp pp : (pp = 0x1C00 \/ pp = 0x1C10 \/ pp = 0x1C24) -> ZToReg (Z.land (Zmod.unsigned (pcZ pp)) (-4)) = pcZ pp.
Proof. intros [-> | [-> | ->] ]; first [reflexivity | (vm_compute; reflexivity)]. Qed.

Lemma al_cp cp : (cp = 0x3000 \/ cp = 0x3068 \/ cp = 0x3078) -> ZToReg (Z.land (Zmod.unsigned (pcZ cp)) (-4)) = pcZ cp.
Proof. intros [-> | [-> | ->] ]; first [reflexivity | (vm_compute; reflexivity)]. Qed.

Lemma px8_2078 i : px8 0x2078 i = nextz i. Proof. reflexivity. Qed.

(** Fait de table : le relais n'envoie que sur une file 1 vide. *)
Definition sendb (a : TT) : bool :=
  match a with (t, py, cp, hv, rp, rv, q0n, q1n) =>
    negb (Nat.eqb t 2) || negb (Z.eqb rp 0x1C10 && rv) || Nat.eqb q1n 0
  end.
Lemma RL_send : forallb sendb RL = true.
Proof. vm_compute. reflexivity. Qed.
Lemma Rch_send py cp hv q0n q1n : Rch 2%nat py cp hv 0x1C10 true q0n q1n -> q1n = 0%nat.
Proof.
  intros H. pose proof (proj1 (forallb_forall _ _) RL_send _ H) as F. unfold sendb in F.
  rewrite !Bool.orb_true_iff in F. destruct F as [ [F | F] | F].
  - discriminate F.
  - cbn in F. discriminate F.
  - apply Nat.eqb_eq in F. exact F.
Qed.

(** Changements de variables sur les champs de [QIfld]. *)
Lemma rvreg_CR k hv q1n rv : hv = false -> (q1n <= 1)%nat -> rvreg k hv q1n rv = rvreg k (Nat.ltb 0 q1n) 0%nat rv.
Proof. intros -> H. destruct rv; [ | reflexivity]. destruct q1n as [ | [ | q] ]; [reflexivity | reflexivity | lia]. Qed.

Lemma pidx_CR k hv q1n rv q0n : hv = false -> (q1n <= 1)%nat -> pidx k hv q1n rv q0n = pidx k (Nat.ltb 0 q1n) 0%nat rv q0n.
Proof. intros -> H. destruct rv; destruct q1n as [ | [ | q] ]; cbv [pidx b2n Nat.ltb]; try lia; try reflexivity. Qed.

Lemma q0cont_CR k hv q1n rv q0n : hv = false -> (q1n <= 1)%nat -> q0cont k hv q1n rv q0n = q0cont k (Nat.ltb 0 q1n) 0%nat rv q0n.
Proof.
  intros -> H. destruct q0n; [reflexivity|]. destruct rv; destruct q1n as [ | [ | q] ]; cbv [q0cont b2n Nat.ltb]; try lia; try reflexivity;
    f_equal; apply msgw_ic_cong; lia.
Qed.

Lemma rvreg_shift k hv q1n rv : rvreg k hv q1n rv = rvreg (k + b2n hv) false q1n rv.
Proof. destruct hv, rv; cbv [rvreg b2n]; try reflexivity; apply msgw_ic_cong; lia. Qed.

Lemma pidx_shift k hv q1n rv q0n : pidx k hv q1n rv q0n = pidx (k + b2n hv) false q1n rv q0n.
Proof. destruct hv; cbv [pidx b2n]; lia. Qed.

Lemma q0cont_shift k hv q1n rv q0n : q0cont k hv q1n rv q0n = q0cont (k + b2n hv) false q1n rv q0n.
Proof. destruct q0n; [reflexivity|]. destruct hv; cbv [q0cont b2n]; f_equal; apply msgw_ic_cong; lia. Qed.

Lemma q1w_shift k hv q1n : q1w k hv q1n = q1w (k + b2n hv) false q1n.
Proof. destruct q1n; [reflexivity|]. destruct hv; cbv [q1w b2n]; f_equal; apply msgw_ic_cong; lia. Qed.

Lemma pidx_RR k hv q1n q0n : (q0n <= 1)%nat -> pidx k hv q1n false q0n = pidx k hv q1n (Nat.ltb 0 q0n) 0%nat.
Proof. intros H. destruct hv; destruct q0n as [ | [ | q] ]; cbv [pidx b2n Nat.ltb Nat.leb]; try lia; try reflexivity. Qed.

Lemma pidx_RS k hv q0n : pidx k hv 0%nat true q0n = pidx k hv 1%nat false q0n.
Proof. destruct hv; cbv [pidx b2n]; lia. Qed.

Lemma q0cont_RS k hv q0n : q0cont k hv 0%nat true q0n = q0cont k hv 1%nat false q0n.
Proof. destruct q0n; [reflexivity|]. destruct hv; cbv [q0cont b2n]; f_equal; apply msgw_ic_cong; lia. Qed.

(** [recv] du relais sur la file 0 vide : le relais garde son a1. *)
Lemma agree_recv_r_empty (C' E : list word) (Q' qs : list (list word * list word)) :
  agree_abs 3 2 (absOf C' Q') (stepI (absOf E qs) (AbsKernel.Act 2 (AbsKernel.Recv 0))) -> q0of qs = [] ->
  q0of Q' = [] /\ q1of Q' = q1of qs /\
  (forall q, (q < 3)%nat -> nth (36 * q + 11) C' (bits.of_Z 32 0) = nth (36 * q + 11) E (bits.of_Z 32 0)).
Proof.
  intros (Hl & Hm) Hq. unfold q0of, q1of in *. refine (conj _ (conj _ _)).
  - pose proof (Hm 0%nat ltac:(lia)) as H. absH H. rewrite Hq in H. cbn in H. exact (eq_trans H Hq).
  - pose proof (Hm 1%nat ltac:(lia)) as H. absH H. rewrite Hq in H. cbn in H. try (rewrite Hq in H). exact H.
  - intros q Hq2. pose proof (Hl q Hq2) as H. absH H. rewrite Hq in H. cbn in H. try (rewrite Hq in H). exact H.
Qed.

(** * Consommateur avant [recv] (0x3000 ou 0x3078) *)
Lemma case_QR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp rv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 1%nat -> Rch 1%nat py cp hv rp rv q0n q1n -> cp <> 0x3068 ->
  QIfld k curp ctxs qs m0 py cp hv rp rv q0n q1n ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR Hcp HQ HTV Hlog HNW.
  destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & _).
  pose proof (Hhv Hcp) as Hhv'.
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q1 Hc) as (Hpc0 & _). destruct (Q4 ltac:(lia)) as (Hc2 & Hr2).
  destruct (Q6 ltac:(lia)) as (n & j & HPS & Hsite & Hpx).
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  assert (Hpc3 : RiscvMachine.getPc m0 = pcZ 0x3000 \/ RiscvMachine.getPc m0 = pcZ 0x3078).
  { rewrite Hpc0. destruct Hcp3 as [-> | [-> | ->] ]; [left; reflexivity | exfalso; apply Hcp; reflexivity | right; reflexivity]. }
  destruct (V4 Hpc3) as (-> & (H17 & _) & (H10 & H11)).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_recv E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  assert (Hnew : q1of qs' = [] /\ q0of qs' = q0of qs /\ ctxw ctxs' 1 11 = hvreg k (Nat.ltb 0 q1n) /\
      (forall q, (q < 3)%nat -> q <> 1%nat -> ctxw ctxs' q 11 = ctxw E q 11)).
  { subst hv. assert (Hq1o : q1n = 0%nat \/ q1n = 1%nat) by lia. destruct Hq1o as [Hz | Hz].
    - subst q1n.
      destruct (agree_recv_empty ctxs' E qs' qs Hag Q8) as (A & B & C). refine (conj A (conj B (conj _ _))).
      + exact (eq_trans (C 1%nat ltac:(lia)) (eq_trans E11 H11)).
      + intros q Hq Hne. exact (C q Hq).
    - subst q1n.
      assert (Hq1v : q1of qs = [msgw (ic k)]) by (rewrite Q8; cbv [q1w b2n]; rewrite Nat.add_0_r; reflexivity).
      destruct (agree_recv ctxs' E qs' qs (msgw (ic k)) Hag Hq1v) as (A & B & C & D). exact (conj A (conj B (conj C D))). }
  destruct Hnew as (Hq1' & Hq0' & H11' & Hl).
  subst s'.
  refine (mk_goodI k curp' ctxs' qs' R' m mc h2 py 0x3068 (Nat.ltb 0 q1n) rp rv q0n 0%nat HD' Hpm Hhi Hnp HCI
            (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _).
  - rewrite Hcur'. exact (Rch_CR py cp hv rp rv q0n q1n HR Hcp).
  - refine (QI_c2 k curp' ctxs' qs' m py 0x3068 (Nat.ltb 0 q1n) rp rv q0n 0%nat Hcur' _ _ _ _ _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. exact (al_pp rp HP3).
    + intros Hrp. rewrite R11, Hcur'. rewrite <- (rvreg_CR k hv q1n rv Hhv' Hq1n). exact (eq_trans (Hl 2%nat ltac:(lia) ltac:(lia)) (eq_trans (HEo 2%nat 11%nat ltac:(lia) ltac:(lia)) (Hr2 Hrp))).
    + rewrite H32, HE32. try reflexivity.
    + intros _. exact H11'.
    + exists n, j. refine (conj (PCtxW_same ctxs ctxs' n j Hsame HPS) (conj Hsite _)).
      rewrite <- (pidx_CR k hv q1n rv q0n Hhv' Hq1n). exact Hpx.
    + rewrite Hq0', Q7. exact (q0cont_CR k hv q1n rv q0n Hhv' Hq1n).
    + rewrite Hq1'. reflexivity.
Qed.

(** * Consommateur après [recv] (0x3068) : il imprime si [hv], puis cède la main *)
Lemma case_QH k curp ctxs qs R m0 mc0 h0 t s' py hv rp rv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 1%nat -> Rch 1%nat py 0x3068 hv rp rv q0n q1n ->
  QIfld k curp ctxs qs m0 py 0x3068 hv rp rv q0n q1n -> RiscvMachine.getLog m0 = outlog k ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase (k + b2n hv) s'.
Proof.
  intros HD Hc HR HQ Hl0 HTV Hlog HNW.
  destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & Hq1n & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q1 Hc) as (Hpc0 & Hr11'). pose proof (Hr11' eq_refl) as Hr11. destruct (Q4 ltac:(lia)) as (Hc2 & Hr2).
  destruct (Q6 ltac:(lia)) as (n & j & HPS & Hsite & Hpx).
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog (k + b2n hv)).
  { assert (E1 : RiscvMachine.getLog m = logOf s') by (rewrite Hs'; reflexivity).
    rewrite E1, Hlog, Hl0. unfold phase_log. rewrite Hpc0, reg_eqb_refl32, Hr11.
    destruct hv; cbn [hvreg b2n].
    - replace (k + 1)%nat with (S k) by lia. reflexivity.
    - rewrite Nat.add_0_r. unfold cons_out. rewrite reg_eqb_refl32. reflexivity. }
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  destruct (V5 Hpc0) as (-> & (H17 & _) & _).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_yield E 1 (eq_trans E17 H17)) in Hag.
  destruct (agree_yield ctxs' E qs' qs 1 Hag) as (Hq0' & Hq1' & Hloc).
  subst s'.
  refine (mk_goodI (k + b2n hv) curp' ctxs' qs' R' m mc h2 py 0x3078 false rp rv q0n q1n HD' Hpm Hhi Hnp HCI
            (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _).
  - rewrite Hcur'. exact (Rch_CH py hv rp rv q0n q1n HR).
  - assert (Hn78 : (0x3078 = 0x3068 -> False)%Z) by (intro E0; lia).
    refine (QI_c2 (k + b2n hv) curp' ctxs' qs' m py 0x3078 false rp rv q0n q1n Hcur' _ _ _ (fun E0 => False_ind _ (Hn78 E0)) _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. exact (al_pp rp HP3).
    + intros Hrp. rewrite R11, Hcur', <- rvreg_shift.
      exact (eq_trans (Hloc 2%nat ltac:(lia)) (eq_trans (HEo 2%nat 11%nat ltac:(lia) ltac:(lia)) (Hr2 Hrp))).
    + rewrite H32, HE32. try reflexivity.
    + exists n, j. refine (conj (PCtxW_same ctxs ctxs' n j Hsame HPS) (conj Hsite _)).
      rewrite <- pidx_shift. exact Hpx.
    + rewrite Hq0', Q7. exact (q0cont_shift k hv q1n rv q0n).
    + rewrite Hq1', Q8. exact (q1w_shift k hv q1n).
Qed.

(** * Relais qui reçoit (0x1C00, 0x1C24, ou 0x1C10 sans message) : le producteur reprend à son pc sauvé *)
Lemma case_QRR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp rv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 2%nat -> Rch 2%nat py cp hv rp rv q0n q1n -> (rp <> 0x1C10 \/ rv = false) ->
  QIfld k curp ctxs qs m0 py cp hv rp rv q0n q1n ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR Hn HQ HTV Hlog HNW.
  destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & Hrvf & _).
  assert (Hrv : rv = false) by (destruct Hn as [Hn | Hn]; [exact (Hrvf Hn) | exact Hn]). subst rv.
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q2 ltac:(lia)) as (Hc1 & Hr1). destruct (Q3 Hc) as (Hpc0 & Hr11).
  destruct (Q6 ltac:(lia)) as (n & j & HPS & Hsite & Hpx).
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  assert (Hp1 : pcE = 0x1C0C /\ RelRecvRp r).
  { destruct HP3 as [E0 | [E0 | E0] ].
    - exact (V6 (or_introl (eq_trans Hpc0 (f_equal pcZ E0)))).
    - assert (Hrb : Utility.reg_eqb (getReg (RiscvMachine.getRegs m0) 11) (ZToReg (-1)) = true)
        by (rewrite (Hr11 E0); exact (reg_eqb_refl32 _)).
      exact (proj1 (V7 (eq_trans Hpc0 (f_equal pcZ E0))) Hrb).
    - exact (V6 (or_intror (eq_trans Hpc0 (f_equal pcZ E0)))). }
  destruct Hp1 as (-> & H17 & H10 & H11).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_recv_r E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  assert (Hnew : q0of qs' = [] /\ q1of qs' = q1of qs /\ ctxw ctxs' 2 11 = rvreg k hv q1n (Nat.ltb 0 q0n) /\
      (forall q, (q < 3)%nat -> q <> 2%nat -> ctxw ctxs' q 11 = ctxw E q 11)).
  { destruct Hq0n as [Hz | Hz]; subst q0n.
    - destruct (agree_recv_r_empty ctxs' E qs' qs Hag Q7) as (A & B & C). refine (conj A (conj B (conj _ _))).
      + exact (eq_trans (C 2%nat ltac:(lia)) (eq_trans E11 H11)).
      + intros q Hq Hne. exact (C q Hq).
    - assert (Hq0v : q0of qs = [msgw (ic (k + (b2n hv + q1n)))]).
      { rewrite Q7. cbv [q0cont]. replace (b2n false) with 0%nat by reflexivity. rewrite Nat.add_0_r. reflexivity. }
      destruct (agree_recv_r ctxs' E qs' qs _ Hag Hq0v) as (A & B & C & D). exact (conj A (conj B (conj C D))). }
  destruct Hnew as (Hq0' & Hq1' & H11' & Hl).
  pose proof (PCtxW_same ctxs ctxs' n j Hsame HPS) as HP'.
  rewrite Hcur' in Hpc, Hregs.
  destruct (resume_prod ctxs ctxs' n j (RiscvMachine.getRegs m) (RiscvMachine.getPc m) Hsame HPS Hpc Hregs) as (Hpcn & Hok & Hrw).
  pose proof (PCtxW_range ctxs n j HPS) as (Hnr & _).
  subst s'.
  refine (mk_goodI k curp' ctxs' qs' R' m mc h2 py cp hv 0x1C10 (Nat.ltb 0 q0n) 0%nat q1n HD' Hpm Hhi Hnp HCI _
            (fun H => False_ind _ (H Hcur')) Hlg _ _).
  - rewrite Hpcn. exact (resume_pmp ctxs' curp' qs' R' m mc h2 n HD' Hcur' HCI (proj1 HP') ltac:(lia)).
  - rewrite Hcur'. exact (Rch_RR py cp hv rp false q0n q1n HR Hn).
  - refine (QI_c0 k curp' ctxs' qs' m py cp hv 0x1C10 (Nat.ltb 0 q0n) 0%nat q1n Hcur' _ _ _ _ _ _ _).
    + exists n, j. refine (conj Hpcn (conj Hok (conj Hrw (conj Hsite _)))).
      rewrite <- (pidx_RR k hv q1n q0n ltac:(destruct Hq0n; lia)). exact Hpx.
    + cold Hkeep HEo 1%nat 32%nat Hc1.
    + intros Hcp. exact (eq_trans (Hl 1%nat ltac:(lia) ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + rewrite H32, HE32. try reflexivity.
    + intros _. exact H11'.
    + rewrite Hq0'. reflexivity.
    + rewrite Hq1'. exact Q8.
Qed.

(** * Relais à 0x1C10 avec un message : il l'envoie sur la file 1 (vide) ; le producteur reprend *)
Lemma case_QRS k curp ctxs qs R m0 mc0 h0 t s' py cp hv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 2%nat -> Rch 2%nat py cp hv 0x1C10 true q0n q1n ->
  QIfld k curp ctxs qs m0 py cp hv 0x1C10 true q0n q1n ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR HQ HTV Hlog HNW.
  pose proof (Rch_send py cp hv q0n q1n HR) as Hq1z. subst q1n.
  destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & _ & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q2 ltac:(lia)) as (Hc1 & Hr1). destruct (Q3 Hc) as (Hpc0 & Hr11'). pose proof (Hr11' eq_refl) as Hr11.
  destruct (Q6 ltac:(lia)) as (n & j & HPS & Hsite & Hpx).
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  assert (Hne : Utility.reg_eqb (getReg (RiscvMachine.getRegs m0) 11) (ZToReg (-1)) = false)
    by (rewrite Hr11; apply msgw_ne_mod).
  destruct (V7 Hpc0) as (_ & Hf). destruct (Hf Hne) as (-> & H17 & H10 & H11).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_send_r E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  destruct (agree_send_r ctxs' E qs' qs Hag Q8) as (Hq1' & Hq0' & Hl).
  pose proof (PCtxW_same ctxs ctxs' n j Hsame HPS) as HP'.
  rewrite Hcur' in Hpc, Hregs.
  destruct (resume_prod ctxs ctxs' n j (RiscvMachine.getRegs m) (RiscvMachine.getPc m) Hsame HPS Hpc Hregs) as (Hpcn & Hok & Hrw).
  pose proof (PCtxW_range ctxs n j HPS) as (Hnr & _).
  subst s'.
  assert (Hn24 : (0x1C24 = 0x1C10 -> False)%Z) by (intro E0; lia).
  refine (mk_goodI k curp' ctxs' qs' R' m mc h2 py cp hv 0x1C24 false q0n 1%nat HD' Hpm Hhi Hnp HCI _
            (fun H => False_ind _ (H Hcur')) Hlg _ _).
  - rewrite Hpcn. exact (resume_pmp ctxs' curp' qs' R' m mc h2 n HD' Hcur' HCI (proj1 HP') ltac:(lia)).
  - rewrite Hcur'. exact (Rch_RS py cp hv q0n 0%nat HR).
  - refine (QI_c0 k curp' ctxs' qs' m py cp hv 0x1C24 false q0n 1%nat Hcur' _ _ _ _ (fun E0 => False_ind _ (Hn24 E0)) _ _).
    + exists n, j. refine (conj Hpcn (conj Hok (conj Hrw (conj Hsite _)))).
      rewrite <- pidx_RS. exact Hpx.
    + cold Hkeep HEo 1%nat 32%nat Hc1.
    + intros Hcp. exact (eq_trans (Hl 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + rewrite H32, HE32. try reflexivity.
    + rewrite Hq0', Q7. exact (q0cont_RS k hv q0n).
    + rewrite Hq1'. cbv [q1w]. f_equal. refine (eq_trans E11 (eq_trans H11 (eq_trans Hr11 _))).
      cbv [rvreg]. rewrite Nat.add_0_r. reflexivity.
Qed.

(** * Producteur qui cède la main en 0x2094 *)
Lemma case_QPY k curp ctxs qs R m0 mc0 h0 t s' n j cp hv rp rv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 0%nat -> Rch 0%nat true cp hv rp rv q0n q1n ->
  QIfld k curp ctxs qs m0 true cp hv rp rv q0n q1n -> psite n = 0x2094 -> px8 n j = ic (pidx k hv q1n rv q0n) -> 0 <= j <= 19 ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR HQ Hps Hpx Hjr (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & Hq1n & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q2 ltac:(lia)) as (Hc1 & Hr1). destruct (Q4 ltac:(lia)) as (Hc2 & Hr2).
  destruct (nextwi_digestW (PW n j) curp ctxs qs R m0 mc0 h0 t s' HD
    (ex_intro _ mu (ex_intro _ mcu (ex_intro _ (psite n) (conj HTS (conj Hpcu HPW))))) HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  destruct HV as (HVp & HV8 & HVs & HVy). subst pcE.
  destruct (HVy Hps) as (H17 & _).
  pose proof HV8 as HY. rewrite (px8_of_psite n j Hps) in HY.
  rewrite Hps in HE32.
  pre_case HEs Hregs.
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_yield E 0 (eq_trans E17 H17)) in Hag.
  destruct (agree_yield ctxs' E qs' qs 0 Hag) as (Hq0' & Hq1' & Hloc).
  pose proof (saved_slot0 E ctxs' r Hkeep (Hloc 0%nat ltac:(lia)) HEs) as Hs0.
  assert (H32' : ctxw ctxs' 0 32 = pcZ 0x2098) by (rewrite H32, HE32; try reflexivity).
  assert (HR1 : getReg r 1 = pcZ 0x206c).
  { pose proof (proj1 (HCA Hc) 0%nat ltac:(rewrite img_npn; lia)) as HU.
    change (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) with (ctxw ctxs' 0 32) in HU.
    rewrite H32' in HU. pose proof (ust_2098 _ _ HU) as HRA.
    exact (eq_trans (eq_sym (Hs0 1 In_sr1)) HRA). }
  subst s'.
  refine (mk_goodI k curp' ctxs' qs' R' m mc h2 false cp hv rp rv q0n q1n HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _).
  - rewrite Hcur'. exact (Rch_P true cp hv rp rv q0n q1n HR).
  - refine (QI_c1 k curp' ctxs' qs' m false cp hv rp rv q0n q1n Hcur' _ _ _ _ _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. exact (al_cp cp Hcp3).
    + intros Hcp. rewrite R11, Hcur'. exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. try reflexivity.
    + intros Hrp. exact (eq_trans (Hloc 2%nat ltac:(lia)) (eq_trans (HEo 2%nat 11%nat ltac:(lia) ltac:(lia)) (Hr2 Hrp))).
    + exists 0x2098, j.
      refine (conj (pctxw_saved 0x2098 j ctxs' r H32' Hs0 (pok_2098 _ _ Hjr HY) (prodregsw_2098 r j HR1)) (conj psite_2098 _)).
      exact (eq_trans (px8_2098 j) (eq_trans (eq_sym (px8_of_psite n j Hps)) Hpx)).
    + rewrite Hq0'. exact Q7.
    + rewrite Hq1'. exact Q8.
Qed.

(** * Producteur qui envoie en 0x2074 (file 0 vide) *)
Lemma case_QPS k curp ctxs qs R m0 mc0 h0 t s' n j cp hv rp rv q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 0%nat -> Rch 0%nat false cp hv rp rv 0%nat q1n ->
  QIfld k curp ctxs qs m0 false cp hv rp rv 0%nat q1n -> psite n = 0x2074 -> px8 n j = ic (pidx k hv q1n rv 0%nat) ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR HQ Hps Hpx (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & Hq1n & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q2 ltac:(lia)) as (Hc1 & Hr1). destruct (Q4 ltac:(lia)) as (Hc2 & Hr2).
  destruct (nextwi_digestW (PW n j) curp ctxs qs R m0 mc0 h0 t s' HD
    (ex_intro _ mu (ex_intro _ mcu (ex_intro _ (psite n) (conj HTS (conj Hpcu HPW))))) HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  destruct HV as (HVp & HV8 & HVs & HVy). subst pcE.
  destruct (HVs Hps) as ((H17 & _) & HSV).
  pose proof HV8 as HY. rewrite Hpx in HY.
  rewrite Hpx in HSV. unfold SendV in HSV. destruct HSV as (H8 & H10 & H11).
  rewrite Hps in HE32.
  pre_case HEs Hregs.
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_send E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  destruct (agree_send ctxs' E qs' qs Hag Q7) as (Hq0' & Hq1' & Hloc).
  pose proof (saved_slot0 E ctxs' r Hkeep (Hloc 0%nat ltac:(lia)) HEs) as Hs0.
  assert (H32' : ctxw ctxs' 0 32 = pcZ 0x2078) by (rewrite H32, HE32; try reflexivity).
  assert (HR1 : getReg r 1 = pcZ 0x2048).
  { pose proof (proj1 (HCA Hc) 0%nat ltac:(rewrite img_npn; lia)) as HU.
    change (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) with (ctxw ctxs' 0 32) in HU.
    rewrite H32' in HU. pose proof (ust_2078 _ _ HU) as HRA.
    exact (eq_trans (eq_sym (Hs0 1 In_sr1)) HRA). }
  subst s'.
  refine (mk_goodI k curp' ctxs' qs' R' m mc h2 true cp hv rp rv 1%nat q1n HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _).
  - rewrite Hcur'. exact (Rch_P false cp hv rp rv 0%nat q1n HR).
  - refine (QI_c1 k curp' ctxs' qs' m true cp hv rp rv 1%nat q1n Hcur' _ _ _ _ _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. exact (al_cp cp Hcp3).
    + intros Hcp. rewrite R11, Hcur'. exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. try reflexivity.
    + intros Hrp. exact (eq_trans (Hloc 2%nat ltac:(lia)) (eq_trans (HEo 2%nat 11%nat ltac:(lia) ltac:(lia)) (Hr2 Hrp))).
    + exists 0x2078, (ic (pidx k hv q1n rv 0%nat)).
      refine (conj (pctxw_saved 0x2078 _ ctxs' r H32' Hs0 (pok_2078 _ _ (ic_rng _) HY) (prodregsw_2078 r _ HR1)) (conj psite_2078 _)).
      rewrite px8_2078, nextz_mod. apply ic_cong. cbv [pidx]; lia.
    + rewrite Hq0'. cbv [q0cont]. f_equal. refine (eq_trans E11 (eq_trans H11 _)). apply msgw_ic_cong. cbv [pidx]; lia.
    + rewrite Hq1'. exact Q8.
Qed.

Print Assumptions case_QR.
Print Assumptions case_QH.
Print Assumptions case_QRR.
Print Assumptions case_QRS.
Print Assumptions case_QPY.
Print Assumptions case_QPS.
