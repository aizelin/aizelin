(** * (b2-iv) : variantes de [goodIBnL_preIF] / [goodIBL_res_preI] portant [QInfoI] (c2, point (4)).
    Premiere partie : unicite des temoins de [Dyn] (curp, ctxs, qs) a partir de la memoire. *)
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

Local Open Scope sep_scope.
Local Notation memT := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

Section Uniq.
  Context {T : Type}.

  Lemma array_det (E : word -> T -> memT -> Prop) (sz : word) (Pr : T -> Prop)
    (Hdet : forall a x y R1 R2 m, Pr x -> Pr y -> (E a x * R1)%sep m -> (E a y * R2)%sep m -> x = y) :
    forall xs ys a R1 R2 m, length xs = length ys -> Forall Pr xs -> Forall Pr ys ->
      (array E sz a xs * R1)%sep m -> (array E sz a ys * R2)%sep m -> xs = ys.
  Proof.
    intros xs. induction xs as [|x xs IH]; intros [|y ys] a R1 R2 m Hl Hx Hy H1 H2; try discriminate; [reflexivity|].
    cbn [length] in Hl. injection Hl as Hl.
    inversion Hx as [|? ? HPx Hx']; subst. inversion Hy as [|? ? HPy Hy']; subst.
    assert (H1' : (E a x * (array E sz (Zmod.add a sz) xs * R1))%sep m).
    { seprewrite_in (array_cons E sz) H1. ecancel_assumption. }
    assert (H2' : (E a y * (array E sz (Zmod.add a sz) ys * R2))%sep m).
    { seprewrite_in (array_cons E sz) H2. ecancel_assumption. }
    pose proof (Hdet a x y _ _ m HPx HPy H1' H2') as ->.
    f_equal. refine (IH ys (Zmod.add a sz) (E a y * R1) (E a y * R2) m Hl Hx' Hy' _ _).
    - seprewrite_in (array_cons E sz) H1. ecancel_assumption.
    - seprewrite_in (array_cons E sz) H2. ecancel_assumption.
  Qed.
End Uniq.

Lemma scalar32_det a (x y : word) R1 R2 (m : memT) :
  (Scalars.scalar32 a x * R1)%sep m -> (Scalars.scalar32 a y * R2)%sep m -> x = y.
Proof.
  intros H1 H2.
  pose proof (Scalars.load_four_of_sep_32bit eq_refl _ _ _ _ H1) as L1.
  pose proof (Scalars.load_four_of_sep_32bit eq_refl _ _ _ _ H2) as L2.
  rewrite L1 in L2. injection L2 as E. exact E.
Qed.

Lemma ctxs_det (xs ys : list word) a R1 R2 (m : memT) :
  length xs = length ys ->
  (array Scalars.scalar32 (bits.of_Z 32 4) a xs * R1)%sep m -> (array Scalars.scalar32 (bits.of_Z 32 4) a ys * R2)%sep m -> xs = ys.
Proof.
  intros Hl H1 H2.
  refine (array_det (fun a x => Scalars.scalar32 a x) _ (fun _ => True) _ xs ys a R1 R2 m Hl _ _ H1 H2).
  - intros a0 x y R1' R2' m' _ _ H1' H2'. exact (scalar32_det _ _ _ _ _ _ H1' H2').
  - apply Forall_forall; intros; exact I.
  - apply Forall_forall; intros; exact I.
Qed.

Lemma queue_det q (u1 f1 u2 f2 : list word) R1 R2 (m : memT) :
  (length u1 + length f1 = length u2 + length f2)%nat ->
  Z.of_nat (length u1) < 4294967296 -> Z.of_nat (length u2) < 4294967296 ->
  (queue q u1 f1 * R1)%sep m -> (queue q u2 f2 * R2)%sep m -> u1 = u2 /\ f1 = f2.
Proof.
  intros Hs Hb1 Hb2 H1 H2. unfold queue in H1, H2.
  assert (Hc : bits.of_Z 32 (Z.of_nat (length u1)) = bits.of_Z 32 (Z.of_nat (length u2))).
  { refine (scalar32_det q (bits.of_Z 32 (Z.of_nat (length u1))) (bits.of_Z 32 (Z.of_nat (length u2))) (array Scalars.scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 4)) u1 *
                              (array Scalars.scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length u1)))) f1 * R1))%sep
                             (array Scalars.scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 4)) u2 *
                              (array Scalars.scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length u2)))) f2 * R2))%sep m _ _).
    - ecancel_assumption.
    - ecancel_assumption. }
  assert (Hl : length u1 = length u2).
  { pose proof (f_equal Zmod.unsigned Hc) as E. rewrite !bits.unsigned_of_Z in E.
    assert (M1 : Z.of_nat (length u1) mod 2 ^ 32 = Z.of_nat (length u1)) by (apply Z.mod_small; change (2 ^ 32) with 4294967296; split; [apply Nat2Z.is_nonneg | exact Hb1]).
    assert (M2 : Z.of_nat (length u2) mod 2 ^ 32 = Z.of_nat (length u2)) by (apply Z.mod_small; change (2 ^ 32) with 4294967296; split; [apply Nat2Z.is_nonneg | exact Hb2]).
    rewrite M1, M2 in E. lia. }
  assert (Hu : u1 = u2).
  { refine (ctxs_det u1 u2 (Zmod.add q (bits.of_Z 32 4)) (Scalars.scalar32 q (bits.of_Z 32 (Z.of_nat (length u1))) * array Scalars.scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length u1)))) f1 * R1)%sep
              (Scalars.scalar32 q (bits.of_Z 32 (Z.of_nat (length u2))) * array Scalars.scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length u2)))) f2 * R2)%sep m Hl _ _).
    - ecancel_assumption.
    - ecancel_assumption. }
  subst u2. refine (conj eq_refl _).
  refine (ctxs_det f1 f2 (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length u1)))) (Scalars.scalar32 q (bits.of_Z 32 (Z.of_nat (length u1))) * array Scalars.scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 4)) u1 * R1)%sep
              (Scalars.scalar32 q (bits.of_Z 32 (Z.of_nat (length u1))) * array Scalars.scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 4)) u1 * R2)%sep m _ _ _).
  - lia.
  - ecancel_assumption.
  - ecancel_assumption.
Qed.

Lemma qs_det (cap : nat) (xs ys : list (list word * list word)) a R1 R2 (m : memT) :
  Z.of_nat cap < 4294967296 -> length xs = length ys ->
  (forall uf, In uf xs -> (length (fst uf) + length (snd uf) = cap)%nat) ->
  (forall uf, In uf ys -> (length (fst uf) + length (snd uf) = cap)%nat) ->
  (array q_el (bits.of_Z 32 (4 * (Z.of_nat cap + 1))) a xs * R1)%sep m ->
  (array q_el (bits.of_Z 32 (4 * (Z.of_nat cap + 1))) a ys * R2)%sep m -> xs = ys.
Proof.
  intros Hcap Hl Hx Hy H1 H2.
  refine (array_det q_el _ (fun uf => (length (fst uf) + length (snd uf) = cap)%nat) _ xs ys a R1 R2 m Hl _ _ H1 H2).
  - intros a0 x y R1' R2' m' Px Py H1' H2'.
    unfold q_el in H1', H2'.
    destruct (queue_det a0 (fst x) (snd x) (fst y) (snd y) R1' R2' m' ltac:(lia) ltac:(lia) ltac:(lia) H1' H2') as (E1 & E2).
    destruct x, y; cbn in *; congruence.
  - apply Forall_forall; exact Hx.
  - apply Forall_forall; exact Hy.
Qed.

Lemma Fk_parts pf slo shi args entry ie it Rd cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn (R : memT -> Prop) (m : memT) :
  (Fk pf slo shi args entry ie it Rd cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn * R)%sep m ->
  (exists R1, (Scalars.scalar32 cur curp * R1)%sep m) /\
  (exists R2, (array Scalars.scalar32 (bits.of_Z 32 4) cbase ctxs * R2)%sep m) /\
  (exists R3, (array q_el (bits.of_Z 32 (4 * (Z.of_nat capn + 1))) qbase qs * R3)%sep m).
Proof.
  intros H. unfold Fk, Bker, KArrs in H.
  refine (conj _ (conj _ _)); eexists; ecancel_assumption.
Qed.

Lemma Dyn_wit_uniq curp1 ctxs1 qs1 R1 curp2 ctxs2 qs2 R2 m mc h mc' h' :
  Dyn imgP curp1 ctxs1 qs1 R1 m mc h -> Dyn imgP curp2 ctxs2 qs2 R2 m mc' h' ->
  curp1 = curp2 /\ ctxs1 = ctxs2 /\ qs1 = qs2.
Proof.
  intros D1 D2. cbv [Dyn imgP] in D1, D2.
  destruct D1 as (Hl1 & Hl1q & _ & Hq1 & _ & _ & _ & _ & HF1 & _).
  destruct D2 as (Hl2 & Hl2q & _ & Hq2 & _ & _ & _ & _ & HF2 & _).
  destruct (Fk_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF1) as ((Ra & Ha) & (Rb & Hb) & (Rc & Hc)).
  destruct (Fk_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HF2) as ((Ra' & Ha') & (Rb' & Hb') & (Rc' & Hc')).
  refine (conj (scalar32_det _ _ _ _ _ _ Ha Ha') (conj _ _)).
  - exact (ctxs_det _ _ _ _ _ _ (eq_trans Hl1 (eq_sym Hl2)) Hb Hb').
  - refine (qs_det 4%nat qs1 qs2 _ _ _ _ _ _ Hq1 Hq2 Hc Hc').
    + change (Z.of_nat 4 < 4294967296). lia.
    + exact (eq_trans Hl1q (eq_sym Hl2q)).
Qed.


Print Assumptions Dyn_wit_uniq.

Section P0.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).

  (** Le processus interrompu [p0] (dont la configuration PMP est [cfgP0]) est le producteur, quand le processus courant
      n'est pas [p0] : le contexte sauvé de [p0] est au pc du producteur, ce que seul le processus 0 a. *)
  Lemma p0_zero_n k curp ctxs qs m0 p0 hu :
    AutoQI k curp ctxs qs m0 -> (p0 < 3)%nat -> W2N curp <> p0 -> h_pmpcfg0 hu = cfgP0 ->
    PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0)))) hu ->
    PcCfg (nth (36 * p0) ctxs (bits.of_Z 32 0)) (nth (36 * p0 + 32) ctxs (bits.of_Z 32 0)) -> p0 = 0%nat.
  Proof.
    intros (py & cp & hv & rp & rv & q0n & q1n & HR & HQ) Hp0 Hne Hf (Hcfg & _) Hpc.
    rewrite Hf in Hcfg.
    destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & Hq0n & Hq1n & Hcp3 & HP3 & _).
    destruct HQ as (_ & Q2 & _ & Q4 & _).
    unfold cfg_of_snip in Hcfg.
    unfold PcCfg, SnipPc in Hpc.
    assert (Hz : Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0)) = 0x60).
    { destruct (Z.eqb_spec (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0))) 0x60) as [E | E]; [exact E|].
      exfalso. destruct (Z.eqb_spec (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0))) 0x7C0) as [E2 | E2];
        vm_compute in Hcfg; discriminate. }
    rewrite Hz in Hpc. destruct Hpc as (H1 & H2 & H3).
    destruct p0 as [ | [ | [ | p0 ] ] ]; [reflexivity | | | exfalso; lia].
    - exfalso. pose proof (proj1 (Q2 Hne)) as E. unfold ctxw in E. cbn [Nat.mul Nat.add] in E, H1, H2, H3.
      rewrite E in H1, H2, H3. unfold pcZ in H1, H2, H3.
      destruct Hcp3 as [E3 | [E3 | E3] ]; rewrite E3 in H1, H2, H3; rewrite unsigned_ZToReg32 in H1, H2, H3 by lia; lia.
    - exfalso. pose proof (proj1 (Q4 Hne)) as E. unfold ctxw in E. cbn [Nat.mul Nat.add] in E, H1, H2, H3.
      rewrite E in H1, H2, H3. unfold pcZ in H1, H2, H3.
      destruct HP3 as [E3 | [E3 | E3] ]; rewrite E3 in H1, H2, H3; rewrite unsigned_ZToReg32 in H1, H2, H3 by lia; lia.
  Qed.
End P0.

Lemma cons_next k curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> (W2N curp <> 0)%nat -> AutoQI k curp ctxs qs m0 -> RiscvMachine.getLog m0 = outlog k ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s' \/ GoodOQIbase (S k) s'.
Proof.
  intros HD Hne HA Hlog HQt Hl HN.
  assert (Hnot3 : forall pc, pc <> pcZ 0x3068 -> Utility.reg_eqb pc (pcZ 0x3068) = false).
  { intros pc Hne'. cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN].
    destruct (Zmod.eqb pc (pcZ 0x3068)) eqn:E; [|reflexivity].
    exfalso. apply Hne'. exact (proj1 (Zmod.eqb_eq _ _) E). }
  assert (Hl0 : forall pc0 : word, pc0 <> pcZ 0x3068 -> RiscvMachine.getPc m0 = pc0 -> logOf s' = outlog k).
  { intros pc0 Hne' Hpc. rewrite Hl, Hlog, Hpc. unfold phase_log. rewrite (Hnot3 _ Hne'). reflexivity. }
  destruct HA as (py & cp & hv & rp & rv & q0n & q1n & HR & HQ).
  destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & Hrvf & Hq0z).
  pose proof HQ as HQ0.
  destruct HQ0 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  assert (Hcur3 : (W2N curp = 1%nat \/ W2N curp = 2%nat)%nat) by lia.
  destruct Hcur3 as [Hc | Hc].
  - rewrite Hc in HR.
    destruct (Z.eq_dec cp 0x3068) as [Hcp | Hcp].
    + subst cp.
      pose proof (case_QH k curp ctxs qs R m0 mc0 h0 t s' py hv rp rv q0n q1n HD Hc HR HQ Hlog HQt Hl HN) as Hg.
      destruct hv; cbn [b2n] in Hg.
      * right. replace (k + 1)%nat with (S k) in Hg by lia. exact Hg.
      * left. rewrite Nat.add_0_r in Hg. exact Hg.
    + destruct (Q1 Hc) as (Hpc0 & _).
      assert (Hnot : RiscvMachine.getPc m0 <> pcZ 0x3068).
      { rewrite Hpc0. apply pcZ_neq; destruct Hcp3 as [E | [E | E] ]; lia. }
      left. refine (case_QR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp rv q0n q1n HD Hc HR Hcp HQ HQt _ HN).
      refine (Hl0 _ _ eq_refl). exact Hnot.
  - rewrite Hc in HR.
    destruct (Q3 Hc) as (Hpc0 & _).
    assert (Hnot : RiscvMachine.getPc m0 <> pcZ 0x3068).
    { rewrite Hpc0. apply pcZ_neq; destruct HP3 as [E | [E | E] ]; lia. }
    destruct (Z.eq_dec rp 0x1C10) as [Hrp | Hrp]; [ destruct rv eqn:Hrv | ].
    + subst rp. left. refine (case_QRS k curp ctxs qs R m0 mc0 h0 t s' py cp hv q0n q1n HD Hc HR HQ HQt _ HN).
      refine (Hl0 _ _ eq_refl). exact Hnot.
    + left. refine (case_QRR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp false q0n q1n HD Hc HR (or_intror eq_refl) HQ HQt _ HN).
      refine (Hl0 _ _ eq_refl). exact Hnot.
    + left. refine (case_QRR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp rv q0n q1n HD Hc HR (or_introl Hrp) HQ HQt _ HN).
      refine (Hl0 _ _ eq_refl). exact Hnot.
Qed.


Lemma snip_P0 a : cfg_of_snip a = cfgP0 -> a = 0x60.
Proof.
  intros Hc. unfold cfg_of_snip in Hc.
  destruct (Z.eqb_spec a 0x60) as [E | E]; [exact E|].
  destruct (Z.eqb_spec a 0x7C0) as [E2 | E2]; vm_compute in Hc; discriminate.
Qed.

Lemma pccfg_P0 pc : SnipPc pc 0x60 -> 0x2000 <= pc < 0x3000.
Proof.
  intros (H1 & H2 & H3). split.
  - destruct (Z_lt_ge_dec pc 0x2000) as [H | H]; [|lia].
    pose proof (H1 H) as E. vm_compute in E. discriminate.
  - destruct (Z_lt_ge_dec pc 0x3000) as [H | H]; [exact H|].
    pose proof (H3 (Z.ge_le _ _ H)) as E. vm_compute in E. discriminate.
Qed.

Lemma land4_ge x : 0 <= x -> x - 3 <= Z.land x (-4) <= x.
Proof.
  intros H.
  assert (E : Z.land x (-4) = Z.shiftl (Z.shiftr x 2) 2).
  { rewrite <- (Z.ldiff_ones_r x 2) by lia. rewrite Z.ldiff_land. reflexivity. }
  rewrite E. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 2) with 4. lia.
Qed.

Lemma prod_next k curp ctxs qs R m0 mc0 h0 t s' n j py cp hv rp rv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 0%nat -> Rch 0%nat py cp hv rp rv q0n q1n ->
  QIfld k curp ctxs qs m0 py cp hv rp rv q0n q1n -> RiscvMachine.getLog m0 = outlog k ->
  RiscvMachine.getPc m0 = pcZ n -> ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j ->
  psite n = siteI py -> px8 n j = ic (pidx k hv q1n rv q0n) ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\ PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQIbase k s'.
Proof.
  intros HD Hc HR HQ Hlog Hpc HOK Hsite Hpx HQt Hl HN.
  destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
  assert (Hnotn : pcZ n <> pcZ 0x3068) by (apply pcZ_neq; lia).
  assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
  { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
  assert (Hl0 : logOf s' = outlog k).
  { rewrite Hl, Hlog. unfold phase_log. rewrite Hnot. reflexivity. }
  destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & Hrvf & Hq0z).
  destruct py.
  - assert (Hps : psite n = 0x2094) by exact Hsite.
    exact (case_QPY k curp ctxs qs R m0 mc0 h0 t s' n j cp hv rp rv q0n q1n HD Hc HR HQ Hps Hpx Hjr HQt Hl0 HN).
  - assert (Hps : psite n = 0x2074) by exact Hsite.
    pose proof (Hq0z eq_refl eq_refl) as Hqn0. subst q0n.
    exact (case_QPS k curp ctxs qs R m0 mc0 h0 t s' n j cp hv rp rv q1n HD Hc HR HQ Hps Hpx HQt Hl0 HN).
Qed.

Section StepQL.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** Variante de [goodIBnL_preIF] portant [QInfoI] : le processus courant n'est pas le producteur interrompu. *)
  Theorem goodIBnL_preQIF (cs : CS) k : forall s, GoodIBnLF imgP cs s -> QInfoI k s -> Unch img_mem xs_img2 s -> IrqOffI s ->
    runsTo XSI s (PreM (fun s' => (((GoodIBnLF imgP cs s' \/ GoodIBrLF imgP cs s') /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  (QInfoI k s' \/ QInfoI (S k) s'))).
  Proof.
    intros s Hg HQI HU HO.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hne & Hust & Hpcc & Habs & Hf).
    destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & Hp0 & Hctx & Hcfg & Hpend & HCKb & Hmeie).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    assert (Hp03 : (p0 < 3)%nat) by (rewrite img_npn in Hp0; exact Hp0).
    pose proof Hpend as Hpend0.
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    assert (Hp00 : p0 = 0%nat).
    { refine (p0_zero_n k curp ctxs qs m0 p0 hu HA Hp03 Hne Hf Hpmpu _).
      exact (proj2 Hctx p0 Hp0). }
    subst p0.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                  TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
    { refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (Hne0 : (W2N curp <> 0)%nat) by exact Hne.
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
    - intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      refine (conj (conj (conj (goodIBnL_after_cycleF cs 0%nat curp ctxs qs R m0 mc0 h0 t t' u cs0 hu HS2 HD Hhi Hp0 Hcfg Hpend0 Hne HCKb Hmeie (proj1 (proj2 HPt)) HC HCKN HX2 Hf Habs)
                  (conj HUt' Hoff)) (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)))
                  _).
      pose proof (cons_next k curp ctxs qs R m0 mc0 h0 t t' HD Hne0 HA Hlog (proj2 (proj2 HPt)) Hl HNW) as [Hg | Hg].
      + left. exact (GoodOQIbase_QInfoI _ _ Hg).
      + right. exact (GoodOQIbase_QInfoI _ _ Hg).
    - intros u' b _ Hpc _ _ _ Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.

  #[local] Existing Instance Words32Naive.
  (** Variante de [goodIBL_res_preI] portant [QInfoI] : reprise du producteur interrompu. *)
  Theorem goodIBL_res_preQIF (cs : CS) k : forall s, GoodIBrLF imgP cs s -> QInfoI k s -> Unch img_mem xs_img2 s -> IrqOffI s ->
    runsTo XSI s (PreM (fun s' => ((Good2L imgP cs s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s') /\ PhaseIso imgP s s') /\
                                  (QInfoI k s' \/ QInfoI (S k) s'))).
  Proof.
    intros s Hg HQI HU HO.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & Hbody & Hcurp & Hres & Habs & Hf).
    destruct Hbody as (Hs & HD & Hpmp & Hhi & Hnpc & Hp0 & Hctx & Hcfg & Hpend & HCKb & Hmeie).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    destruct Hpend as (Hu & Hcsu & HUTu & Hsm & Hpcu & Hregu & Hnpcu & Hxa & HM & Hpmpu & Hx2u).
    destruct Hres as (_ & Herase & Hrg & Hpcr & Hnpcr).
    cbn [mpbase getMachine] in Hpcr.
    destruct Hpmpu as (Hcu & _).
    assert (Hc0 : h_pmpcfg0 h0 = cfgP0).
    { pose proof HD as HD0. cbv [Dyn imgP] in HD0.
      destruct HD0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Hcd & _)).
      rewrite Hcd, Hcurp, <- Hcu. exact Hf. }
    pose proof (snip_P0 _ (eq_trans (eq_sym Hcu) Hf)) as Hz.
    pose proof (proj2 Hctx p0 Hp0) as Hpc0. unfold PcCfg in Hpc0. rewrite Hz in Hpc0.
    pose proof (pccfg_P0 _ Hpc0) as Hxr.
    pose proof (Zmod.unsigned_range (nth (36 * p0 + 32) ctxs (bits.of_Z 32 0))) as Hxr2.
    change (2 ^ 32) with 4294967296 in Hxr2.
    pose proof (land4_ge (Zmod.unsigned (nth (36 * p0 + 32) ctxs (bits.of_Z 32 0))) ltac:(lia)) as Hland.
    assert (Hpcm : Zmod.unsigned (RiscvMachine.getPc m0) = Z.land (Zmod.unsigned (nth (36 * p0 + 32) ctxs (bits.of_Z 32 0))) (-4)).
    { rewrite <- Hpcr, Hpcu. apply unsigned_ZToReg32. lia. }
    destruct HA as (py & cp & hv & rp & rv & q0n & q1n & HR & HQ).
    destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & Hrvf & Hq0z).
    pose proof HQ as HQ0.
    destruct HQ0 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
    assert (Hc : W2N curp = 0%nat).
    { destruct (Nat.eq_dec (W2N curp) 0%nat) as [E | E]; [exact E|].
      exfalso.
      assert (Hcur12 : (W2N curp = 1%nat \/ W2N curp = 2%nat)%nat) by lia.
      destruct Hcur12 as [Hc1 | Hc2].
      - destruct (Q1 Hc1) as (Hpc1 & _). pose proof (eq_trans (f_equal Zmod.unsigned (eq_sym Hpc1)) Hpcm) as Hpcm'. clear Hpcm. rename Hpcm' into Hpcm. unfold pcZ in Hpcm.
        rewrite unsigned_ZToReg32 in Hpcm by (destruct Hcp3 as [E3 | [E3 | E3] ]; lia).
        destruct Hcp3 as [E3 | [E3 | E3] ]; lia.
      - pose proof (proj1 (Q3 Hc2)) as Hpc2. pose proof (eq_trans (f_equal Zmod.unsigned (eq_sym Hpc2)) Hpcm) as Hpcm'. clear Hpcm. rename Hpcm' into Hpcm. unfold pcZ in Hpcm.
        rewrite unsigned_ZToReg32 in Hpcm by (destruct HP3 as [E3 | [E3 | E3] ]; lia).
        destruct HP3 as [E3 | [E3 | E3] ]; lia. }
    assert (Hp00 : p0 = 0%nat) by lia.
    rewrite Hp00 in Hctx, Hp0, Hcurp.
    rewrite Hc in HR.
    destruct (Q5 Hc) as (n & j & Hpc & HOK & HRW & Hsite & Hpx).
    assert (Hpc2 : RiscvMachine.getPc m0 = pcZ n) by exact Hpc. clear Hpc. rename Hpc2 into Hpc.
    destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
    pose proof (ProdPcOK_al _ _ _ HOK) as Hnal.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
    { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
    assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                      (RiscvMachine.getLog m0) h0 s0).
    { refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
      rewrite Hnpc, Hpc. reflexivity. }
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                  TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
                                     PW n j (psite n) (RiscvMachine.getRegs mu)))).
    { unfold UT. eapply runsToNonDet.runsTo_weaken;
        [exact (user_ut_cpp_xw (RiscvMachine.getRegs m0) n j (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                  (RiscvMachine.getLog m0) h0 HE0 Hc0 HOK HRW s0 HUst)|].
      intros t (Ha1 & Ha2 & Ha3 & Ha4). refine (conj _ (conj Ha2 (pack_trap h0 n j _ t Ha1 Ha3 Ha4))).
      unfold phase_log. rewrite Hnot. exact Ha1. }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { unfold AlPc. cbn [mpbase getMachine s0]. rewrite Hpc. unfold pcZ.
      rewrite unsigned_ZToReg32 by lia.
      pose proof (Z.land_ones n 2 ltac:(lia)) as Hl. change (Z.ones 2) with 3 in Hl.
      change (2 ^ 2) with 4 in Hl. rewrite Hnal in Hl. lia. }
    refine (UT_XSI_TAUP _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              eq_refl eq_refl Hprot HU Hnn Hal HUT _ _ _).
    - intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      refine (conj (conj (conj (Good2L_of_CycPostI _ cs 0%nat curp ctxs qs _ _ ltac:(rewrite img_npn; lia) Hp0 Hcurp Habs HC)
                  (conj HUt' Hoff)) (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)))
                  _).
      left. exact (GoodOQIbase_QInfoI _ _ (prod_next k curp ctxs qs R m0 mc0 h0 t t' n j py cp hv rp rv q0n q1n HD Hc HR HQ Hlog Hpc HOK Hsite Hpx (proj2 (proj2 HPt)) Hl HNW)).
    - intros u' b _ Hpc' _ _ _ Ht. exfalso.
      destruct Hpc' as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u' _ Ht).
      destruct HO as (HO1 & HO2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) HO1) (eq_trans (f_equal r_msie Hcs) HO2)).
  Qed.
End StepQL.

Print Assumptions goodIBnL_preQIF.
Print Assumptions goodIBL_res_preQIF.
