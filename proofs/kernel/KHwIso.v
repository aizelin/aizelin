(** * C4 : l'isolation mémoire des processus, sur le processeur Kami.

    Version de [KHwL.hw_system_abs] où l'invariant porte aussi l'isolation mémoire de chaque phase.  [IsoNext P cs g] :
    toute exécution depuis [g] fait une phase utilisateur jusqu'à une trap, puis un cycle du noyau jusqu'à un bon
    état [s'] ([Good2L P cs]) qui ne diffère de [g] au-dessus de [pr_lo P] que dans la pile du processus de [g]
    ([KIsoMem.PhaseIso]).  [SysInvI s] : toute exécution depuis [s] atteint un tel bon état [g].  [sysinvI_step],
    [sysinvI_reset], [HInvI], [hinvI_step], [hinvI_reset] et [hw_system_iso] reprennent [KHwL]. *)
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
Require Import KHwInv KHwMem KHwIrq KHw KChain10.
Require Import KHwL KIsoMem.

Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Definition IsoNext (P : Params) (cs : CS) (g : MPrivMachine) : Prop :=
  UT g (fun t => t.(mpmode) = Machine /\ RT t (fun s' => Good2L P cs s' /\ PhaseIso P g s')).

Definition GoodI (g : MPrivMachine) : Prop := Good2L imgP cs_img g /\ IsoNext imgP cs_img g.

Lemma goodI_of g : Good2L imgP cs_img g -> GoodI g.
Proof. intros Hg. exact (conj Hg (good2L_iso_step Hled_img imgP (stat2_img E_pcode_ex) ksafeH_img cs_img g Hg)). Qed.

Definition SysInvI (s : MPrivMachine) : Prop := runsTo XS s GoodI.

Theorem sysinvI_step s : SysInvI s -> XS s SysInvI.
Proof.
  intros H. destruct H as [Hg | mid Hs Hmid].
  - destruct Hg as [Hg HU]. unfold IsoNext, UT in HU. destruct HU as [HP | mid Hs Hmid].
    + exfalso. destruct HP as [Hm _]. rewrite (Good2_user s (Good2L_Good2 _ _ s Hg)) in Hm. discriminate Hm.
    + destruct Hs as [_ Hsat]. unfold XS, sat_step.
      eapply sat_weaken; [ | | exact Hsat]; [ intros r s' Hm | intros s' Hm ];
        (refine (UT_XS s' _ _ (Hmid s' Hm) _); intros t (_ & Hrt);
         refine (RT_XS t _ _ Hrt _); intros u (Hu & _); exact (runsToDone _ _ _ (goodI_of u Hu))).
  - unfold XS, sat_step in *.
    eapply sat_weaken; [ | | exact Hs]; [ intros r s' Hm; exact (Hmid s' Hm) | intros s' Hm; exact (Hmid s' Hm) ].
Qed.

Theorem sysinvI_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> SysInvI s.
Proof.
  intros Hok Hregs s Hs.
  refine (RT_XS s _ _ (system_from_reset_L h regs Hok Hregs s Hs) _).
  intros t Ht. exact (runsToDone _ _ _ (goodI_of t Ht)).
Qed.
(** ** L'invariant matériel *)
Definition HInvI (s : MPrivMachine) : Prop :=
  exists s0, XLeM s0 s /\ SysInvI s0 /\ Unch img_mem xs_img2 s0 /\ IrqOff s0.

Lemma shadowI_step (s0 : MPrivMachine) :
  SysInvI s0 -> Unch img_mem xs_img2 s0 -> IrqOff s0 ->
  sat_step (run1 RV32IM : M unit) s0 (fun t => SysInvI t /\ Unch img_mem xs_img2 t /\ IrqOff t).
Proof.
  intros HS HU HI.
  pose proof (sysinvI_step s0 HS) as H1. unfold XS, sat_step in H1.
  pose proof (sat_unch (Hw := eq_refl) img_mem xs_img2 _ s0 _ _ HU H1) as H2.
  pose proof (run1_irq s0 _ (fetchok_of_unch s0 HU) H2) as H3.
  unfold sat_step in *. eapply sat_weaken; [ | | exact H3 ].
  - intros r t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2]. split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ] | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
  - intros t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2]. split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ] | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
Qed.

Theorem hinvI_step (s : MPrivMachine) : HInvI s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvI.
Proof.
  intros (s0 & Hl & HS & HU & HI) b.
  assert (H0 : sat_step_irq b (run1 RV32IM : M unit) s0 (fun t => SysInvI t /\ Unch img_mem xs_img2 t /\ IrqOff t)).
  { split; [ intros Ht; exfalso; exact (irq_off_not_taken b s0 HI Ht) | exact (shadowI_step s0 HS HU HI) ]. }
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.

Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

Theorem hinvI_reset : HInvI kreset.
Proof.
  exists s_shadow. split; [ | split; [ | split ] ].
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - refine (sysinvI_reset h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) regs_init_kami s_shadow _).
    split; [ exact (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) | ].
    eexists _, _. split; [ reflexivity | ].
    cbn [getMachine withXAddrs m_reset RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs RiscvMachine.getLog].
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj riscvMemInit_img (conj eq_refl eq_refl))))).
  - split; intros x Hx; cbn [getMachine mpbase s_shadow withXAddrs m_reset getXAddrs getMem RiscvMachine.getXAddrs
                                 RiscvMachine.getMem] in *.
    + exact Hx.
    + exact (f_equal (fun mm => map.get mm x) riscvMemInit_img).
  - split; reflexivity.
Qed.

(** ** Le théorème : le processeur pipeliné, depuis la mise sous tension, avec l'isolation mémoire de chaque phase *)
Theorem hw_system_iso :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 14 16 Hi1 Hi2 img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvI s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb.
  exact (p4mm_priv_sound 14 16 Hi1 Hi2 Hm1 Hm2 Hm3 img_vec KCompile.localsL32_ok KCompile.mem32_ok
           HInvI hinvI_reset (fun s Hs b => hinvI_step s Hs b) t mFinal Hb).
Qed.
