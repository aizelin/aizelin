(** * A5.2 : le système sur le processeur Kami, avec le lien abstrait de chaque phase.

    Version de [KHw.hw_system] où l'invariant garde le lien avec l'exécution abstraite de [KIso] : [cs_img] est
    l'état abstrait du premier état utilisateur (contextes et files de l'image, processus 0).  [SysInvL s] : toute
    exécution depuis [s] atteint un état [Good2L imgP cs_img], c'est-à-dire un bon état dont l'état abstrait est
    atteint depuis [cs_img] par une exécution [KIso.CRun] (à laquelle s'applique [KFinal.abs_isolation]).
    [sysinvL_step] : conservé par tout pas ([KChain10.good2L_step] : les [CRun] de chaque phase se concatènent) ;
    [sysinvL_reset] : vrai à tout état de reset ([KChain10.boot_good2L] : l'exécution abstraite vide).  [HInvL],
    [hinvL_step], [hinvL_reset] et [hw_system_abs] reprennent [KHw] avec cet invariant. *)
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

Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** L'état abstrait du premier état utilisateur. *)
Definition cs_img : CS := cs_of (Wd 0) ctxs_img qs_img.

(** Depuis le reset, toute exécution atteint un bon état d'état abstrait [cs_img]. *)
Theorem system_from_reset_L (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  RTs (St (Wd 0) regs img_mem xs_img2 nil h) (Good2L imgP cs_img).
Proof.
  intros Hok Hregs.
  apply (boot_RT (Hw := eq_refl) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  intros s0 Hs0. apply RT_done. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  refine (boot_good2L imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl _ Hok DB Hhi
            ctxs_img_all ctxs_img_cfg0 s0 Hs0).
  vm_compute. reflexivity.
Qed.

Definition SysInvL (s : MPrivMachine) : Prop := runsTo XS s (Good2L imgP cs_img).

Theorem sysinvL_step s : SysInvL s -> XS s SysInvL.
Proof.
  intros H. destruct H as [Hg | mid Hs Hmid].
  - pose proof (good2L_step Hled_img imgP (stat2_img E_pcode_ex) ksafeG_img cs_img s Hg) as HU.
    unfold UT in HU. destruct HU as [HP | mid Hs Hmid].
    + exfalso. destruct HP as [Hm _]. rewrite (Good2_user s (Good2L_Good2 _ _ s Hg)) in Hm. discriminate Hm.
    + destruct Hs as [_ Hsat]. unfold XS, sat_step.
      eapply sat_weaken; [ | | exact Hsat]; [ intros r s' Hm | intros s' Hm ];
        (refine (UT_XS s' _ _ (Hmid s' Hm) _); intros t (_ & Hrt);
         refine (RT_XS t _ _ Hrt _); intros u Hu; exact (runsToDone _ _ _ Hu)).
  - unfold XS, sat_step in *.
    eapply sat_weaken; [ | | exact Hs]; [ intros r s' Hm; exact (Hmid s' Hm) | intros s' Hm; exact (Hmid s' Hm) ].
Qed.

Theorem sysinvL_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> SysInvL s.
Proof.
  intros Hok Hregs s Hs.
  refine (RT_XS s _ _ (system_from_reset_L h regs Hok Hregs s Hs) _).
  intros t Ht. exact (runsToDone _ _ _ Ht).
Qed.

(** ** L'invariant matériel *)
Definition HInvL (s : MPrivMachine) : Prop :=
  exists s0, XLeM s0 s /\ SysInvL s0 /\ Unch img_mem xs_img2 s0 /\ IrqOff s0.

Lemma shadowL_step (s0 : MPrivMachine) :
  SysInvL s0 -> Unch img_mem xs_img2 s0 -> IrqOff s0 ->
  sat_step (run1 RV32IM : M unit) s0 (fun t => SysInvL t /\ Unch img_mem xs_img2 t /\ IrqOff t).
Proof.
  intros HS HU HI.
  pose proof (sysinvL_step s0 HS) as H1. unfold XS, sat_step in H1.
  pose proof (sat_unch (Hw := eq_refl) img_mem xs_img2 _ s0 _ _ HU H1) as H2.
  pose proof (run1_irq s0 _ (fetchok_of_unch s0 HU) H2) as H3.
  unfold sat_step in *. eapply sat_weaken; [ | | exact H3 ].
  - intros r t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2]. split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ] | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
  - intros t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2]. split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ] | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
Qed.

Theorem hinvL_step (s : MPrivMachine) : HInvL s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvL.
Proof.
  intros (s0 & Hl & HS & HU & HI) b.
  assert (H0 : sat_step_irq b (run1 RV32IM : M unit) s0 (fun t => SysInvL t /\ Unch img_mem xs_img2 t /\ IrqOff t)).
  { split; [ intros Ht; exfalso; exact (irq_off_not_taken b s0 HI Ht) | exact (shadowL_step s0 HS HU HI) ]. }
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.

Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 12 15 img_vec).

Theorem hinvL_reset : HInvL kreset.
Proof.
  exists s_shadow. split; [ | split; [ | split ] ].
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - refine (sysinvL_reset h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) regs_init_kami s_shadow _).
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

(** ** Le théorème : le processeur pipeliné, depuis la mise sous tension, avec le lien abstrait *)
Theorem hw_system_abs :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 12 15 Hi1 Hi2 img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvL s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb.
  exact (p4mm_priv_sound 12 15 Hi1 Hi2 Hm1 Hm2 Hm3 img_vec KCompile.localsL32_ok KCompile.mem32_ok
           HInvL hinvL_reset (fun s Hs b => hinvL_step s Hs b) t mFinal Hb).
Qed.
