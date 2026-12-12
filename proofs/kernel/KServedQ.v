(** * Lot C du portage KHw : tout accès de la spécification vise la RAM ou le port de sortie, avec interruptions armées

    [SysInvQOD s] : [SysInvQO s], code de l'image inchangé ([Unch]) et domaine mémoire de l'image ([Dom]) ; conservé par
    tout pas avec interruptions ([sysinvQOD_step] : l'entrée d'interruption ne touche pas à la mémoire, les autres pas
    par [sat_unch] puis [sat_dom], sans [run1_irq] car [IrqOff] disparaît).  [HInvQOD s := exists s0, XLeM s0 s /\
    SysInvQOD s0].  Reprise de [KServed.hw_served] sans importer KHwIrq/KHw.  Hypothèse héritée : [H_prol_irqoff]. *)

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
Require Import processor.KernelUSysR processor.KernelDom.
Require Import KHwInv KHwMem KChain10 KOut KStepIE KHwInvI KHwOutQ.

Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).
Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

Definition SysInvQOD (s : MPrivMachine) : Prop := SysInvQO s /\ Unch img_mem xs_img2 s /\ Dom img_mem s.

Lemma irq_entry_mx s :
  RiscvMachine.getMem (getMachine (mpbase (irq_entry s))) = RiscvMachine.getMem (getMachine (mpbase s)) /\
  RiscvMachine.getXAddrs (getMachine (mpbase (irq_entry s))) = RiscvMachine.getXAddrs (getMachine (mpbase s)).
Proof.
  destruct s as [ [ [regs pc npc mem xa lg tr] mc] cs md ]. split; reflexivity.
Qed.

Lemma irq_entry_unch s : Unch img_mem xs_img2 s -> Unch img_mem xs_img2 (irq_entry s).
Proof.
  destruct (irq_entry_mx s) as [E1 E2]. unfold Unch, UnchB. rewrite E1, E2. exact (fun H => H).
Qed.

Lemma irq_entry_dom s : Dom img_mem s -> Dom img_mem (irq_entry s).
Proof.
  destruct (irq_entry_mx s) as [E1 E2]. unfold Dom, DomB. rewrite E1. exact (fun H => H).
Qed.

Theorem sysinvQOD_step s : SysInvQOD s -> XSI s SysInvQOD.
Proof.
  intros (HS & HU & HD) b. destruct (sysinvQO_step s HS b) as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv Hp]. split; [ exact Hv | ].
    refine (conj Hp (conj _ _)); [ exact (irq_entry_unch s HU) | exact (irq_entry_dom s HD) ].
  - pose proof (sat_unch (Hw := eq_refl) img_mem xs_img2 _ s _ _ HU Hs) as H2.
    pose proof (sat_dom img_mem _ s _ _ HD H2) as H3.
    unfold sat_step in *. eapply sat_weaken; [ | | exact H3 ];
      [ intros r t ((A & B) & D); exact (conj A (conj B D)) | intros t ((A & B) & D); exact (conj A (conj B D)) ].
Qed.

Definition HInvQOD (s : MPrivMachine) : Prop := exists s0, XLeM s0 s /\ SysInvQOD s0.

Theorem hinvQOD_step (s : MPrivMachine) : HInvQOD s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvQOD.
Proof.
  intros (s0 & Hl & HS) b.
  pose proof (sysinvQOD_step s0 HS b) as H0.
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.

(** Non-vacuité : l'invariant est instancié sur l'état de reset de l'image. *)
Theorem hinvQOD_reset (HP : H_prol_irqoff) : HInvQOD kreset.
Proof.
  exists s_shadow. split.
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - split; [ | split ].
    + refine (sysinvQO_reset HP h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) mie_reset regs_init_kami s_shadow _).
      split; [ exact (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) | ].
      eexists _, _. split; [ reflexivity | ].
      cbn [getMachine withXAddrs m_reset RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
           RiscvMachine.getXAddrs RiscvMachine.getLog].
      exact (conj eq_refl (conj eq_refl (conj eq_refl (conj riscvMemInit_img (conj eq_refl eq_refl))))).
    + split; intros x Hx; cbn [getMachine mpbase s_shadow withXAddrs m_reset getXAddrs getMem RiscvMachine.getXAddrs
                                   RiscvMachine.getMem] in *.
      * exact Hx.
      * exact (f_equal (fun mm => map.get mm x) riscvMemInit_img).
    + exact (eq_ind_r (fun m => map.same_domain img_mem m) (map.same_domain_refl _) riscvMemInit_img).
Qed.

Lemma getMem_withX_Q (b : RiscvMachine.RiscvMachine) (x : list word) : RiscvMachine.getMem (withXAddrs x b) = RiscvMachine.getMem b.
Proof. destruct b; reflexivity. Qed.

Lemma hinvQOD_dom s : HInvQOD s -> forall x : word, map.get (RiscvMachine.getMem (getMachine (mpbase s))) x <> None -> Zmod.unsigned x < 65536.
Proof.
  intros (s0 & ((Hb & _) & _) & _ & _ & HD) x Hn. apply img_dom.
  pose proof (f_equal RiscvMachine.getMem Hb) as E. rewrite getMem_withX_Q in E.
  unfold Dom, DomB in HD. destruct HD as [HD1 HD2].
  destruct (map.get (RiscvMachine.getMem (getMachine (mpbase s))) x) as [v|] eqn:Ev; [ | contradiction ].
  rewrite E in HD2.
  destruct (HD2 x v Ev) as (v' & Hv'). rewrite Hv'. discriminate.
Qed.

Theorem hw_served_Q (HP : H_prol_irqoff) :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 14 16 Hi1Q Hi2Q img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine) (j : nat),
      KamiLabelSeqR t t' /\ HInvQOD s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))) /\
      RiscvMachine.getLog (getMachine (mpbase s)) = outlog j /\
      (forall x : word, map.get (RiscvMachine.getMem (getMachine (mpbase s))) x <> None -> Zmod.unsigned x < 65536).
Proof.
  intros t mFinal Hb.
  destruct (p4mm_priv_sound 14 16 Hi1Q Hi2Q Hm1Q Hm2Q Hm3Q img_vec KCompile.localsL32_ok KCompile.mem32_ok
              HInvQOD (hinvQOD_reset HP) (fun s Hs b => hinvQOD_step s Hs b) t mFinal Hb) as (t' & s & Ht & Hs & Hr).
  assert (Hs' : HInvQO s). { destruct Hs as (s0 & A & B & C & D). exists s0. exact (conj A B). }
  destruct (hinvQO_log s Hs') as (j & Hj).
  exists t', s, j. exact (conj Ht (conj Hs (conj Hr (conj Hj (hinvQOD_dom s Hs))))).
Qed.

Print Assumptions hw_served_Q.
