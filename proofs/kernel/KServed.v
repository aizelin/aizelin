(** * T14 lot 5.4 : tout accès de la spécification vise la RAM ou le port de sortie.

    [HInvOD s] : [HInvO s] et le domaine de la mémoire de [s] est celui de l'image [img_mem] ([KernelDom]).  Conservé
    par tout pas, avec interruptions ([hinvOD_step]), vrai au reset ([hinvOD_reset]) ; donc dans toute trace de [p4mm]
    ([hw_served]) : la mémoire de la machine ne contient que des adresses < 32 768 (la fenêtre RAM de [system.v],
    [KImageHex2.img_dom]) et son journal est un [outlog j] (que des écritures au port 0x1001200c, [KHwOut]).  Un accès
    de la spécification à une adresse hors de la mémoire est un accès MMIO, qui s'écrit au journal : il n'y en a donc
    qu'au port, un registre servi par [system.v].  C'est l'hypothèse [f_lost = 0] de [full_gap_prove]
    (docs/t14-borne-cycles.md §4), au niveau de la spécification. *)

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
Require Import KHwInv KHwMem KHwIrq KHw KChain10 KOut KHwOut.

Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

Definition HInvOD (s : MPrivMachine) : Prop :=
  exists s0, XLeM s0 s /\ SysInvO s0 /\ Unch img_mem xs_img2 s0 /\ IrqOff s0 /\ Dom img_mem s0.

Lemma shadowOD_step (s0 : MPrivMachine) :
  SysInvO s0 -> Unch img_mem xs_img2 s0 -> IrqOff s0 -> Dom img_mem s0 ->
  sat_step (run1 RV32IM : M unit) s0 (fun t => SysInvO t /\ Unch img_mem xs_img2 t /\ IrqOff t /\ Dom img_mem t).
Proof.
  intros HS HU HI HD.
  pose proof (sysinvO_step s0 HS) as H1. unfold XS, sat_step in H1.
  pose proof (sat_unch (Hw := eq_refl) img_mem xs_img2 _ s0 _ _ HU H1) as H2.
  pose proof (sat_dom img_mem _ s0 _ _ HD H2) as H2'.
  pose proof (run1_irq s0 _ (fetchok_of_unch s0 HU) H2') as H3.
  unfold sat_step in *. eapply sat_weaken; [ | | exact H3 ].
  - intros r t (((A & B) & D) & (C1 & C2)). refine (conj A (conj B (conj _ D))). destruct HI as [I1 I2]. split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ] | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
  - intros t (((A & B) & D) & (C1 & C2)). refine (conj A (conj B (conj _ D))). destruct HI as [I1 I2]. split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ] | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
Qed.

Theorem hinvOD_step (s : MPrivMachine) : HInvOD s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvOD.
Proof.
  intros (s0 & Hl & HS & HU & HI & HD) b.
  assert (H0 : sat_step_irq b (run1 RV32IM : M unit) s0 (fun t => SysInvO t /\ Unch img_mem xs_img2 t /\ IrqOff t /\ Dom img_mem t)).
  { split; [ intros Ht; exfalso; exact (irq_off_not_taken b s0 HI Ht) | exact (shadowOD_step s0 HS HU HI HD) ]. }
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.

Theorem hinvOD_reset : HInvOD kreset.
Proof.
  exists s_shadow. split; [ | split; [ | split; [ | split ] ] ].
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - refine (sysinvO_reset h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) regs_init_kami s_shadow _).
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
  - exact (eq_ind_r (fun m => map.same_domain img_mem m) (map.same_domain_refl _) riscvMemInit_img).
Qed.

Lemma getMem_withX (b : RiscvMachine) (x : list word) : RiscvMachine.getMem (withXAddrs x b) = RiscvMachine.getMem b.
Proof. destruct b; reflexivity. Qed.

(** La mémoire d'un état qui vérifie [HInvOD] n'a que des adresses de la fenêtre RAM de [system.v]. *)
Lemma hinvOD_dom s : HInvOD s -> forall x : word, map.get (RiscvMachine.getMem (getMachine (mpbase s))) x <> None -> Zmod.unsigned x < 65536.
Proof.
  intros (s0 & ((Hb & _) & _) & _ & _ & _ & HD) x Hn. apply img_dom.
  pose proof (f_equal RiscvMachine.getMem Hb) as E. rewrite getMem_withX in E.
  unfold Dom, DomB in HD. destruct HD as [HD1 HD2].
  destruct (map.get (RiscvMachine.getMem (getMachine (mpbase s))) x) as [v|] eqn:Ev; [ | contradiction ].
  rewrite E in HD2.
  destruct (HD2 x v Ev) as (v' & Hv'). rewrite Hv'. discriminate.
Qed.

(** Toute trace de [p4mm] depuis la mise sous tension est reliée à une machine dont la mémoire reste dans la fenêtre RAM
    et dont le journal n'a que des écritures au port 0x1001200c. *)
Theorem hw_served :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 14 16 Hi1 Hi2 img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine) (j : nat),
      KamiLabelSeqR t t' /\ HInvOD s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))) /\
      RiscvMachine.getLog (getMachine (mpbase s)) = outlog j /\
      (forall x : word, map.get (RiscvMachine.getMem (getMachine (mpbase s))) x <> None -> Zmod.unsigned x < 65536).
Proof.
  intros t mFinal Hb.
  destruct (p4mm_priv_sound 14 16 Hi1 Hi2 Hm1 Hm2 Hm3 img_vec KCompile.localsL32_ok KCompile.mem32_ok
              HInvOD hinvOD_reset (fun s Hs b => hinvOD_step s Hs b) t mFinal Hb) as (t' & s & Ht & Hs & Hr).
  assert (Hs' : HInvO s). { destruct Hs as (s0 & A & B & C & D & _). exists s0. exact (conj A (conj B (conj C D))). }
  destruct (hinvO_log s Hs') as (j & Hj).
  exists t', s, j. exact (conj Ht (conj Hs (conj Hr (conj Hj (hinvOD_dom s Hs))))).
Qed.
