(** * A5 : le système sur le processeur Kami, depuis la mise sous tension.

    Composition de [KamiPrivEnd.p4mm_priv_sound] (T-priv sur toute exécution du processeur pipeliné [p4mm], celui
    qui est extrait en Verilog) et de [KFinalC.system_from_reset_C] (le noyau et les programmes, depuis le reset),
    pour la mémoire d'instructions de 2^12 mots et la mémoire de 2^15 octets de la démonstration, initialisée avec
    les octets de l'image ([KHwMem.img_vec]).

    L'invariant matériel [HInv s] : il existe une machine « ombre » [s0] qui ne diffère de [s] que par des adresses
    exécutables en moins ([KernelXLe.XLeM]) et telle que
    - [SysInv s0] : toute exécution depuis [s0] atteint un bon état du système ([KHwInv]) ;
    - [Unch img_mem xs_img2 s0] : ses octets exécutables sont ceux de l'image ([KernelUnch]) ;
    - [IrqOff s0] : les interruptions de timer et logicielle sont désactivées ([mtie = msie = 0]).
    [hinv_step] : [HInv] est conservé par tout pas de T-priv, pour les deux valeurs du fil de timer — aucune
    interruption n'est prise ([IrqOff]), le pas du noyau ou de l'utilisateur conserve [SysInv] ([sysinv_step]), les
    octets exécutables ([sat_unch]), et aucune instruction exécutable de l'image n'écrit [mie]
    ([fetchok_of_unch], [run1_irq]) ; [step_irq_xle] transporte le tout à la machine de Kami.  [hinv_reset] : la
    machine de reset de Kami vérifie [HInv].  [hw_system] : toute exécution de [p4mm] depuis la mise sous tension
    se lit comme le journal MMIO d'une machine qui vérifie [HInv]. *)

Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.Machine riscv.Utility.FreeMonad.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram riscv.Platform.Run.
Require Import riscv.Platform.FE310ExtSpec riscv.Platform.MetricLogging.
Require Import riscv.Utility.runsToNonDet.
Require Import Kami.Syntax Kami.Semantics.
Require Import processor.KamiRiscv processor.KamiPrivEnd processor.Consistency.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelTrip processor.KernelXLe processor.KernelUnch
  processor.KernelIrq processor.KernelIrqRun processor.KernelConf2.
Require Import KCompile KImageStat KImageHex KImageHex2 KReset KHwInv KHwMem KHwIrq.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Definition IrqOff (s : MPrivMachine) : Prop := r_mtie (mpcsrs s) = 0 /\ r_msie (mpcsrs s) = 0.

Definition HInv (s : MPrivMachine) : Prop :=
  exists s0, XLeM s0 s /\ SysInv s0 /\ Unch img_mem xs_img2 s0 /\ IrqOff s0.

(** Le pas de la machine ombre : [SysInv], [Unch] et [IrqOff] sont conservés. *)
Lemma shadow_step (s0 : MPrivMachine) :
  SysInv s0 -> Unch img_mem xs_img2 s0 -> IrqOff s0 ->
  sat_step (run1 RV32IM : M unit) s0 (fun t => SysInv t /\ Unch img_mem xs_img2 t /\ IrqOff t).
Proof.
  intros HS HU HI.
  pose proof (sysinv_step s0 HS) as H1. unfold XS, sat_step in H1.
  pose proof (sat_unch (Hw := eq_refl) img_mem xs_img2 _ s0 _ _ HU H1) as H2.
  pose proof (run1_irq s0 _ (fetchok_of_unch s0 HU) H2) as H3.
  unfold sat_step in *. eapply sat_weaken; [ | | exact H3 ].
  - intros r t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2]. split; congruence.
  - intros t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2]. split; congruence.
Qed.

Lemma irq_off_not_taken (b : bool) (s : MPrivMachine) : IrqOff s -> ~ irq_taken b s.
Proof.
  intros [I1 I2] [Hp _]. unfold irq_pend in Hp. rewrite I1, I2 in Hp. cbn in Hp. discriminate Hp.
Qed.

Theorem hinv_step (s : MPrivMachine) : HInv s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInv.
Proof.
  intros (s0 & Hl & HS & HU & HI) b.
  assert (H0 : sat_step_irq b (run1 RV32IM : M unit) s0 (fun t => SysInv t /\ Unch img_mem xs_img2 t /\ IrqOff t)).
  { split; [ intros Ht; exfalso; exact (irq_off_not_taken b s0 HI Ht) | exact (shadow_step s0 HS HU HI) ]. }
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.

(** ** La machine de reset de Kami *)
Lemma Hi1 : 3 <= 14. Proof. lia. Qed.
Lemma Hi2 : 14 <= KamiProc.width - 2. Proof. cbv. discriminate. Qed.
Lemma Hm1 : 2 + 14 <= 16. Proof. lia. Qed.
Lemma Hm2 : 16 <= KamiProc.width. Proof. cbv. discriminate. Qed.
Lemma Hm3 : 16 <= 16. Proof. lia. Qed.

Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

Definition s_shadow : MPrivMachine :=
  mkMPrivMachine (mkMetricRiscvMachine (withXAddrs xs_img2 (getMachine (mpbase kreset))) (getMetrics (mpbase kreset)))
                 (mpcsrs kreset) (mpmode kreset).

Lemma xs_img2_kami : incl xs_img2 (kamiXAddrs 14).
Proof.
  intros x Hx. destruct (xs_img2_in x Hx) as (r & Hr & Hb).
  assert (Hlt : Zmod.unsigned x < 12412).
  { cbn in Hr. repeat (destruct Hr as [E|Hr]; [ subst r; cbn [fst snd] in Hb; lia | ]). contradiction. }
  apply alignedXAddrsRange_zero_bound_in.
  assert (E : N.of_nat (instrMemSize 14) = 65536%N) by (vm_compute; reflexivity).
  rewrite E. assert (H16 : (Z.to_N (Zmod.unsigned x) < 65536)%N) by (pose proof (bits.unsigned_range x ltac:(lia)); lia). exact H16.
Qed.

Lemma regs_init_kami : compiler.regs_initialized.regs_initialized (@riscvRegsInit KCompile.localsL32).
Proof.
  intros r Hr. pose proof (riscvRegsInit_sound KCompile.localsL32_ok r Hr) as H.
  destruct (map.get riscvRegsInit r) as [v|]; [exists v; reflexivity | contradiction].
Qed.

Theorem hinv_reset : HInv kreset.
Proof.
  exists s_shadow. split; [ | split; [ | split ] ].
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - refine (sysinv_reset h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) regs_init_kami s_shadow _).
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

(** ** Le théorème : le processeur pipeliné, depuis la mise sous tension *)
Theorem hw_system :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 14 16 Hi1 Hi2 img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInv s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb.
  exact (p4mm_priv_sound 14 16 Hi1 Hi2 Hm1 Hm2 Hm3 img_vec KCompile.localsL32_ok KCompile.mem32_ok
           HInv hinv_reset (fun s Hs b => hinv_step s Hs b) t mFinal Hb).
Qed.
