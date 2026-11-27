(** * C6 : la sortie du système sur le processeur Kami, depuis la mise sous tension.

    [SysInvO s] : toute exécution depuis [s] atteint un état [GoodO k] (bon état de l'image, journal [outlog k], automate
    des valeurs).  [sysinvO_step] : conservé par tout pas ([KOut.goodO_step]) ; [sysinvO_reset] : vrai à tout état de
    reset ([KOut.system_from_reset_O]).  [sysinvO_log] : le journal de tout état qui vérifie [SysInvO] est un [outlog j]
    — tout pas a une issue ([sat_step_nv]) et prolonge le journal ([sat_step_LE]), donc le journal courant est un suffixe
    du journal d'un état [GoodO k] atteint, et les suffixes de [outlog k] sont des [outlog j].  [hw_output] : toute trace
    du processeur pipeliné [p4mm] depuis la mise sous tension est reliée ([traces_related]) au journal [outlog j] d'une
    machine : les écritures sur le port 0x1001200c de [msg[0] << 16], [msg[1] << 16], …, [msg[(j-1) mod 20] << 16], et
    rien d'autre. *)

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
Require Import processor.KernelUSysR.
Require Import KHwInv KHwMem KHwIrq KHw KChain10 KOut.

Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** ** La sortie attendue, explicitement *)
Definition outev (i : Z) : LogItem :=
  mmioStoreEvent (n := 4) (pcZ 0x1001200c) (regToInt32 (Utility.sll (msgw i) 16)).

Lemma msgw_not_m1 i : 0 <= i <= 19 -> Utility.reg_eqb (msgw i) (ZToReg (-1)) = false.
Proof.
  intros Hi.
  assert (E: i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/
             i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18 \/ i = 19) by lia.
  repeat (destruct E as [-> | E]; [vm_compute; reflexivity|]). subst i. vm_compute. reflexivity.
Qed.

Lemma outlog_S k : outlog (S k) = outev (Z.of_nat (k mod 20)) :: outlog k.
Proof.
  cbn [outlog]. unfold cons_out. rewrite msgw_not_m1; [reflexivity|].
  pose proof (Nat.mod_upper_bound k 20 ltac:(lia)). lia.
Qed.

Lemma outlog_suffix k l : LogExt l (outlog k) -> exists j, l = outlog j.
Proof.
  revert l. induction k as [|k IH]; intros l (ev & Hev).
  - destruct ev; [exists 0%nat; exact (eq_sym Hev)|discriminate Hev].
  - rewrite outlog_S in Hev. destruct ev as [|x ev].
    + exists (S k). rewrite outlog_S. exact (eq_sym Hev).
    + injection Hev as _ Hev. exact (IH l (ex_intro _ ev Hev)).
Qed.

(** ** L'invariant de sortie *)
Definition SysInvO (s : MPrivMachine) : Prop := runsTo XS s (fun s' => exists k, GoodO k s').

Theorem sysinvO_step s : SysInvO s -> XS s SysInvO.
Proof.
  intros H. destruct H as [(k & Hg) | mid Hs Hmid].
  - pose proof (goodO_step Hled_img k s Hg) as HU.
    unfold UT in HU. destruct HU as [HP | mid Hs Hmid].
    + exfalso. destruct HP as [Hm _]. rewrite (Good2_user s (GoodO_Good2 k s Hg)) in Hm. discriminate Hm.
    + destruct Hs as [_ Hsat]. unfold XS, sat_step.
      eapply sat_weaken; [ | | exact Hsat]; [ intros r s' Hm | intros s' Hm ];
        (refine (UT_XS s' _ _ (Hmid s' Hm) _); intros t (_ & Hrt);
         refine (RT_XS t _ _ Hrt _); intros u Hu; apply runsToDone; destruct Hu as [Hu | Hu]; eexists; exact Hu).
  - unfold XS, sat_step in *.
    eapply sat_weaken; [ | | exact Hs]; [ intros r s' Hm; exact (Hmid s' Hm) | intros s' Hm; exact (Hmid s' Hm) ].
Qed.

Theorem sysinvO_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> SysInvO s.
Proof.
  intros Hok Hregs s Hs.
  refine (RT_XS s _ _ (system_from_reset_O h regs Hok Hregs s Hs) _).
  intros t Ht. apply runsToDone. exists 0%nat. exact Ht.
Qed.

Lemma runsTo_LE s P : runsTo XS s P -> runsTo XS s (fun t => P t /\ LEs s t).
Proof.
  induction 1 as [s P HP | s P mid Hstep Hmid IH].
  - apply runsToDone. exact (conj HP (LogExt_refl _)).
  - apply (runsToStep _ _ _ (fun s' => mid s' /\ LEs s s')).
    + exact (sat_step_LE _ s _ Hstep).
    + intros s' (Hm & Hr). eapply runsTo_weaken; [exact (IH s' Hm)|].
      intros t (Ht & Hr'). exact (conj Ht (LogExt_trans _ _ _ Hr Hr')).
Qed.

Lemma runsTo_exists s P : runsTo XS s P -> exists t, P t.
Proof.
  induction 1 as [s P HP | s P mid Hstep Hmid IH]; [exists s; exact HP|].
  destruct (sat_step_nv _ s _ Hstep) as (s' & Hs'). exact (IH s' Hs').
Qed.

(** Le journal de tout état qui vérifie [SysInvO] est la sortie attendue après un certain nombre de caractères. *)
Theorem sysinvO_log s : SysInvO s -> exists j, logOf s = outlog j.
Proof.
  intros H. destruct (runsTo_exists s _ (runsTo_LE s _ H)) as (t & (k & Hg) & Hle).
  destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & _ & _ & _ & _ & _ & _ & _ & Hlog & _).
  unfold LEs in Hle. cbn [mpbase getMachine] in Hle. rewrite Hlog in Hle.
  exact (outlog_suffix k _ Hle).
Qed.

(** ** L'invariant matériel *)
Definition HInvO (s : MPrivMachine) : Prop :=
  exists s0, XLeM s0 s /\ SysInvO s0 /\ Unch img_mem xs_img2 s0 /\ IrqOff s0.

Lemma shadowO_step (s0 : MPrivMachine) :
  SysInvO s0 -> Unch img_mem xs_img2 s0 -> IrqOff s0 ->
  sat_step (run1 RV32IM : M unit) s0 (fun t => SysInvO t /\ Unch img_mem xs_img2 t /\ IrqOff t).
Proof.
  intros HS HU HI.
  pose proof (sysinvO_step s0 HS) as H1. unfold XS, sat_step in H1.
  pose proof (sat_unch (Hw := eq_refl) img_mem xs_img2 _ s0 _ _ HU H1) as H2.
  pose proof (run1_irq s0 _ (fetchok_of_unch s0 HU) H2) as H3.
  unfold sat_step in *. eapply sat_weaken; [ | | exact H3 ].
  - intros r t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2]. split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ] | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
  - intros t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2]. split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ] | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
Qed.

Theorem hinvO_step (s : MPrivMachine) : HInvO s -> forall b, sat_step_irq b (run1 RV32IM : M unit) s HInvO.
Proof.
  intros (s0 & Hl & HS & HU & HI) b.
  assert (H0 : sat_step_irq b (run1 RV32IM : M unit) s0 (fun t => SysInvO t /\ Unch img_mem xs_img2 t /\ IrqOff t)).
  { split; [ intros Ht; exfalso; exact (irq_off_not_taken b s0 HI Ht) | exact (shadowO_step s0 HS HU HI) ]. }
  pose proof (step_irq_xle b _ s0 s _ Hl H0) as H1.
  destruct H1 as [Hirq Hs]. split.
  - intros Ht. destruct (Hirq Ht) as [Hv (t0 & Ht0 & HP)]. split; [exact Hv|]. exists t0. exact (conj Ht0 HP).
  - unfold sat_step in *. eapply sat_weaken; [ | | exact Hs ];
      [ intros r t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) | intros t (t0 & Ht0 & HP); exists t0; exact (conj Ht0 HP) ].
Qed.

Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 12 15 img_vec).

Theorem hinvO_reset : HInvO kreset.
Proof.
  exists s_shadow. split; [ | split; [ | split ] ].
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
Qed.

Lemma hinvO_log s : HInvO s -> exists j, RiscvMachine.getLog (getMachine (mpbase s)) = outlog j.
Proof.
  intros (s0 & (Hx & _) & HS & _). destruct (sysinvO_log s0 HS) as (j & Hj). exists j.
  unfold logOf in Hj. destruct Hx as [Hb _]. rewrite Hb in Hj.
  destruct (getMachine (mpbase s)). exact Hj.
Qed.

(** ** Le théorème : la sortie du processeur pipeliné, depuis la mise sous tension *)
Theorem hw_output :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 12 15 Hi1 Hi2 img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine) (j : nat),
      KamiLabelSeqR t t' /\ HInvO s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))) /\
      RiscvMachine.getLog (getMachine (mpbase s)) = outlog j.
Proof.
  intros t mFinal Hb.
  destruct (p4mm_priv_sound 12 15 Hi1 Hi2 Hm1 Hm2 Hm3 img_vec KCompile.localsL32_ok KCompile.mem32_ok
              HInvO hinvO_reset (fun s Hs b => hinvO_step s Hs b) t mFinal Hb) as (t' & s & Ht & Hs & Hr).
  destruct (hinvO_log s Hs) as (j & Hj).
  exists t', s, j. exact (conj Ht (conj Hs (conj Hr Hj))).
Qed.
