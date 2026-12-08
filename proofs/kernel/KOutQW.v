(** * [GoodOQW] : l'automate du journal avec l'invariant stable [ProdRegsW] (c2, point (4), étape (iii-c)).

    [user_ut_cpp_xw] : [user_ut_cpp_xv] avec [ProdRegsW] ; [AutoPCW]/[AutoQW]/[QInfoW]/[GoodOQW] : [AutoPC]/[AutoQ]/[QInfo]/[GoodOQ]
    avec [PCtxW] et [ProdRegsW] ; [PendingB_SavedFrom], [PendingB_PCtxW] : lien avec l'interruption pendante. *)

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

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope. Open Scope bool_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).

Ltac cSVw x := eapply (conc_SV _ _ _ _ _ _ x); [vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | | assumption | assumption].
Ltac cYVw x := eapply (conc_YV _ _ _ _ _ _ x); [vm_compute; reflexivity | vm_compute; reflexivity | | assumption | assumption].


  (** [user_ut_cpp_xv] avec [ProdRegsW] : a0 = 0 n'est utilisé qu'aux pc d'envoi ; en 0x2030 et 0x206c/0x2098, a0 est reposé. *)
  Theorem user_ut_cpp_xw regs n i mem xa lg h :
    UEnv (h_pmpcfg0 h) mem xa h -> h_pmpcfg0 h = cfgP0 ->
    ProdPcOK n (getReg regs 8) i -> ProdRegsW n regs i ->
    UTs (USt (pcZ n) regs mem xa lg h)
        (fun t => TrapAny (flogPcP n regs lg) h t /\ TrapRam h mem xa t /\ TrapSx h (psite n) (px8 n i) t /\
                  (psite n = 0x2074 -> TrapSV h (px8 n i) t)).
  Proof.
    intros HE0 Hc0 Hok (HR & V10 & V11). unfold flogPcP.
    assert (HE : UEnv cfgP0 mem xa h) by (rewrite <- Hc0; exact HE0).
    destruct HR as (R38 & R3c & R40 & R4c & R50 & R54 & R58 & R70 & R74 & R78 & R90 & R94 & R98).
    destruct Hok as (Hi & [ (Hn & H8) | [ (-> & H8 & Hne) | [ (Hn & H8) | (-> & Hi19) ] ] ]).
    - destruct Hn as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ] ] ] ] ] ].
      + cSVw i. exact (phase_loop_top _ _ _ _ _ _ HE H8 Hi).
      + cSVw i. exact (S34v _ _ _ _ _ _ HE H8 Hi (V10 ltac:(unfold SendPc; lia))).
      + cSVw i. exact (S38v _ _ _ _ _ _ HE H8 Hi (R38 eq_refl) (V10 ltac:(unfold SendPc; lia))).
      + cSVw i. exact (S3cv _ _ _ _ _ _ HE H8 Hi (R3c eq_refl) (V10 ltac:(unfold SendPc; lia))).
      + cSVw i. exact (S40v _ _ _ _ _ _ HE H8 Hi (R40 eq_refl) (V10 ltac:(unfold SendPc; lia))).
      + cSVw i. exact (S44v _ _ _ _ _ _ HE H8 Hi (V10 ltac:(unfold SendPc; lia)) (V11 ltac:(lia))).
      + cYVw (nextz i). exact (Y48 _ _ _ _ _ _ HE H8 Hi).
      + cYVw (nextz i). exact (Y4c _ _ _ _ _ _ HE H8 Hi (R4c eq_refl)).
      + cYVw (nextz i). exact (Y50 _ _ _ _ _ _ HE H8 Hi (R50 eq_refl)).
      + cYVw (nextz i). exact (Y54 _ _ _ _ _ _ HE H8 Hi (R54 eq_refl)).
      + cYVw (nextz i). exact (Y58 _ _ _ _ _ _ HE H8 Hi (R58 eq_refl)).
      + cSVw i. exact (S70v _ _ _ _ _ _ HE (R70 eq_refl) H8 Hi (V10 ltac:(unfold SendPc; lia)) (V11 ltac:(lia))).
      + cSVw i. exact (S74v _ _ _ _ _ _ HE (proj1 (R74 eq_refl)) (proj2 (R74 eq_refl)) H8 Hi (V10 ltac:(unfold SendPc; lia)) (V11 ltac:(lia))).
      + cYVw (nextz i). exact (Y78 _ _ _ _ _ _ HE (R78 eq_refl) H8 Hi).
    - assert (E : nextz i = i + 1) by (unfold nextz; rewrite (proj2 (Z.eqb_neq i 19) Hne); reflexivity).
      cYVw (nextz i). rewrite E.
      exact (Y5c _ _ _ _ _ _ HE H8 ltac:(lia)).
    - pose proof (nextz_rng i Hi) as Hr.
      destruct Hn as [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ].
      + cYVw (nextz i). exact (Y60 _ _ _ _ _ _ HE H8 Hr).
      + cYVw (nextz i). exact (Y68 _ _ _ _ _ _ HE H8 Hr).
      + cSVw (nextz i). exact (S6cv _ _ _ _ _ _ HE H8 Hr).
      + cYVw (nextz i). exact (Y90 _ _ _ _ _ _ HE (R90 eq_refl) H8 Hr).
      + cYVw (nextz i). exact (Y94 _ _ _ _ _ _ HE (proj1 (R94 eq_refl)) (proj2 (R94 eq_refl)) H8 Hr).
      + cSVw (nextz i). exact (phase_yield_resume _ _ _ _ _ _ HE (R98 eq_refl) H8 Hr).
    - subst i. cYVw 0. exact (Y64 _ _ _ _ _ HE).
  Qed.

Print Assumptions user_ut_cpp_xw.

(** ** L'automate avec [PCtxW] *)
Definition PSavedAfterW (ctxs : list word) (j : Z) : Prop := exists n, PCtxW ctxs n j /\ psite n = 0x2094.
Definition PSavedBeforeW (ctxs : list word) (x : Z) : Prop := exists n j, PCtxW ctxs n j /\ psite n = 0x2074 /\ px8 n j = x.

Definition AutoPCW (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) : Prop :=
  exists n j, RiscvMachine.getPc m0 = pcZ n /\ ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j /\
    ProdRegsW n (RiscvMachine.getRegs m0) j /\ W2N curp = 0%nat /\ q0of qs = [] /\
    ((psite n = 0x2094 /\ j = ic (S k) /\ q1of qs = [] /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = msgw (ic k) /\
      ctxw ctxs 2 32 = pcZ 0x1C10 /\ ctxw ctxs 2 11 = msgw (ic (S k))) \/
     (psite n = 0x2074 /\ px8 n j = ic (S k) /\ q1of qs = [msgw (ic k)] /\ ctxw ctxs 1 32 = pcZ 0x3078 /\
      ctxw ctxs 2 32 = pcZ 0x1C24) \/
     (* T4 : démarrage, le producteur (à un pc quelconque de site 0x2094) reprend avec la sentinelle dans le consommateur *)
     (psite n = 0x2094 /\ k = 0%nat /\ j = ic k /\ q1of qs = [] /\ ctxw ctxs 1 32 = pcZ 0x3068 /\
      ctxw ctxs 1 11 = ZToReg (-1) /\ ctxw ctxs 2 32 = pcZ 0x1C10 /\ ctxw ctxs 2 11 = msgw (ic k))).

Lemma pok_2078 x8 i : 0 <= i <= 19 -> x8 = ZToReg i -> ProdPcOK 0x2078 x8 i.
Proof. intros Hi H8. refine (conj Hi (or_introl (conj _ H8))). lia. Qed.

Lemma prodregsw_2078 (r : regsT) i : getReg r 1 = pcZ 0x2048 -> ProdRegsW 0x2078 r i.
Proof.
  intros H. unfold ProdRegsW, ProdRegs, SendPc. repeat split; intros; first [exact H | (exfalso; lia)].
Qed.

Definition AutoQW0 (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) : Prop :=
  let pc := RiscvMachine.getPc m0 in
  let rg := RiscvMachine.getRegs m0 in
  let i := ic k in
  let i1 := ic (S k) in
  let i2 := ic (S (S k)) in
  (W2N curp = 0%nat /\ pc = pcZ 0x2000 /\ k = 0%nat /\ q0of qs = [] /\ q1of qs = [] /\ ctxw ctxs 1 32 = pcZ 0x3000 /\
   ctxw ctxs 2 32 = pcZ 0x1C00) \/
  (W2N curp = 1%nat /\ pc = pcZ 0x3000 /\ k = 0%nat /\ q0of qs = [msgw 0] /\ q1of qs = [] /\
   PSavedAfterW ctxs 0 /\ ctxw ctxs 2 32 = pcZ 0x1C00) \/
  (W2N curp = 2%nat /\ pc = pcZ 0x1C00 /\ k = 0%nat /\ q0of qs = [msgw 0] /\ q1of qs = [] /\
   PSavedAfterW ctxs 0 /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = ZToReg (-1)) \/
  (W2N curp = 1%nat /\ pc = pcZ 0x3068 /\ k = 0%nat /\ getReg rg 11 = ZToReg (-1) /\ q0of qs = [] /\ q1of qs = [] /\
   PSavedBeforeW ctxs i1 /\ ctxw ctxs 2 32 = pcZ 0x1C10 /\ ctxw ctxs 2 11 = msgw i) \/
  (W2N curp = 2%nat /\ pc = pcZ 0x1C10 /\ getReg rg 11 = msgw i /\ q0of qs = [] /\ q1of qs = [] /\
   PSavedBeforeW ctxs i1 /\ ctxw ctxs 1 32 = pcZ 0x3078) \/
  (W2N curp = 1%nat /\ pc = pcZ 0x3078 /\ q0of qs = [msgw i1] /\ q1of qs = [msgw i] /\
   PSavedAfterW ctxs i1 /\ ctxw ctxs 2 32 = pcZ 0x1C24) \/
  (W2N curp = 2%nat /\ pc = pcZ 0x1C24 /\ q0of qs = [msgw i1] /\ q1of qs = [] /\
   PSavedAfterW ctxs i1 /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = msgw i) \/
  (W2N curp = 1%nat /\ pc = pcZ 0x3068 /\ getReg rg 11 = msgw i /\ q0of qs = [] /\ q1of qs = [] /\
   PSavedBeforeW ctxs i2 /\ ctxw ctxs 2 32 = pcZ 0x1C10 /\ ctxw ctxs 2 11 = msgw i1).

Definition AutoQW k curp ctxs qs m0 : Prop := AutoQW0 k curp ctxs qs m0 \/ AutoPCW k curp ctxs qs m0.

Definition QInfoW (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    RiscvMachine.getLog m0 = outlog k /\ AutoQW k curp ctxs qs m0.

Definition GoodOQW (k : nat) (s : MPrivMachine) : Prop := QQIF cs_img s /\ QInfoW k s.

Lemma GoodOQW_QQIF k s : GoodOQW k s -> QQIF cs_img s.
Proof. intros H. exact (proj1 H). Qed.

Lemma GoodOQW_log k s : GoodOQW k s -> RiscvMachine.getLog (getMachine (mpbase s)) = outlog k.
Proof.
  intros (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & _ & Hl & _). subst s. exact Hl.
Qed.

Lemma GoodOQW_user k s : GoodOQW k s -> mpmode s = User.
Proof.
  intros (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & _). subst s. reflexivity.
Qed.

Lemma PCtxW_site ctxs n j : PCtxW ctxs n j -> psite n = 0x2074 \/ psite n = 0x2094.
Proof. intros _. exact (psite_cases n). Qed.

Lemma PCtxW_range ctxs n j : PCtxW ctxs n j -> 0x2030 <= n <= 0x2098 /\ 0 <= j <= 19.
Proof. intros (_ & regs & _ & Hok & _). exact (ProdPcOK_range n _ j Hok). Qed.

Lemma PSavedAfterW_idx ctxs j : PSavedAfterW ctxs j -> 0 <= j <= 19.
Proof. intros (n & H & _). exact (proj2 (PCtxW_range ctxs n j H)). Qed.

(** ** Passage de l'ancien énoncé au nouveau (l'ancien est plus fort) *)
Lemma AutoPC_W k curp ctxs qs m0 : AutoPC k curp ctxs qs m0 -> AutoPCW k curp ctxs qs m0.
Proof.
  intros (n & j & H1 & H2 & H3 & H4). exists n, j. refine (conj H1 (conj H2 (conj _ _))).
  - exact (ProdRegsV_W _ _ _ H3).
  - destruct H4 as (H4a & H4b & H4c). refine (conj H4a (conj H4b _)).
    destruct H4c as [H | H]; [left | right; left]; exact H.
Qed.

Lemma PSavedAfter_W ctxs j : PSavedAfter ctxs j -> PSavedAfterW ctxs j.
Proof. intros (n & H & E). exists n. exact (conj (PCtx_PCtxW _ _ _ H) E). Qed.

Lemma PSavedBefore_W ctxs x : PSavedBefore ctxs x -> PSavedBeforeW ctxs x.
Proof. intros (n & j & H & E & F). exists n, j. exact (conj (PCtx_PCtxW _ _ _ H) (conj E F)). Qed.

Ltac conv_split := repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split; first [assumption | (apply PSavedAfter_W; assumption) | (apply PSavedBefore_W; assumption)].

Lemma AutoQ_W k curp ctxs qs m0 : AutoQ k curp ctxs qs m0 -> AutoQW k curp ctxs qs m0.
Proof.
  intros [H | H]; [|right; exact (AutoPC_W _ _ _ _ _ H)].
  unfold AutoQ0 in H. cbv zeta in H. unfold AutoQW, AutoQW0. cbv zeta.
  destruct H as [H | [H | [H | [H | [H | [H | [H | [H | H] ] ] ] ] ] ] ].
  - left; left. conv_split.
  - left; right; left. conv_split.
  - left; right; right; left. conv_split.
  - right. destruct H as (Hc & Hpc & Hk & H8 & H1 & Hq0 & Hq1 & Hc1 & Hc11 & Hc2 & Hc211).
    pose proof (Nat.mod_upper_bound k 20 ltac:(lia)) as Hb.
    exists 0x2078, (ic k).
    refine (conj Hpc (conj (pok_2078 _ (ic k) ltac:(lia) H8) (conj (prodregsw_2078 _ (ic k) H1) (conj Hc (conj Hq0 _))))).
    right; right. exact (conj eq_refl (conj Hk (conj eq_refl (conj Hq1 (conj Hc1 (conj Hc11 (conj Hc2 Hc211))))))).
  - left; right; right; right; left. conv_split.
  - left; right; right; right; right; left. conv_split.
  - left; right; right; right; right; right; left. conv_split.
  - left; right; right; right; right; right; right; left. conv_split.
  - left; right; right; right; right; right; right; right. conv_split.
Qed.

Lemma GoodOQ_W k s : GoodOQ k s -> GoodOQW k s.
Proof.
  intros (Hq & curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & Hd & Hl & Ha). refine (conj Hq _).
  exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj Hd (conj Hl (AutoQ_W _ _ _ _ _ Ha)))).
Qed.

Print Assumptions GoodOQ_W.
Print Assumptions GoodOQW_log.

(** ** Lien avec l'interruption pendante

    [PendingB 0 ctxs m0 u cs0 hu] donne [Pc u = (slot ctxs 0 32) & -4] ; [SavedFrom] demande [ctxw ctxs 0 32 = Pc u] : il y a
    écart exactement quand [mepc] sauvé n'est pas aligné sur 4, d'où l'hypothèse d'alignement explicite (le [mepc] écrit par
    [irq_entry] est [pc & -4], aligné : [ProdNode_irq] ; pour l'établir sur [ctxs] il faut la pile d'entrée, non mécanisée ici). *)
Definition SlotAligned (ctxs : list word) : Prop := Z.land (Zmod.unsigned (ctxw ctxs 0 32)) 3 = 0.

Lemma land_m4_aligned x : Z.land x 3 = 0 -> Z.land x (-4) = x.
Proof.
  intros H. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec.
  destruct (Z.lt_ge_cases n 2) as [Hl | Hl].
  - assert (H1 : Z.testbit (Z.land x 3) 0 = false) by (rewrite H; reflexivity).
    assert (H2 : Z.testbit (Z.land x 3) 1 = false) by (rewrite H; reflexivity).
    rewrite Z.land_spec in H1, H2.
    assert (E0 : Z.testbit 3 0 = true) by reflexivity.
    assert (E1 : Z.testbit 3 1 = true) by reflexivity.
    rewrite E0, Bool.andb_true_r in H1. rewrite E1, Bool.andb_true_r in H2.
    assert (n = 0 \/ n = 1) as [-> | ->] by lia.
    + rewrite H1. reflexivity.
    + rewrite H2. reflexivity.
  - replace (Z.testbit (-4) n) with true; [ now rewrite Bool.andb_true_r | ].
    replace (-4) with (Z.lnot 3) by reflexivity. rewrite Z.lnot_spec by lia.
    replace (Z.testbit 3 n) with false; [reflexivity|].
    symmetry. apply Z.bits_above_log2; [lia|]. cbn. lia.
Qed.

Lemma PendingB_SavedFrom ctxs m0 u cs0 hu :
  PendingB 0 ctxs m0 u cs0 hu -> SlotAligned ctxs -> SavedFrom ctxs u.
Proof.
  intros (_ & _ & _ & _ & Hpc & Hr & _) Hal. unfold SavedFrom. split.
  - change (nth (36 * 0 + 32) ctxs (bits.of_Z 32 0)) with (ctxw ctxs 0 32) in Hpc.
    refine (eq_trans _ (eq_sym Hpc)). rewrite (land_m4_aligned _ Hal). unfold ZToReg. symmetry. apply Zmod.of_Z_unsigned.
  - intros r Hin. symmetry. exact (Hr r Hin).
Qed.

(** [PendingB] pour le producteur (processus 0) + nœud stable en [u] : le contexte sauvé est un [PCtxW]. *)
Theorem PendingB_PCtxW ctxs m0 u cs0 hu mem xa lg h :
  PendingB 0 ctxs m0 u cs0 hu -> SlotAligned ctxs -> ProdNode mem xa lg h u -> exists n j, PCtxW ctxs n j.
Proof.
  intros HP Hal HN. exact (ProdNode_PCtxW mem xa lg h u ctxs HN (PendingB_SavedFrom _ _ _ _ _ HP Hal)).
Qed.

Print Assumptions PendingB_PCtxW.
