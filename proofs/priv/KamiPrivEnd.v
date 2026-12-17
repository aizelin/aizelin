(** * T-priv sur toute exécution du processeur, depuis la mise sous tension (J8, lien Kami ↔ reset)

    [KamiRiscvStep.kamiStep_priv_sound] (T-priv) est un énoncé par pas : un pas de Kami, depuis un
    état relié à une machine privilégiée [(m, of_hw h, md)] avec [hw_rel] et [hw_ok h], correspond à
    zéro ou un pas de [run1] sur la plateforme privilégiée, quel que soit le fil de timer.  Ce fichier
    l'étend aux exécutions, comme [KamiRiscv.ksteps_sound] et [riscv_to_kamiImplProcessor] le font
    pour T-user :
    - [prelated] : relation entre un état de Kami (avec sa suite d'étiquettes) et une machine de la
      plateforme privilégiée ;
    - [prelated_init] : l'état initial du processeur Kami (registre [priv] à sa valeur par défaut)
      est relié à la machine de reset [s_reset] : pc 0, mode M, CSR [h_reset] tous nuls, registres
      [riscvRegsInit], mémoire [riscvMemInit memInit], adresses exécutables [kamiXAddrs] ;
      [s_reset_facts] : [hw_ok h_reset] et les registres 1 à 31 sont définis ;
    - [psteps_sound] : un invariant de la plateforme privilégiée conservé par tout pas, pour les deux
      valeurs du fil de timer, vaut le long de toute exécution de [proc] depuis la mise sous tension ;
    - [p4mm_priv_sound] : même chose pour le processeur pipeliné [p4mm] (celui qui est extrait en
      Verilog), par [proc_correct]. *)

Require Import Coq.micromega.Lia.
From Coq Require Import String.
Require Import Coq.ZArith.ZArith.
Require Import coqutil.Z.Lia.
Require Import Coq.Lists.List. Import ListNotations.
Require Import Kami.Lib.Word.
Require Import Kami.Ex.IsaRv32 riscv.Spec.Decode.
Require Import coqutil.Map.Interface.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.MetricPrimitives.
Require Import riscv.Spec.Machine.
Require Import riscv.Platform.Run.
Require Import riscv.Utility.MkMachineWidth.
Require Import riscv.Utility.Monads. Import MonadNotations.
Require Import coqutil.Datatypes.PropSet.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.FE310ExtSpec.

Require Import Kami.Syntax Kami.Semantics Kami.Tactics.
Require Import Kami.Ex.MemTypes Kami.Ex.SC Kami.Ex.SCMMInl Kami.Ex.SCMMInv.

Require Import processor.KamiProc.
Require Import processor.KamiRiscvStep.
Require Import processor.Consistency.
Require Import processor.KamiRiscv.
Require Import processor.CsrSpec processor.PrivPlatform.

Local Open Scope Z_scope.
Local Notation nwidth := (Z.to_nat width).
#[local] Existing Instance BW.

Section PrivEnd.
  Context {Registers: map.map Z word}
          {mem: map.map word byte}.

  Variable (instrMemSizeLg memSizeLg: Z).
  Hypotheses (Hinstr1: 3 <= instrMemSizeLg)
             (Hinstr2: instrMemSizeLg <= width - 2)
             (Hkmem1: 2 + instrMemSizeLg <= memSizeLg)
             (Hkmem2: memSizeLg <= width)
             (Hkmemdisj: memSizeLg <= 16).
  Local Notation Hinstr := (conj Hinstr1 Hinstr2).

  Variable (memInit: Vec (ConstT (Bit BitsPerByte)) (Z.to_nat memSizeLg)).

  Context (Registers_ok: map.ok Registers)
          (mem_ok: map.ok mem).

  Local Notation kamiProc := (KamiRiscvStep.kamiProc instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).
  Local Notation states_related :=
    (@KamiRiscvStep.states_related Registers mem instrMemSizeLg memSizeLg Hinstr1 Hinstr2).
  Local Notation kamiStep := (@KamiRiscvStep.kamiStep instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit).
  Local Notation PM := (@MPrivMachine _ _ mem Registers).

  (** ** Relation entre Kami et la plateforme privilégiée *)

  Inductive prelated: KState -> PM -> Prop :=
  | PRelated: forall km kt eventTrace rm h md x,
      Kami.Semantics.reachable km kamiProc ->
      states_related (km, eventTrace) rm ->
      FMap.M.find "priv"%string km = Some (existT _ (SyntaxKind rv32PrivK) x) ->
      hw_rel x h md -> @hw_ok 32 h ->
      KamiLabelSeqR kt eventTrace ->
      prelated (km, kt) (mkMPrivMachine rm (of_hw h) md).

  (** Un pas de la spécification privilégiée, pour les deux valeurs du fil de timer. *)
  Definition pstep (s: PM) (P: PM -> Prop) : Prop :=
    forall b, sat_step_irq b (run1 KamiRiscvStep.iset) s P.

  Inductive pkstep1: KState -> KState -> Prop :=
  | PKStep: forall (m1: KamiMachine) (t1: list LabelT) kupd klbl,
      Step kamiProc m1 kupd klbl ->
      pkstep1 (m1, t1) (FMap.M.union kupd m1, klbl :: t1).

  Lemma reachable_step m1 kupd klbl :
    Kami.Semantics.reachable m1 kamiProc -> Step kamiProc m1 kupd klbl ->
    Kami.Semantics.reachable (FMap.M.union kupd m1) kamiProc.
  Proof.
    intros [sigma H2] Hs. inversion H2. subst; clear H2.
    eexists. constructor. eapply Multi; eassumption.
  Qed.

  Theorem pkstep1_sound: forall ks1 ks2 s1 P,
      prelated ks1 s1 ->
      pkstep1 ks1 ks2 ->
      pstep s1 P ->
      prelated ks2 s1 \/ exists s2, prelated ks2 s2 /\ P s2.
  Proof.
    intros ks1 ks2 s1 P Hrel Hks Hcs.
    inversion Hrel as [km kt ev rm h md x Hreach Hsr Hpriv Hhw Hok Hseq]. subst.
    inversion Hks as [m1 t1 kupd klbl Hstep]. subst.
    clear Hrel Hks.
    destruct (KamiRiscvStep.kamiStep_priv_sound instrMemSizeLg memSizeLg Hinstr1 Hinstr2
                Hkmem1 Hkmem2 Hkmemdisj memInit Registers_ok mem_ok
                km (FMap.M.union kupd km) klbl rm ev P h md x Hreach
                (ex_intro _ kupd (conj Hstep eq_refl)) Hsr Hpriv Hhw Hok Hcs)
      as [(A1 & A2 & A3) | (rm2 & h2 & md2 & t & B1 & B2 & (x' & B3 & B4 & B5) & B6)].
    - left. econstructor.
      + exact (reachable_step km kupd klbl Hreach Hstep).
      + exact A1.
      + exact A3.
      + exact Hhw.
      + exact Hok.
      + exact (KamiSeqCons kt ev Hseq klbl [] (KamiSilent klbl A2)).
    - right. exists (mkMPrivMachine rm2 (of_hw h2) md2). split; [|exact B6].
      econstructor.
      + exact (reachable_step km kupd klbl Hreach Hstep).
      + exact B2.
      + exact B3.
      + exact B4.
      + exact B5.
      + exact (KamiSeqCons kt ev Hseq klbl t B1).
  Qed.

  (** ** Un invariant de la spécification vaut le long de toute exécution de Kami *)

  Inductive pksteps: KState -> KState -> Prop :=
  | PKSteps: forall m1 t1 m2 tNew,
      Multistep kamiProc m1 m2 tNew ->
      pksteps (m1, t1) (m2, tNew ++ t1).

  Theorem psteps_sound: forall (inv: PM -> Prop) ks1 s1,
      prelated ks1 s1 ->
      inv s1 ->
      (forall s, inv s -> pstep s inv) ->
      forall ks2, pksteps ks1 ks2 -> exists s2, prelated ks2 s2 /\ inv s2.
  Proof.
    intros inv ks1 s1 Hrel Hinv Hpres ks2 Hks.
    inversion Hks as [m1 t1 m2 tNew Hms]. subst. clear Hks.
    revert s1 t1 Hrel Hinv.
    induction Hms as [o1 o2 Heq | o a n Hms IH u l Hstep]; intros s1 t1 Hrel Hinv.
    - subst. exists s1. split; assumption.
    - destruct (IH s1 t1 Hrel Hinv) as (s2 & R2 & I2).
      destruct (pkstep1_sound _ _ s2 inv R2 (PKStep n (a ++ t1) u l Hstep) (Hpres s2 I2))
        as [R3 | (s3 & R3 & I3)].
      + exists s2. split; [exact R3 | exact I2].
      + exists s3. split; [exact R3 | exact I3].
  Qed.

  (** ** L'état de reset *)

  Definition h_reset : HW := mkHW 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0.

  Definition m_reset : MetricRiscvMachine :=
    {| getMachine :=
         {| RiscvMachine.getRegs := riscvRegsInit;
            RiscvMachine.getPc := Zmod.zero;
            RiscvMachine.getNextPc := 4;
            RiscvMachine.getMem := riscvMemInit memSizeLg memInit;
            RiscvMachine.getXAddrs := kamiXAddrs instrMemSizeLg;
            RiscvMachine.getLog := nil;
            RiscvMachine.getTrace := Some nil |};
       getMetrics := MetricLogging.EmptyMetricLog |}.

  Definition s_reset : PM := mkMPrivMachine m_reset (of_hw h_reset) Machine.

  Lemma hw_ok_reset : @hw_ok 32 h_reset.
  Proof.
    cbv [hw_ok h_reset u32 h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp
         h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
    repeat match goal with |- _ /\ _ => split end; first [reflexivity | left; reflexivity | lia].
  Qed.

  (** La machine de reset : pc 0, mode M, CSR valides, registres 1 à 31 définis. *)
  Lemma s_reset_facts :
    s_reset.(mpmode) = Machine /\ s_reset.(mpcsrs) = of_hw h_reset /\ @hw_ok 32 h_reset /\
    s_reset.(mpbase).(getMachine).(RiscvMachine.getPc) = Zmod.zero /\
    (forall reg, 0 < reg < 32 -> map.get s_reset.(mpbase).(getMachine).(RiscvMachine.getRegs) reg <> None).
  Proof.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact hw_ok_reset|].
    split; [reflexivity|]. exact (riscvRegsInit_sound Registers_ok).
  Qed.

  Lemma priv_init_rel :
    exists x,
      FMap.M.find "priv"%string
        (initRegs (getRegInits (proc Hinstr (kamiMemInit memSizeLg memInit) (kami_AbsMMIO (Z.to_N memSizeLg)))))
      = Some (existT _ (SyntaxKind rv32PrivK) x) /\
      hw_rel x h_reset Machine.
  Proof.
    eexists. split.
    - simpl. kregmap_red. reflexivity.
    - cbv [hw_rel]. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity.
  Qed.

  Theorem prelated_init :
    prelated (initRegs (getRegInits kamiProc), []) s_reset.
  Proof.
    destruct priv_init_rel as (x & Hx & Hrel).
    econstructor.
    - eapply Kami.SemFacts.reachable_init.
    - exact (states_related_init instrMemSizeLg memSizeLg Hinstr1 Hinstr2 Hkmem1 Hkmem2 Hkmemdisj
               memInit Registers_ok mem_ok).
    - exact Hx.
    - exact Hrel.
    - exact hw_ok_reset.
    - exact KamiSeqNil.
  Qed.

  (** ** Toute exécution du processeur depuis la mise sous tension *)

  (** Pour [proc] (le processeur à un étage dont [p4mm] est un raffinement) : si [inv] tient de la
      machine de reset et est conservé par tout pas de la spécification privilégiée, alors tout état
      atteint par Kami depuis la mise sous tension est relié à une machine qui satisfait [inv], et la
      suite des étiquettes de Kami se lit comme une trace d'événements MMIO. *)
  Theorem proc_priv_sound (inv: PM -> Prop) :
    inv s_reset ->
    (forall s, inv s -> pstep s inv) ->
    forall kt km, Multistep kamiProc (initRegs (getRegInits kamiProc)) km kt ->
    exists s, prelated (km, kt) s /\ inv s.
  Proof.
    intros H0 Hpres kt km Hms.
    pose proof (psteps_sound inv _ s_reset prelated_init H0 Hpres (km, kt ++ [])
                  (PKSteps _ [] km kt Hms)) as R.
    rewrite app_nil_r in R. exact R.
  Qed.

  Lemma prelated_trace km kt s :
    prelated (km, kt) s ->
    exists t, KamiLabelSeqR kt t /\ traces_related t s.(mpbase).(getMachine).(RiscvMachine.getLog).
  Proof.
    intros Hrel. inversion Hrel as [km' kt' ev rm h md x Hreach Hsr Hpriv Hhw Hok Hseq]. subst.
    exists ev. split; [exact Hseq|].
    inversion Hsr. subst. cbn. assumption.
  Qed.

  (** Pour le processeur pipeliné [p4mm] (extrait en Verilog) : toute trace de [p4mm] est, à
      équivalence d'étiquettes près, une trace de [proc], donc relevée par [proc_priv_sound]. *)
  Theorem p4mm_priv_sound (inv: PM -> Prop) :
    inv s_reset ->
    (forall s, inv s -> pstep s inv) ->
    forall (t: list LabelT) (mFinal: KamiImplMachine),
      Behavior (p4mm instrMemSizeLg memSizeLg Hinstr1 Hinstr2 memInit) mFinal t ->
      exists t' s, KamiLabelSeqR t t' /\ inv s /\
                   traces_related t' s.(mpbase).(getMachine).(RiscvMachine.getLog).
  Proof.
    intros H0 Hpres t mFinal Hb.
    pose proof (@proc_correct instrMemSizeLg memSizeLg Hinstr (kamiMemInit memSizeLg memInit)) as P.
    unfold traceRefines in P.
    specialize P with (1 := Hb).
    destruct P as (mFinal' & t' & B & E).
    inversion_clear B.
    destruct (proc_priv_sound inv H0 Hpres t' mFinal' HMultistepBeh) as (s & R & I).
    destruct (prelated_trace _ _ _ R) as (te & S & T).
    exists te, s. split; [|split; [exact I | exact T]].
    eapply equivalentLabelSeq_preserves_KamiLabelSeqR; eassumption.
  Qed.

End PrivEnd.
