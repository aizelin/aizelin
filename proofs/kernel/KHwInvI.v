(** * Interruptions, palier 3 : le pas permissif ([sat_step_irq]) et les morceaux [RT] et [UT].

    [XSI s mid] : pour toute valeur du fil du minuteur, un pas de la machine privilégiée (instruction normale, trap
    ou entrée d'interruption) mène dans [mid].
    - [RT_XSI] : un [RT] (pas du mode M, sans trap) depuis un état qui vérifie [MieInv] et [Unch] est un [runsTo XSI] :
      en mode M, [MIE = 0], aucune interruption n'est prise ([irq_not_taken_M]) ; [MieInv] et [Unch] sont conservés
      ([run1_mie], [fetchokm_of_unch], [sat_unch]).
    - [UT_XSI] : un [UT] (pas du mode U) est un [runsTo XSI], pourvu que depuis tout état de la dérivation une
      interruption mène au but ; tout état intermédiaire d'une dérivation [UT] vérifie lui-même [UT]. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelUserCsr.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Le pas permissif, pour les deux valeurs du fil du minuteur. *)
Definition XSI (s : MPrivMachine) (mid : MPrivMachine -> Prop) : Prop :=
  forall b, sat_step_irq b (run1 RV32IM : M unit) s mid.

Lemma irq_not_taken_M b s : mpmode s = Machine -> MieInv s -> ~ irq_taken b s.
Proof.
  intros Hm HI [Hp Hmd]. destruct (HI Hm) as [H0 _].
  destruct Hmd as [Hu | [_ H1]]; [rewrite Hm in Hu; discriminate Hu | rewrite H0 in H1; discriminate H1].
Qed.

Theorem RT_XSI s P Q :
  RT s P -> Unch img_mem xs_img2 s -> MieInv s ->
  (forall t, P t -> Unch img_mem xs_img2 t -> MieInv t -> runsTo XSI t Q) -> runsTo XSI s Q.
Proof.
  unfold RT. intros H. induction H as [s P HP | s P mid Hs Hmid IH]; intros HU HI Hc.
  - exact (Hc s HP HU HI).
  - destruct Hs as [Hmd Hs].
    pose proof (run1_mie (Hw := eq_refl) s mid (fetchokm_of_unch s HU) HI Hs) as H1.
    pose proof (sat_unch (Hw := eq_refl) img_mem xs_img2 _ s _ _ HU H1) as H2.
    apply (runsToStep _ _ _ (fun t => (mid t /\ MieInv t) /\ Unch img_mem xs_img2 t)).
    + intros b. split.
      * intros Ht. exfalso. exact (irq_not_taken_M b s Hmd HI Ht).
      * unfold sat_step. eapply sat_weaken; [ | | exact H2];
          [ intros r t Ht; exact Ht | intros t (Hf & _); contradiction ].
    + intros t ((Hm & HIt) & HUt). exact (IH t Hm HUt HIt Hc).
Qed.

Theorem UT_XSI s P Q :
  UT s P ->
  (forall t, P t -> runsTo XSI t Q) ->
  (forall u b, UT u P -> mpmode u = User -> irq_taken b u ->
     r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s Q.
Proof.
  unfold UT. intros H. induction H as [s P HP | s P mid Hs Hmid IH]; intros Hc Hi.
  - exact (Hc s HP).
  - pose proof (runsToStep _ _ _ mid Hs Hmid) as HUs.
    destruct Hs as [Hmd Hs].
    apply (runsToStep _ _ _ (fun t => mid t \/ (exists b, irq_taken b s /\ t = irq_entry s))).
    + intros b. split.
      * intros Ht. destruct (Hi s b HUs Hmd Ht) as [Hv _]. split; [exact Hv|].
        right. exists b. split; [exact Ht | reflexivity].
      * unfold sat_step. eapply sat_weaken; [ | | exact Hs ];
          [ intros r t Ht; left; exact Ht | intros t Ht; left; exact Ht ].
    + intros t [Hm | (b & Ht & ->)].
      * exact (IH t Hm Hc Hi).
      * exact (proj2 (Hi s b HUs Hmd Ht)).
Qed.

(** Avec les CSR suivis : tout état U de la dérivation a les CSR [C] du départ ([KernelUserCsr.run1_ucsr]). *)
Theorem UT_XSI_C C s P Q :
  UT s P -> UInv C s ->
  (forall t, P t -> runsTo XSI t Q) ->
  (forall u b, UT u P -> UInv C u -> irq_taken b u ->
     r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s Q.
Proof.
  unfold UT. intros H. induction H as [s P HP | s P mid Hs Hmid IH]; intros HI Hc Hi.
  - exact (Hc s HP).
  - pose proof (runsToStep _ _ _ mid Hs Hmid) as HUs.
    destruct Hs as [Hmd Hs].
    pose proof (run1_ucsr (Hw := eq_refl) C s _ _ HI Hs) as H2.
    apply (runsToStep _ _ _ (fun t => (mid t /\ (UInv C t \/ mpmode t = Machine)) \/
                                      (exists b, irq_taken b s /\ t = irq_entry s))).
    + intros b. split.
      * intros Ht. destruct (Hi s b HUs HI Ht) as [Hv _]. split; [exact Hv|].
        right. exists b. split; [exact Ht | reflexivity].
      * unfold sat_step. eapply sat_weaken; [ | | exact H2 ];
          [ intros r t (Ht & Hu); left; split; [exact Ht | left; exact Hu]
          | intros t (Ht & Hm); left; split; [exact Ht | right; exact Hm] ].
    + intros t [(Hm & [Hu | Hmach]) | (b & Ht & ->)].
      * exact (IH t Hm Hu Hc Hi).
      * exact (Hc t (UT_machine t P Hmach (Hmid t Hm))).
      * exact (proj2 (Hi s b HUs HI Ht)).
Qed.

(** Avec un invariant de nœud quelconque [Inv] (par exemple [PC K s0 /\ ValidB]) : [Hstep] dit que tout pas du mode U
    depuis un état [Inv], pour toutes ses issues, aboutit à un état [Inv] ou en mode M.  [UT_XSI_C] est le cas
    [Inv := UInv C] ([run1_ucsr]). *)
Theorem UT_XSI_I (Inv : MPrivMachine -> Prop) s P Q :
  UT s P -> Inv s ->
  (forall u mid, Inv u -> mpmode u = User -> sat_step (run1 RV32IM : M unit) u mid ->
     sat_step (run1 RV32IM : M unit) u (fun t => mid t /\ (Inv t \/ mpmode t = Machine))) ->
  (forall t, P t -> runsTo XSI t Q) ->
  (forall u b, UT u P -> Inv u -> irq_taken b u ->
     r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s Q.
Proof.
  unfold UT. intros H. induction H as [s P HP | s P mid Hs Hmid IH]; intros HI Hstep Hc Hi.
  - exact (Hc s HP).
  - pose proof (runsToStep _ _ _ mid Hs Hmid) as HUs.
    destruct Hs as [Hmd Hs].
    pose proof (Hstep s mid HI Hmd Hs) as H2.
    apply (runsToStep _ _ _ (fun t => (mid t /\ (Inv t \/ mpmode t = Machine)) \/
                                      (exists b, irq_taken b s /\ t = irq_entry s))).
    + intros b. split.
      * intros Ht. destruct (Hi s b HUs HI Ht) as [Hv _]. split; [exact Hv|].
        right. exists b. split; [exact Ht | reflexivity].
      * unfold sat_step. eapply sat_weaken; [ | | exact H2 ];
          [ intros r t Ht; left; exact Ht | intros t Ht; left; exact Ht ].
    + intros t [(Hm & [Hu | Hmach]) | (b & Ht & ->)].
      * exact (IH t Hm Hu Hstep Hc Hi).
      * exact (Hc t (UT_machine t P Hmach (Hmid t Hm))).
      * exact (proj2 (Hi s b HUs HI Ht)).
Qed.
