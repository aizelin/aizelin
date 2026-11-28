(** * Interruptions, palier 3 : la phase utilisateur dans le pas permissif, avec l invariant [PC K s0].

    [UT_XSI_PC] : [UT_XSI_I] avec l invariant de nœud [PC K s0] (mêmes CSR et mode que le départ, [K] et les
    registres définis conservés), préservé par toutes les issues de tout pas du mode U ([KUserPC.run1_upc]).  Les
    obligations d interruption reçoivent donc [PC K s0 u] pour chaque nœud [u] de la dérivation. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr processor.KernelUnch.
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

Theorem UT_XSI_PC K mem0 xa0 s0 P Q :
  mpmode s0 = User -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 ->
  UT s0 P -> (forall t, P t -> runsTo XSI t Q) ->
  (forall u b, PC K s0 u -> Unch mem0 xa0 u -> irq_taken b u ->
     r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s0 Q.
Proof.
  intros Hm HK HU0 HUT Hc Hi.
  refine (UT_XSI_I (fun u => PC K s0 u /\ Unch mem0 xa0 u) s0 P Q HUT (conj (PC_refl K s0) HU0) _ Hc _).
  - intros u mid (Hpc & Hun) Hmu Hs.
    pose proof Hpc as (_ & Hcs & Hmd).
    pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) u (fun _ => mid) mid HK
                  (conj Hmu Hcs) Hs) as H2.
    pose proof (sat_unch (Hw := eq_refl) mem0 xa0 (run1 RV32IM : M unit) u _ _ Hun H2) as H3.
    unfold sat_step. eapply sat_weaken; [ | | exact H3 ].
    + intros r t ((Ht & Hp) & Hu). split; [exact Ht | left; exact (conj (PC_trans K _ _ _ Hpc Hp) Hu)].
    + intros t ((Ht & Hm' & _) & Hu). split; [exact Ht | right; exact Hm'].
  - intros u b _ (Hpc & Hun) Ht. exact (Hi u b Hpc Hun Ht).
Qed.

Lemma MieInv_irq_entry u : mpmode u = User -> MieInv (irq_entry u).
Proof.
  intros Hu. cbv [MieInv MieR irq_entry irq_final encodePrivMode]. cbn [mpcsrs mpmode r_mie r_mpp r_mpie]. rewrite Hu.
  intros _. split; [reflexivity | intros H; discriminate H].
Qed.

Lemma Unch_irq_entry mem0 xa0 u : Unch mem0 xa0 u -> Unch mem0 xa0 (irq_entry u).
Proof. destruct u as [[[r p n mm x l t] mc] cs md]. intros H. cbv [Unch UnchB irq_entry MinimalMMIO.updatePc RiscvMachine.withNextPc RiscvMachine.withPc] in H |- *. cbn in H |- *. exact H. Qed.

(** L'obligation d'interruption de [UT_XSI_PC] : l'entrée d'interruption mène, par un [RT] sûr, à [Q]. *)
Theorem irq_obligation K s0 PostU Q u :
  r_mtvm (mpcsrs s0) = 0 ->
  PC K s0 u -> Unch img_mem xs_img2 u -> mpmode s0 = User ->
  RT (irq_entry u) PostU ->
  (forall t, PostU t -> Unch img_mem xs_img2 t -> MieInv t -> runsTo XSI t Q) ->
  r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q.
Proof.
  intros Hmtv Hpc Hun Hm Hrt Hq.
  pose proof Hpc as (_ & Hcs & Hmd).
  split; [rewrite Hcs; exact Hmtv|].
  refine (RT_XSI _ _ _ Hrt (Unch_irq_entry _ _ _ Hun) (MieInv_irq_entry u (eq_trans Hmd Hm)) _).
  intros t Ht HU HI. exact (Hq t Ht HU HI).
Qed.

(** Une phase utilisateur ne modifie pas [K] : les états d'arrivée de la dérivation [UT] sont aussi en [BC K] de l'état initial. *)
Theorem UT_BC K s0 P :
  mpmode s0 = User -> HprotC K (mpcsrs s0) ->
  UT s0 P -> UT s0 (fun t => P t /\ BC K (getMachine (mpbase s0)) (getMachine (mpbase t))).
Proof.
  intros Hm HK H0.
  assert (G : forall s, PC K s0 s -> UT s P -> UT s (fun t => P t /\ BC K (getMachine (mpbase s0)) (getMachine (mpbase t)))).
  { intros s Hpc HUT. clear H0. revert Hpc. unfold UT in *.
    induction HUT as [s P HP | s P mid Hs Hmid IH]; intros Hpc.
    - apply runsToNonDet.runsToDone. exact (conj HP (proj1 Hpc)).
    - refine (runsToNonDet.runsToStep UStep s _ (fun t => mid t /\ (PC K s0 t \/ (mpmode t = Machine /\ BC K (getMachine (mpbase s0)) (getMachine (mpbase t))))) _ _).
      + destruct Hs as [Hu Hsat]. split; [exact Hu|].
        pose proof Hpc as (_ & Hcs & Hmd).
        pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) s (fun _ => mid) mid HK (conj Hu Hcs) Hsat) as H2.
        eapply sat_weaken; [ | | exact H2 ].
        * intros r t (Ht & Hp). split; [exact Ht | left; exact (PC_trans K _ _ _ Hpc Hp)].
        * intros t (Ht & Hm' & Hb). split; [exact Ht | right; exact (conj Hm' (BC_trans K _ _ _ (proj1 Hpc) Hb))].
      + intros t (Ht & [Hp | (Hmt & Hb)]).
        * exact (IH t Ht Hp).
        * apply runsToNonDet.runsToDone. exact (conj (UT_machine t P Hmt (Hmid t Ht)) Hb).
  }
  exact (G s0 (PC_refl K s0) H0).
Qed.
