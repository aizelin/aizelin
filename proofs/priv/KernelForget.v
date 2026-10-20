(** * J6 : oubli de la trace de fuite.

    Dans riscv-coq la trace de fuite est le champ [getTrace : option _] de la machine, et
    [leakage_of_instr] renvoie [None] pour toute instruction CSR : après le moindre [csrr]/[csrw] la
    trace est [None] pour toujours.  Or [compiler_correct] exige [getTrace = Some _] au départ.
    Ce fichier montre que l'exécution ne dépend pas de la trace : pour toute postcondition [P],
    si [runsTo m P] (sur la plateforme de base, métriques comprises) alors [runsTo (forget m) P']
    où [forget] met la trace à [None] et [P'] est [P] à l'oubli de la trace près.  Cela permet
    d'appliquer le théorème du compilateur au noyau lancé derrière [trap_entry]. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.MkMachineWidth.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Import ListNotations.

Local Open Scope Z_scope.

Section Forget.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  Definition forgetM (m: RiscvMachine) : RiscvMachine :=
    let 'mkRiscvMachine r p n me x l t := m in mkRiscvMachine r p n me x l None.

  Definition forget (m: MetricRiscvMachine) : MetricRiscvMachine :=
    mkMetricRiscvMachine (forgetM (getMachine m)) (getMetrics m).

  Lemma store_forget n ctxid a v (mach : RiscvMachine) (post : RiscvMachine -> Prop) :
    store n ctxid a v mach post ->
    store n ctxid a v (forgetM mach) (fun m' => exists m0, post m0 /\ m' = forgetM m0).
  Proof.
    destruct mach as [r p nn me x l t]. unfold store, nonmem_store. cbn [forgetM getMem getXAddrs getLog].
    destruct (Memory.store_bytes n me a v) as [m1|].
    - intros H. cbv beta. eexists. split; [exact H|reflexivity].
    - intros (Ha & Hb & Hc). refine (conj Ha (conj Hb _)). cbv beta. eexists. split; [exact Hc|reflexivity].
  Qed.

  Lemma interpret_action_forget (a : riscv_primitive) (mach : RiscvMachine)
    (postF : primitive_result a -> RiscvMachine -> Prop) :
    interpret_action a mach postF (fun _ => False) ->
    interpret_action a (forgetM mach)
      (fun r m' => exists m0, postF r m0 /\ m' = forgetM m0) (fun _ => False).
  Proof.
    destruct mach as [r p n me x l t].
    destruct a; cbn; intros H; try contradiction; try (eexists; split; [exact H|reflexivity]).
    (* chargements *)
    1-4: (destruct H as [H1 H2]; split; [exact H1|]; revert H2;
          match goal with |- context [Memory.load_Z _ _ ?n] => destruct (Memory.load_Z me z n) as [zz|] end; cbn;
          [ intros H2; eexists; split; [exact H2|reflexivity]
          | unfold nonmem_load; intros (Ha & Hb & Hc & Hd);
            refine (conj Ha (conj Hb (conj Hc _))); intros v Hv;
            eexists; split; [exact (Hd v Hv)|reflexivity] ]).
    (* rangements *)
    1-4: (cbn; exact (store_forget _ _ _ _ _ _ H)).
    (* événement de fuite *)
    eexists; split; [exact H|]. destruct o; reflexivity.
  Qed.

  Lemma interp_action_forget (a : action) (mm : MetricRiscvMachine)
    (post : result a -> MetricRiscvMachine -> Prop) :
    MetricMinimalMMIO.interp_action a mm post ->
    MetricMinimalMMIO.interp_action a (forget mm) (fun r m' => exists m0, post r m0 /\ m' = forget m0).
  Proof.
    destruct mm as [mach mc]. cbv [MetricMinimalMMIO.interp_action forget]. cbn [getMachine getMetrics].
    intros H. apply interpret_action_forget in H.
    refine (MinimalMMIO.interpret_action_weaken_post _ _ _ _ _ _ _ _ H).
    - intros r s (m0 & Hm0 & ->). cbv beta. exists (mkMetricRiscvMachine m0 (fst a mc)). split; [exact Hm0|reflexivity].
    - intros s Hs. exact Hs.
  Qed.

  Lemma interp_forget {T} (c : M T) :
    forall s post, free.interp MetricMinimalMMIO.interp_action c s post ->
      free.interp MetricMinimalMMIO.interp_action c (forget s) (fun r s' => exists s0, post r s0 /\ s' = forget s0).
  Proof.
    induction c as [a k IH | x]; intros s post Hi.
    - unfold free.interp in Hi |- *; cbn [free.interp_fix free.interp_body] in Hi |- *.
      apply interp_action_forget in Hi.
      refine (MetricMinimalMMIO.interp_action_weaken_post _ _ _ _ _ Hi).
      intros r s' (s0 & Hs0 & ->). exact (IH r s0 post Hs0).
    - unfold free.interp in Hi |- *; cbn [free.interp_fix free.interp_body] in Hi |- *; cbv beta.
      exists s. split; [exact Hi|reflexivity].
  Qed.

  Definition step_run1 : MetricRiscvMachine -> (MetricRiscvMachine -> Prop) -> Prop :=
    fun b mid => free.interp MetricMinimalMMIO.interp_action (run1 RV32IM : M unit) b (fun _ => mid).

  (** Oubli de la trace : l'exécution de la plateforme de base ne dépend pas de [getTrace]. *)
  Lemma runsTo_forget (P : MetricRiscvMachine -> Prop) (m : MetricRiscvMachine) :
    runsToNonDet.runsTo step_run1 m P ->
    runsToNonDet.runsTo step_run1 (forget m) (fun m' => exists m0, P m0 /\ m' = forget m0).
  Proof.
    intros H. induction H as [m0 P0 HP | m0 P0 mid Hstep Hmid IH].
    - apply runsToNonDet.runsToDone. refine (ex_intro _ _ (conj HP _)). reflexivity.
    - eapply runsToNonDet.runsToStep.
      + exact (interp_forget _ _ _ Hstep).
      + intros mid' (s0 & Hs0 & ->). exact (IH s0 Hs0).
  Qed.
End Forget.
