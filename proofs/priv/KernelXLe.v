(** * A5 (iv) : plus d'adresses exécutables, mêmes issues.

    La machine du processeur Kami a pour adresses exécutables toute la mémoire d'instructions ([kamiXAddrs]), la
    machine de reset de [KFinalC.system_from_reset_C] seulement le code ([xs_img2]).  [XLe b0 b] : [b0] et [b] ne
    diffèrent que par les adresses exécutables, et celles de [b0] sont parmi celles de [b].  Toute issue d'un pas
    depuis [b0] a une issue correspondante depuis [b] (la lecture d'instruction ne demande que l'appartenance, un
    rangement retire les mêmes adresses des deux listes) : [sat_xle] pour la monade libre, [step_irq_xle] pour le
    pas de T-priv (avec interruption). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform processor.CsrSpec.
Import ListNotations.

Local Open Scope Z_scope.

Section XLe.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  Definition XLe (b0 b: RiscvMachine) : Prop :=
    b0 = withXAddrs (getXAddrs b0) b /\ incl (getXAddrs b0) (getXAddrs b).

  Lemma XLe_mk r p n m x0 x l t :
    incl x0 x -> XLe (mkRiscvMachine r p n m x0 l t) (mkRiscvMachine r p n m x l t).
  Proof. intros H. split; [reflexivity | exact H]. Qed.

  Lemma removeXAddr_mono (a: word) (x0 x: list word) : incl x0 x -> incl (removeXAddr a x0) (removeXAddr a x).
  Proof.
    intros H y Hy. unfold removeXAddr in *. apply filter_In in Hy as [Hy1 Hy2].
    apply filter_In. exact (conj (H y Hy1) Hy2).
  Qed.

  Lemma inv_mono n : forall (a: word) (x0 x: list word), incl x0 x -> incl (invalidateWrittenXAddrs n a x0) (invalidateWrittenXAddrs n a x).
  Proof.
    induction n as [|n IH]; intros a x0 x H; [exact H|].
    cbn [invalidateWrittenXAddrs]. apply removeXAddr_mono. exact (IH _ _ _ H).
  Qed.

  Lemma isXAddr4_mono (a: word) (x0 x: list word) : incl x0 x -> isXAddr4 a x0 -> isXAddr4 a x.
  Proof. intros H (A & B & C & D). exact (conj (H _ A) (conj (H _ B) (conj (H _ C) (H _ D)))). Qed.

  Ltac xle_close :=
    first
      [ (eexists; split; [ apply XLe_mk; repeat apply removeXAddr_mono; eassumption | eassumption ])
      | (eexists; split; [ apply XLe_mk; repeat apply removeXAddr_mono; eassumption | ]) ].

  Lemma interpret_action_xle a (b0 b: RiscvMachine) postF postA :
    XLe b0 b -> MinimalMMIO.interpret_action a b0 postF postA ->
    MinimalMMIO.interpret_action a b (fun r b' => exists b0', XLe b0' b' /\ postF r b0')
                                     (fun b' => exists b0', XLe b0' b' /\ postA b0').
  Proof.
    destruct b as [r p n m x l t]. intros [E Hinc] H. cbn [getXAddrs] in *.
    set (x0 := getXAddrs b0) in *. clearbody x0. subst b0.
    destruct a; cbn in H |- *; cbv [MinimalMMIO.store MinimalMMIO.nonmem_load MinimalMMIO.nonmem_store] in H |- *; cbn in H |- *.
    all: repeat match goal with
                | H: _ /\ _ |- _ => destruct H
                | H: context [match ?e with _ => _ end] |- _ => destruct e eqn:?
                end.
    all: try contradiction.
    all: try solve [ xle_close ].
    all: try solve [ split; [ intros Hf; apply (isXAddr4_mono _ _ _ Hinc); auto | xle_close ] ].
    all: try solve [ repeat split; try assumption; [ intros Hf; apply (isXAddr4_mono _ _ _ Hinc); auto | ];
                     intros v Hv; xle_close; eauto ].
    all: try solve [ refine (conj _ (conj _ (conj _ (conj _ _))));
                     [ intros Hf; apply (isXAddr4_mono _ _ _ Hinc); auto
                     | assumption | assumption | assumption
                     | intros v Hv; eexists; split; [ apply XLe_mk; eassumption | eauto ] ] ].
    all: try solve [ refine (conj _ (conj _ _)); [ assumption | assumption | xle_close ] ].
    all: try solve [ refine (conj _ (conj _ _)); [ assumption | assumption | ];
                     eexists; split; [ apply XLe_mk; repeat apply removeXAddr_mono; eassumption | eassumption ] ].
  Qed.

  Definition XLeP (s0 s: PrivMachine) : Prop :=
    XLe (pbase s0) (pbase s) /\ pcsrs s0 = pcsrs s /\ pmode s0 = pmode s.

  Lemma interpret_priv_xle a (s0 s: PrivMachine) postF postA :
    XLeP s0 s -> interpret_priv a s0 postF postA ->
    interpret_priv a s (fun r s' => exists s0', XLeP s0' s' /\ postF r s0')
                       (fun s' => exists s0', XLeP s0' s' /\ postA s0').
  Proof.
    destruct s0 as [b0 cs md], s as [b cs' md']. intros (Hx & Hc & Hm) H. cbn [pbase pcsrs pmode] in *. subst cs' md'.
    destruct Hx as [E Hinc].
    destruct a; cbn [interpret_priv pcsrs pmode pbase] in H |- *;
      try first
        [ (destruct (regs_get cs _); [ | contradiction ];
           eexists; split; [ | exact H ]; refine (conj (conj E Hinc) (conj eq_refl eq_refl)))
        | (destruct (regs_set cs _ _); [ | contradiction ];
           eexists; split; [ | exact H ]; refine (conj (conj E Hinc) (conj eq_refl eq_refl)))
        | (eexists; split; [ | exact H ]; refine (conj (conj E Hinc) (conj eq_refl eq_refl)))
        | (destruct H as [Hok H]; refine (conj Hok _); eexists; split; [ | exact H ];
           cbv [finalize_trap]; cbn [pbase pcsrs pmode];
           refine (conj _ (conj eq_refl eq_refl)); rewrite E; destruct b; split; [ reflexivity | exact Hinc ])
        | (destruct (pmp_gate _ cs md _ _ _);
           [ (eapply interpret_action_weaken_post; [ | | exact (interpret_action_xle _ _ _ _ _ (conj E Hinc) H) ];
              [ intros r b' (b0' & Hl & Hp); exists (withBase b0' (mkPrivMachine b0 cs md));
                refine (conj (conj Hl (conj eq_refl eq_refl)) Hp)
              | intros b' (b0' & Hl & Hp); exists (withBase b0' (mkPrivMachine b0 cs md));
                refine (conj (conj Hl (conj eq_refl eq_refl)) Hp) ])
           | (eexists; split; [ | exact H ]; rewrite E; destruct b; cbv [pmp_fault]; cbn [pbase pcsrs pmode];
              refine (conj _ (conj _ eq_refl)); [ split; [ reflexivity | exact Hinc ] | reflexivity ]) ])
        | (eapply interpret_action_weaken_post; [ | | exact (interpret_action_xle _ _ _ _ _ (conj E Hinc) H) ];
           [ intros r b' (b0' & Hl & Hp); exists (withBase b0' (mkPrivMachine b0 cs md));
             refine (conj (conj Hl (conj eq_refl eq_refl)) Hp)
           | intros b' (b0' & Hl & Hp); exists (withBase b0' (mkPrivMachine b0 cs md));
             refine (conj (conj Hl (conj eq_refl eq_refl)) Hp) ]) ].
  Qed.

  Definition XLeM (s0 s: MPrivMachine) : Prop :=
    XLe (getMachine (mpbase s0)) (getMachine (mpbase s)) /\ getMetrics (mpbase s0) = getMetrics (mpbase s) /\
    mpcsrs s0 = mpcsrs s /\ mpmode s0 = mpmode s.

  Lemma sat_xle {A} (m: M A) :
    forall (s0 s: MPrivMachine) (PF: A -> MPrivMachine -> Prop) PA,
    XLeM s0 s -> mcomp_sat_priv m s0 PF PA ->
    mcomp_sat_priv m s (fun r s' => exists s0', XLeM s0' s' /\ PF r s0') (fun s' => exists s0', XLeM s0' s' /\ PA s0').
  Proof.
    induction m as [a k IH | x]; intros s0 s PF PA Hl H.
    - cbv [mcomp_sat_priv free.interpret] in H |- *.
      cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *.
      destruct Hl as (Hx & Hmc & Hc & Hm).
      assert (HP : XLeP (mkPrivMachine (getMachine (mpbase s0)) (mpcsrs s0) (mpmode s0))
                        (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)))
        by exact (conj Hx (conj Hc Hm)).
      eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact (interpret_priv_xle _ _ _ _ _ HP H) ].
      + intros r p (p0 & (Hx' & Hc' & Hm') & Hk).
        assert (HM : XLeM (rewrap a s0 p0) (rewrap a s p)).
        { cbv [rewrap]. cbn [mpbase getMachine getMetrics mpcsrs mpmode]. rewrite Hmc.
          exact (conj Hx' (conj eq_refl (conj Hc' Hm'))). }
        exact (IH r (rewrap a s0 p0) (rewrap a s p) PF PA HM Hk).
      + intros p (p0 & (Hx' & Hc' & Hm') & Hp). exists (rewrap a s0 p0). split; [ | exact Hp ].
        cbv [rewrap]. cbn [mpbase getMachine getMetrics mpcsrs mpmode]. rewrite Hmc.
        exact (conj Hx' (conj eq_refl (conj Hc' Hm'))).
    - exists s0. exact (conj Hl H).
  Qed.

  (** Le pas de T-priv, avec le fil de timer [b]. *)
  Lemma step_irq_xle (bt: bool) (m: M unit) (s0 s: MPrivMachine) (P: MPrivMachine -> Prop) :
    XLeM s0 s -> sat_step_irq bt m s0 P -> sat_step_irq bt m s (fun s' => exists s0', XLeM s0' s' /\ P s0').
  Proof.
    intros Hl (Hirq & Hs). destruct Hl as (Hx & Hmc & Hc & Hm) eqn:Hl0.
    split.
    - intros Ht. unfold irq_taken in Ht. rewrite <- Hc, <- Hm in Ht. destruct (Hirq Ht) as [Hv HP].
      rewrite <- Hc. split; [exact Hv|]. exists (irq_entry s0). split; [ | exact HP ].
      destruct s0 as [ [b0 mc0] cs0 md0], s as [ [b mc] cs md]. cbn [mpbase getMachine getMetrics mpcsrs mpmode] in *.
      subst mc0 cs0 md0. destruct Hx as [E Hinc]. rewrite E.
      cbv [irq_entry]. cbn [mpbase getMachine getMetrics mpcsrs mpmode].
      destruct b. cbn in *. refine (conj _ (conj eq_refl (conj eq_refl eq_refl))). split; [reflexivity | exact Hinc].
    - unfold sat_step in *. exact (sat_xle m s0 s (fun _ => P) P Hl Hs).
  Qed.
End XLe.
