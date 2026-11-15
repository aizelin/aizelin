(** * T14 lot 4 : conjonction de deux sûretés d'une phase utilisateur, trap comprise.

    [KernelRT.mcomp_sat_priv_and] ne vaut que sans trap ([postA = False]).  On la reprend avec deux postconditions de
    fin anticipée, puis on en tire : deux preuves [UStep] d'un même état (l'une avec compte, l'autre sans) se
    conjuguent en une preuve avec compte, pourvu que leurs états d'arrivée soient en mode machine (où [UStep] ne fait
    plus de pas).  Aucun axiome. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.CsrSpec.
Require Import processor.PrivPlatform.
Require Import processor.Transfer.
Require Import processor.KernelPhase.
Require Import processor.KernelCount.

Local Open Scope Z_scope.

Section KernelAnd.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Lemma interpret_action_and2 a (mach: RiscvMachine) (P1 P2: _ -> RiscvMachine -> Prop) (A1 A2: RiscvMachine -> Prop) :
    MinimalMMIO.interpret_action a mach P1 A1 ->
    MinimalMMIO.interpret_action a mach P2 A2 ->
    MinimalMMIO.interpret_action a mach (fun r m => P1 r m /\ P2 r m) (fun m => A1 m /\ A2 m).
  Proof.
    intros H1 H2.
    destruct a; cbn [MinimalMMIO.interpret_action] in *;
      first [ exact (conj H1 H2)
            | exact (load_and _ _ _ _ _ _ H1 H2)
            | exact (store_and _ _ _ _ _ _ _ H1 H2)
            | contradiction ].
  Qed.

  Lemma interpret_priv_and2 a s (P1 P2: primitive_result a -> PrivMachine -> Prop) (A1 A2: PrivMachine -> Prop) :
    interpret_priv a s P1 A1 -> interpret_priv a s P2 A2 ->
    interpret_priv a s (fun r p => P1 r p /\ P2 r p) (fun p => A1 p /\ A2 p).
  Proof.
    intros H1 H2.
    destruct a; cbn [interpret_priv] in *;
      first
        [ exact (conj H1 H2)
        | (destruct (regs_get _ _); [exact (conj H1 H2) | contradiction])
        | (destruct (regs_set _ _ _); [exact (conj H1 H2) | contradiction])
        | (destruct H1 as [Hk H1]; destruct H2 as [_ H2]; exact (conj Hk (conj H1 H2)))
        | (match goal with
           | H: context [if pmp_gate ?a ?b ?c ?d ?e ?f then _ else _] |- _ =>
               destruct (pmp_gate a b c d e f);
               [ exact (interpret_action_and2 _ _ _ _ _ _ H1 H2) | exact (conj H1 H2) ]
           end)
        | exact (interpret_action_and2 _ _ _ _ _ _ H1 H2) ].
  Qed.

  Lemma mcomp_sat_priv_and2 {A} (m: M A) s (P1 P2: A -> MPrivMachine -> Prop) (A1 A2: MPrivMachine -> Prop) :
    mcomp_sat_priv m s P1 A1 -> mcomp_sat_priv m s P2 A2 ->
    mcomp_sat_priv m s (fun r s' => P1 r s' /\ P2 r s') (fun s' => A1 s' /\ A2 s').
  Proof.
    revert s. induction m as [a k IH | x]; intros s H1 H2.
    - cbv [mcomp_sat_priv free.interpret] in *.
      cbn [free.interpret_fix free.interpret_body] in *.
      cbv [interp_action_priv] in *.
      eapply interpret_priv_and2 in H2; [|exact H1].
      eapply interpret_priv_weaken_post; [| | exact H2]; cbn.
      + intros r p [B1 B2]. exact (IH r _ B1 B2).
      + intros p Hf. exact Hf.
    - exact (conj H1 H2).
  Qed.

  Lemma UStep_and s mid1 mid2 :
    UStep s mid1 -> UStep s mid2 -> UStep s (fun t => mid1 t /\ mid2 t).
  Proof.
    intros (Hu & H1) (_ & H2). split; [exact Hu|].
    exact (mcomp_sat_priv_and2 _ _ _ _ _ _ H1 H2).
  Qed.

  (** Une preuve avec compte et une preuve sans compte, vers des états en mode machine, se conjuguent. *)
  Theorem runsToN_and_UT n s P1 P2 :
    (forall t, P1 t -> mpmode t = Machine) -> (forall t, P2 t -> mpmode t = Machine) ->
    runsToN UStep n s P1 -> UT s P2 ->
    runsToN UStep n s (fun t => P1 t /\ P2 t).
  Proof.
    intros HM1 HM2 H1. revert P2 HM2.
    induction H1 as [n s P1' HP1 | n s P1' mid Hs1 Hmid1 IH]; intros P2 HM2 H2.
    - apply rtnDone. exact (conj HP1 (UT_machine s P2 (HM1 _ HP1) H2)).
    - unfold UT in H2. destruct H2 as [HP2 | mid2 Hs2 Hmid2].
      + exfalso. destruct Hs1 as [Hu _]. rewrite (HM2 _ HP2) in Hu. discriminate Hu.
      + refine (rtnStep _ _ _ _ (fun t => mid t /\ mid2 t) (UStep_and _ _ _ Hs1 Hs2) _).
        intros s' (Hm1 & Hm2). exact (IH s' Hm1 HM1 P2 HM2 (Hmid2 s' Hm2)).
  Qed.
End KernelAnd.
