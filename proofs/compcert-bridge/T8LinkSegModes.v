(** * T8 : le mode des états intermédiaires d'un segment [runN] (version générique)

    [ModeChain md n mp] : tout état atteint depuis [mp] en [k < n] pas ([det_run … (runN k)]) est en mode [md].
    [chain_one] : un pas depuis un état de mode [md] ; [chain_seq] : concaténation de deux segments [runN] ;
    [runN_split] : un [runN (n + j)] déterministe passe par un état intermédiaire unique.
    T8LinkSegModesC en déduit l'hypothèse d'[ecall_link_prod] (états [DetSteps XS] en mode User). *)
From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6 t8.T8LinkPriv7 t8.T8LinkPriv9.
Import ListNotations.

Local Arguments det_run : simpl never.

Section Chain.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.

  Definition ModeChain (md : PrivMode) (n : nat) (mp : MPrivMachine) : Prop :=
    forall k m, (k < n)%nat -> det_run interp_action_priv (runN k) mp tt m -> mpmode m = md.

  Lemma chain_zero md mp : ModeChain md 0 mp.
  Proof. intros k m Hk. lia. Qed.

  Lemma chain_one md (mp : MPrivMachine) : mpmode mp = md -> ModeChain md 1 mp.
  Proof.
    intros H k m Hk D. assert (k = 0%nat) by lia. subst k.
    unfold det_run in D. cbn in D. destruct D as [_ E]. rewrite <- E. exact H.
  Qed.

  Lemma runN_split n : forall j (mp m : MPrivMachine), det_run interp_action_priv (runN (n + j)) mp tt m ->
    exists b, det_run interp_action_priv (runN n) mp tt b /\ det_run interp_action_priv (runN j) b tt m.
  Proof.
    induction n as [|n IH]; intros j mp m H.
    - exists mp. split; [|exact H]. unfold det_run. cbn. split; reflexivity.
    - cbn [Nat.add runN] in H. destruct (det_run_inv _ _ mp tt m H) as ([] & mp1 & Hd1 & H2).
      destruct (IH j mp1 m H2) as (b & D1 & D2). exists b. split; [|exact D2].
      cbn [runN]. apply det_run_bind. exists tt, mp1. split; assumption.
  Qed.

  Lemma chain_seq md n m (mp mp1 : MPrivMachine) :
    det_run interp_action_priv (runN n) mp tt mp1 -> ModeChain md n mp -> ModeChain md m mp1 -> ModeChain md (n + m) mp.
  Proof.
    intros D H1 H2 k m0 Hk Dk.
    destruct (Nat.lt_ge_cases k n) as [Hlt | Hge].
    - exact (H1 k m0 Hlt Dk).
    - replace k with (n + (k - n))%nat in Dk by lia.
      destruct (runN_split n (k - n) mp m0 Dk) as (b & D1 & D2).
      destruct (det_run_unique _ mp tt b tt mp1 D1 D) as [_ ->].
      exact (H2 (k - n)%nat m0 ltac:(lia) D2).
  Qed.
End Chain.

Print Assumptions chain_seq.
