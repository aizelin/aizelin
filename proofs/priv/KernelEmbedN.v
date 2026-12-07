(** * T14 lot 3c : plongement d'une exécution comptée du noyau compilé dans la plateforme privilégiée.

    Pendant compté de [KernelRT.RT_embed] : un [runsToN] de bedrock2 sur [MetricMinimalMMIO] (au plus [n] pas, par exemple
    celui que donnera [compiler_correct_wp] avec une borne de coût) devient un [runsToN RTstep] de même compte sur la
    plateforme privilégiée, pourvu que la PMP permette tout accès.  Aucun axiome propre. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.FreeMonad.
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
Require Import processor.KernelRT.
Require Import processor.KernelCount.

Local Open Scope Z_scope.

Section KernelEmbedN.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Lemma RTN_embed cs md (Q: MPrivMachine -> Prop) (P: MetricRiscvMachine -> Prop) b n m :
    md = Machine ->
    (forall src at_ x k, pmp_gate src cs md at_ x k = true) ->
    runsToN (fun (b: MetricRiscvMachine) (mid: MetricRiscvMachine -> Prop) =>
               free.interp interp_action (run1 RV32IM : M unit) b (fun _ => mid)) n b P ->
    (forall b', P b' -> runsToN RTstep m (mkMPrivMachine b' cs md) Q) ->
    runsToN RTstep (n + m) (mkMPrivMachine b cs md) Q.
  Proof.
    intros Hmd Hpmp H HP. induction H as [n0 b0 P0 Hb | n0 b0 P0 midset Hs Hm IH].
    - exact (runsToN_mono _ m (n0 + m) _ Q ltac:(lia) (HP _ Hb)).
    - cbn [Nat.add].
      refine (rtnStep _ (n0 + m) _ Q (fun s' => exists b', s' = mkMPrivMachine b' cs md /\ midset b') _ _).
      + split; [exact Hmd|]. eapply mcomp_sat_embed; [exact Hpmp | | exact Hs].
        intros r b' Hb'. exists b'. split; [reflexivity | exact Hb'].
      + intros s' (b' & -> & Hb'). exact (IH b' Hb' HP).
  Qed.
End KernelEmbedN.
