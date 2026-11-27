(** * T14 lot 3a : cadre et enfouissement comptés pour le noyau compilé.

    Pendants comptés de [KernelFrame.RT_frame] et de [KernelGateImg.RT_embed_restricted] : un [runsToN] de la
    plateforme de base sur la machine restreinte à l'empreinte du noyau (le compte de [KernelCountRun.cstep_counted])
    donne un [runsToN RTstep] sur la machine complète, à compte égal, puis [m] pas de plus pour la suite.
    Aucun axiome (hérités de [KernelCountRun]). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Machine riscv.Spec.Decode.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.Run.
Require Import processor.PrivPlatform.
Require Import processor.PmpSpec.
Require Import processor.CsrSpec.
Require Import processor.KernelRT.
Require Import processor.KernelEmbedS.
Require Import processor.KernelFrame.
Require Import processor.KernelGateImg processor.KernelUProd processor.KernelPmpProc.
Require Import riscv.Utility.runsToNonDet.
Require Import processor.KernelCount.
Require Import processor.KernelCountRun.

Local Open Scope Z_scope.

Section FrameCount.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Lemma RTN_frame S m2 (Q: MPrivMachine -> Prop) n (s: MPrivMachine) :
    Fr S m2 -> dom_in S (getMachine (mpbase s)) -> runsToN RTstep n s Q ->
    runsToN RTstep n (extMP m2 s) (fun s'' => exists s', Q s' /\ s'' = extMP m2 s').
  Proof.
    intros Hf Hd H. revert Hd.
    induction H as [n0 s0 P0 Hq | n0 s0 P0 midset Hs Hm IH]; intros Hd.
    - apply rtnDone. exists s0. split; [exact Hq|reflexivity].
    - refine (rtnStep RTstep n0 _ _ (fun s'' => exists s', midset s' /\ s'' = extMP m2 s' /\ dom_in S (getMachine (mpbase s'))) _ _).
      + cbv [RTstep] in Hs |- *. destruct Hs as [Hmd Hs]. split; [exact Hmd|].
        exact (mcomp_sat_priv_frame (run1 RV32IM : M unit) S m2 s0 (fun _ => midset) Hf Hd Hs).
      + intros s'' (s' & Hs' & -> & Hd'). exact (IH s' Hs' Hd').
  Qed.
End FrameCount.

Section RestrictedCount.
  Local Notation word := (bits 32).
  Context {BW: Bitwidth 32} {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Local Existing Instance FE310_mmio.
  Local Notation M := (free action result).

  Lemma RTN_embed_restricted (h: HW) (b0: MetricRiscvMachine) (m2: Mem) (Q: MPrivMachine -> Prop)
        (P: MetricRiscvMachine -> Prop) n m :
    PmpAny h -> h.(h_mprv) = 0 ->
    (forall k, map.get (getMem (getMachine b0)) k <> None -> S_img k) ->
    Fr (fun k => map.get (getMem (getMachine b0)) k <> None) m2 ->
    runsToN cstep n b0 P ->
    (forall b', P b' -> dom_in (fun k => map.get (getMem (getMachine b0)) k <> None) (getMachine b') ->
       runsToN RTstep m (extMP m2 (mkMPrivMachine b' (of_hw h) Machine)) Q) ->
    runsToN RTstep (n + m) (extMP m2 (mkMPrivMachine b0 (of_hw h) Machine)) Q.
  Proof.
    intros Hp Hv0 Hsub Hf Hrun Hcont.
    set (S := fun k => map.get (getMem (getMachine b0)) k <> None).
    assert (Hd0 : dom_in S (getMachine b0)) by (intros k Hk; exact Hk).
    assert (HG : GateS S (of_hw h) Machine) by exact (gate_img S h Hp Hv0 Hsub).
    pose proof (RTN_embed_S (of_hw h) Machine S
                  (fun s => exists b', s = mkMPrivMachine b' (of_hw h) Machine /\ P b' /\ dom_in S (getMachine b'))
                  P b0 n 0 eq_refl HG Hd0 Hrun) as H0.
    assert (H1 : runsToN RTstep (n + 0) (mkMPrivMachine b0 (of_hw h) Machine)
                    (fun s => exists b', s = mkMPrivMachine b' (of_hw h) Machine /\ P b' /\ dom_in S (getMachine b'))).
    { apply H0. intros b' Hpb Hdb. apply rtnDone. exists b'. split; [reflexivity|]. split; assumption. }
    pose proof (RTN_frame S m2 _ _ (mkMPrivMachine b0 (of_hw h) Machine) Hf Hd0 H1) as H2.
    replace (n + m)%nat with (n + 0 + m)%nat by lia.
    refine (runsToN_trans RTstep (n + 0) m _ _ _ H2 _).
    intros s'' (s' & (b' & -> & Hpb & Hdb) & ->). exact (Hcont b' Hpb Hdb).
  Qed.
End RestrictedCount.
