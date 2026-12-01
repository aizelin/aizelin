(** * T14 lot 2 : la phase utilisateur avec compte (engendré par scripts/mk-utn.py à partir de KernelUSys.v).

    [user_UTN] : de tout état sain, toute exécution utilisateur atteint le trap en au plus 17 instructions. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PmpSpec.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelTrip.
Require Import processor.KernelMem.
Require Import processor.KernelSaves.
Require Import processor.KernelEntry.
Require Import processor.KernelProgs.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.KernelModel.
Require Import processor.KernelConf2.
Require Import processor.KernelPhase.
Require Import processor.KernelUT.
Require Import processor.KernelUProd.
Require Import processor.KernelUCons processor.KernelPmpProc.
Import ListNotations.

Local Open Scope Z_scope.

Require Import processor.KernelUSys processor.KernelUProdN processor.KernelUConsN processor.KernelUTN processor.KernelCount
  processor.KernelUIdle processor.KernelUIdleN.
Import ListNotations.

Local Open Scope Z_scope.

Section SysN.
  Context {BW: Bitwidth 32}.
  Local Notation word := (bits 32).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Lemma user_UTN regs pc mem xa lg h :
    UEnv (h_pmpcfg0 h) mem xa h -> PmpPc pc h -> USt3 pc (getReg regs 1) (getReg regs 8) ->
    UTsN 17 (USt pc regs mem xa lg h) (TrapAny (phase_log pc regs lg) h).
  Proof.
    intros HE (Hp2 & Hp0 & Hp1) H.
    assert (key: forall c, h_pmpcfg0 h = c -> UEnv c mem xa h) by (intros c Hc; rewrite <- Hc; exact HE).
    assert (lift: forall c m x, h_pmpcfg0 h = c -> UEnv c m x h -> UEnv (h_pmpcfg0 h) m x h)
      by (intros c m x Hc HH; rewrite Hc; exact HH).
    assert (Hu: forall v, 0 <= v < 2 ^ 32 -> Zmod.unsigned (pcZ v) = v)
      by (intros v Hv; unfold pcZ; apply unsigned_ZToReg32; exact Hv).
    destruct H as [-> | [(-> & Hra & s & Hs & Hr) | [(-> & Hra & s & Hs & Hr) | [-> | [(-> & Hra) | [(-> & Hra) | [-> | [-> | ->]]]]]]]].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTsN_wm; [exact (phaseN_start regs mem xa lg h (key _ Hc0)) | lia |].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 H) _ _);
      [ (intros r Hr; left; exact (conj eq_refl (proj1 Hr)))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTsN_wm; [exact (phaseN_send_resume regs mem xa lg h s (getReg regs 11) (key _ Hc0) Hra Hs Hr eq_refl) | lia |].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 (EqEnv_UEnv _ _ _ _ (key _ Hc0) m x H)) _ _);
      [ (intros r Hr'; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTsN_wm; [exact (phaseN_yield_resume regs mem xa lg h s (key _ Hc0) Hra Hs Hr) | lia |].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 (EqEnv_UEnv _ _ _ _ (key _ Hc0) m x H)) _ _);
      [ (intros r Hr'; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTsN_wm; [exact (cphaseN_start regs mem xa lg h (key _ Hc1)) | lia |].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 H) _ _);
      [ (intros r Hr'; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTsN_wm; [exact (cphaseN_after_recv Hled regs mem xa lg h (key _ Hc1) Hra) | lia |].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 H) _ _);
      [ (intros r Hr'; right; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTsN_wm; [exact (cphaseN_yield_resume regs mem xa lg h (key _ Hc1) Hra) | lia |].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 (EqEnv_UEnv _ _ _ _ (key _ Hc1) m x H)) _ _);
      [ (intros r Hr'; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTsN_wm; [exact (iphaseN_start regs mem xa lg h (key _ Hc2)) | lia |].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
      [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
      | apply cfgpc2; [lia | exact Hc2] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTsN_wm; [exact (iphaseN_resume regs mem xa lg h (key _ Hc2)) | lia |].
      intros t Ht. unfold RelAfter in Ht. destruct (Utility.reg_eqb (getReg regs 11) (ZToReg (-1))).
      + refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
        [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
        | apply cfgpc2; [lia | exact Hc2] ].
      + refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
        [ (intros r Hr'; right; right; right; right; right; exact (conj eq_refl (ex_intro (fun v => RelSendRp v r) _ Hr')))
        | apply cfgpc2; [lia | exact Hc2] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTsN_wm; [exact (iphaseN_resume2 regs mem xa lg h (key _ Hc2)) | lia |].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
      [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
      | apply cfgpc2; [lia | exact Hc2] ].
  Qed.
End SysN.
