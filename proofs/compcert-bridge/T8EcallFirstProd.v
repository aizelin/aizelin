(** * T8 (point (c) d'EcallLink) : le premier [ecall] du producteur, du reset utilisateur à [EcallLink]

    [ecall1_link_core] : pour une machine réelle [b] d'environnement utilisateur [UEnv c … h] ([c = cfgP0], [hw_ok h]) au
    [pc] 0x2000 en début de cycle, et pour tout prédicat [Q] de machines [Machine] tel que [UT mp0 Q]
    ([mp0 = G0 b mc h], par exemple la postcondition de [T8KernelSp.phaseS]) :
    il existe l'état réduit [s'] (le [segment_main_prod]), la machine [mu] au site de l'[ecall] (le [pc] 0x2074, mode
    utilisateur, début de cycle), l'état de trappe [t] avec
      [Q t], [TrapState h (sP mu mcu (of_hw h) User) t], [Rm DomU (start s') mu] et [Rz s'] (c'est [T8End.EcallLink s' mu]) ;
    la trappe est celle de l'exécution déterministe du segment ([T8TrapEntry.trap_entry_phase]).
    [trapstate_same] : deux machines [m1], [m2] dont la trappe est le même [t] ont mêmes registres, mémoire, xaddrs et journal
    (le [m] d'une conclusion de [phaseS] a donc les mêmes registres et la même mémoire que [mu]). *)
From Coq Require Import ZArith List Lia.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad riscv.Utility.runsToNonDet.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.CSRField.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.FE310ExtSpec.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelPhase processor.KernelUT processor.KernelUProd processor.KernelProgs processor.KernelPmpProc processor.PmpSpec.
Require Import KCompile KHwInv.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8RunsToDet t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11
  t8.T8TrapEntry t8.T8EcallStep t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain5 t8.T8LinkSegMain11 t8.T8LinkSegMain12.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Section First.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Lemma trapstate_same h m1 mc1 m2 mc2 t :
    TrapState h (sP m1 mc1 (of_hw h) User) t -> TrapState h (sP m2 mc2 (of_hw h) User) t ->
    RiscvMachine.getRegs m1 = RiscvMachine.getRegs m2 /\ RiscvMachine.getMem m1 = RiscvMachine.getMem m2 /\
    RiscvMachine.getXAddrs m1 = RiscvMachine.getXAddrs m2 /\ RiscvMachine.getLog m1 = RiscvMachine.getLog m2.
  Proof.
    intros (c1 & i1 & a1 & k1 & _ & _ & _ & _ & _ & E1 & _ & _ & R1 & M1 & X1 & L1)
           (c2 & i2 & a2 & k2 & _ & _ & _ & _ & _ & E2 & _ & _ & R2 & M2 & X2 & L2).
    rewrite E1 in E2.
    pose proof (f_equal (fun x => getMachine (mpbase x)) E2) as Ea. cbn in Ea.
    cbn in R1, M1, X1, L1, R2, M2, X2, L2.
    subst a2. refine (conj _ (conj _ (conj _ _))); congruence.
  Qed.

  Lemma runsTo_of_det (step : MPrivMachine -> (MPrivMachine -> Prop) -> Prop) n s u t (P : MPrivMachine -> Prop) :
    DetSteps step n s u -> (forall post, step u post <-> post t) -> P t -> runsTo step s P.
  Proof.
    intros D. induction D as [s | n s s' s'' Hd D IH]; intros Hu HP.
    - eapply runsToStep; [exact (proj2 (Hu (fun x => x = t)) eq_refl)|].
      intros x ->. apply runsToDone. exact HP.
    - eapply runsToStep; [exact (proj2 (Hd (fun x => x = s')) eq_refl)|].
      intros x ->. exact (IH Hu HP).
  Qed.

  Theorem ecall1_link_core (b : RiscvMachine.RiscvMachine) c h mc (Q : MPrivMachine -> Prop)
    (Hok : @hw_ok 32 h)
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP0)
    (Hpc : RiscvMachine.getPc b = pcZ 0x2000)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4))
    (HUT : UT (sP b mc (of_hw h) User) Q) (HQm : forall v, Q v -> mpmode v = Machine) :
    exists s' mu mcu t,
      DetSteps KHwInv.XS 16 (sP b mc (of_hw h) User) (sP mu mcu (of_hw h) User) /\
      Q t /\ TrapState h (sP mu mcu (of_hw h) User) t /\ Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (start s') mu /\ Rz s'.
  Proof.
    destruct (segment_main_prod b c h mc HU Hc Hpc Hnpc) as (mp' & s' & Hd & HMC & Hinv & R & Hpc' & _ & Hz).
    destruct (mp_as_sP DomU h _ mp' R) as (mu & mcu & Hmp). subst mp'.
    pose proof (detsteps_runN 16 _ _ Hd) as DS.
    pose proof (modeRun_of_chain User 16 _ _ Hd HMC) as HU16.
    assert (Hpcm : RiscvMachine.getPc (getMachine (mpbase (sP mu mcu (of_hw h) User))) = ZToReg 0x2074).
    { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp & _). cbn [pc start] in Hpp. exact (eq_trans (eq_sym Hpp) Hpc'). }
    destruct (ufetchable_ecall_prod b c h _ HU Hc Hinv Hpcm) as (Hf & Hal).
    cbn in Hf, Hal.
    destruct (ecall_step (width := 32) (Hw := eq_refl) mu mcu h Hok Hf) as (t & Hstep & TSu).
    assert (HUs : forall post, UStep (sP mu mcu (of_hw h) User) post <-> post t).
    { intros post. exact (ustep_of_xs_det (sP mu mcu (of_hw h) User) t post eq_refl Hstep). }
    assert (Hmt : mpmode t = Machine).
    { destruct TSu as (c0 & i0 & m1 & mc1 & _ & _ & _ & _ & _ & Ht & _). rewrite Ht. reflexivity. }
    assert (DU : DetSteps UStep 16 (sP b mc (of_hw h) User) (sP mu mcu (of_hw h) User)).
    { exact (ustep_of_xs 16 _ _ DS HU16). }
    pose proof (trap_entry_phase Q 16 _ _ t HUT DU HUs Hmt HQm) as Qt.
    exists s', mu, mcu, t. refine (conj DS (conj Qt (conj TSu _))).
    destruct R as (Rm0 & _). exact (conj Rm0 Hz).
  Qed.
End First.

Print Assumptions trapstate_same.
Print Assumptions ecall1_link_core.
