(** * T8 : [EcallLink] pour un segment qui s'arrête sur un [ecall] (hypothèses explicites : la sortie du segment)

    DÉMONTRÉ : [ecall_link_prod] compose [T8EcallStep.ecall_step] (le pas de l'[ecall] est déterministe et mène à
    [TrapState h0 u t]), [T8LinkPriv11.ustep_of_xs] (le segment [XS] déterministe en mode utilisateur est un chemin
    [UStep]), [T8TrapEntry.trap_entry_phase] ([Q t] pour la postcondition [Q] de [phaseS]) et
    [T8EcallLinkAsm.ecall_link_trap] : la machine de trappe [m] de [phaseS] vérifie [EcallLink s m] ([T8End]).

    HYPOTHÈSES EXPLICITES (à décharger par [segment_main_prod] et [phaseS]) :
    - (S) le segment : [DetSteps XS n mp u], états intermédiaires en mode [User], [u = sP mu mcu (of_hw h0) User],
      [Rpm DomU (of_hw h0) User (start s) u], le mot au [pc] de [mu] est l'[ecall] ([ufetchable]), [pc mu] aligné ;
    - [UT mp Q] et [Q v -> mpmode v = Machine] ; et pour tout [v] de [Q], une machine [m] avec [TrapState h0 m v], [pc m]
      aligné et [getNextPc m = getPc m + 4] (la conclusion de [phaseS] / [ecall_exec] au site de l'[ecall]) ;
    - [Rz s] (de [sim_runx_cz]). *)
From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad riscv.Utility.runsToNonDet.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.CSRField.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.FE310ExtSpec.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelPhase processor.KernelUT.
Require Import KCompile KHwInv.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8End t8.T8RunsToDet.
Require Import t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallLinkAsm t8.T8EcallStep.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Section Final.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Theorem ecall_link_prod (h0 : HW) (s : st) (mp : MPrivMachine) n
    (mu : RiscvMachine.RiscvMachine) mcu (Q : MPrivMachine -> Prop) :
    @hw_ok 32 h0 ->
    (* (S) le segment *)
    DetSteps KHwInv.XS n mp (sP mu mcu (of_hw h0) User) ->
    (forall k m, (k < n)%nat -> DetSteps KHwInv.XS k mp m -> mpmode m = User) ->
    Rpm DomU (of_hw h0) User (start s) (sP mu mcu (of_hw h0) User) ->
    ufetchable h0 (RiscvMachine.getPc mu) (RiscvMachine.getMem mu) (RiscvMachine.getXAddrs mu) (CSRInstruction Ecall) ->
    Zmod.unsigned (RiscvMachine.getPc mu) mod 4 = 0 ->
    (* phaseS *)
    UT mp Q -> (forall v, Q v -> mpmode v = Machine) ->
    (forall v, Q v -> exists m mc, TrapState h0 (sP m mc (of_hw h0) User) v /\
        Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0) ->
    Rz s ->
    exists t m mc, Q t /\ TrapState h0 (sP m mc (of_hw h0) User) t /\ EcallLink s m.
  Proof.
    intros Hok HD HU HR Hf Hal HUT HQm HQt HRz.
    destruct (ecall_step (width := 32) (Hw := eq_refl) mu mcu h0 Hok Hf) as (t & Hstep & TSu).
    pose proof (ustep_of_xs n mp (sP mu mcu (of_hw h0) User) HD HU) as DU.
    pose proof (ustep_of_xs_det (sP mu mcu (of_hw h0) User) t
                  (fun x => False) eq_refl Hstep) as _.
    assert (HUs : forall post, UStep (sP mu mcu (of_hw h0) User) post <-> post t).
    { intros post. exact (ustep_of_xs_det (sP mu mcu (of_hw h0) User) t post eq_refl Hstep). }
    assert (Hmt : mpmode t = Machine).
    { destruct TSu as (c & i & m1 & mc1 & _ & _ & _ & _ & _ & Ht & _). rewrite Ht. reflexivity. }
    pose proof (trap_entry_phase Q n mp _ t HUT DU HUs Hmt HQm) as Qt.
    destruct (HQt t Qt) as (m & mc & TSm & Hal_m).
    exists t, m, mc. split; [exact Qt|]. split; [exact TSm|].
    refine (conj _ HRz).
    exact (ecall_link_trap DomU (of_hw h0) h0 s _ (sP m mc (of_hw h0) User) t TSu TSm Hal Hal_m HR).
  Qed.

  (** Variante où le [m] de la trappe est UNIVERSEL : pour tout [m] machine de trappe de [t] (aligné), [EcallLink s m].  Sans
      hypothèse existentielle sur [Q] : le [m] extrait de [Q t] (par exemple celui de la conclusion de [phaseS] / de
      [ecall_exec_t]) est alors le bon. *)
  Theorem ecall_link_prod_u (h0 : HW) (s : st) (mp : MPrivMachine) n
    (mu : RiscvMachine.RiscvMachine) mcu (Q : MPrivMachine -> Prop) :
    @hw_ok 32 h0 ->
    DetSteps KHwInv.XS n mp (sP mu mcu (of_hw h0) User) ->
    (forall k m, (k < n)%nat -> DetSteps KHwInv.XS k mp m -> mpmode m = User) ->
    Rpm DomU (of_hw h0) User (start s) (sP mu mcu (of_hw h0) User) ->
    ufetchable h0 (RiscvMachine.getPc mu) (RiscvMachine.getMem mu) (RiscvMachine.getXAddrs mu) (CSRInstruction Ecall) ->
    Zmod.unsigned (RiscvMachine.getPc mu) mod 4 = 0 ->
    UT mp Q -> (forall v, Q v -> mpmode v = Machine) ->
    Rz s ->
    exists t, Q t /\ forall m mc, TrapState h0 (sP m mc (of_hw h0) User) t ->
      Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 -> EcallLink s m.
  Proof.
    intros Hok HD HU HR Hf Hal HUT HQm HRz.
    destruct (ecall_step (width := 32) (Hw := eq_refl) mu mcu h0 Hok Hf) as (t & Hstep & TSu).
    pose proof (ustep_of_xs n mp (sP mu mcu (of_hw h0) User) HD HU) as DU.
    assert (HUs : forall post, UStep (sP mu mcu (of_hw h0) User) post <-> post t).
    { intros post. exact (ustep_of_xs_det (sP mu mcu (of_hw h0) User) t post eq_refl Hstep). }
    assert (Hmt : mpmode t = Machine).
    { destruct TSu as (c & i & m1 & mc1 & _ & _ & _ & _ & _ & Ht & _). rewrite Ht. reflexivity. }
    pose proof (trap_entry_phase Q n mp _ t HUT DU HUs Hmt HQm) as Qt.
    exists t. split; [exact Qt|].
    intros m mc TSm Hal_m. refine (conj _ HRz).
    exact (ecall_link_trap DomU (of_hw h0) h0 s _ (sP m mc (of_hw h0) User) t TSu TSm Hal Hal_m HR).
  Qed.
End Final.

Print Assumptions ecall_link_prod.
Print Assumptions ecall_link_prod_u.
