(** * Relais N = 3 : phases du processus 2 avec compte (pendant de [KernelUIdle] pour [UTsN] : 4, 6 et 5 instructions au plus). *)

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
Require Import processor.CsrSpec processor.KernelModel processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelPmpProc processor.KernelUIdle processor.KernelUProdN processor.KernelUTN processor.KernelCount.
Import ListNotations.

Local Open Scope Z_scope.

Section IdleN.
  Context {BW: Bitwidth 32}.
  Local Notation word := (bits 32).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Local Notation UTaddi := (UTN_addi (width := 32)).
  Local Notation UTjal := (UTN_jal (width := 32)).
  Local Notation UTbeqt := (UTN_beq_taken (width := 32)).
  Local Notation UTbeqn := (UTN_beq_not (width := 32)).
  Local Notation UTecall := (UTN_ecall (Hw := eq_refl)).

  Ltac ifetch HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ idle_prog (pcZ 0x1C00) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch2 h0 n); [lia | lia | exact Hp]
      end ].

  Lemma iphaseN_start regs mem xa lg h :
    UEnv cfgP2 mem xa h ->
    UTsN 4 (USt (pcZ 0x1C00) regs mem xa lg h) (TrapAt 0x1C0C RelRecvRp (EqEnv mem xa) lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi).
    eapply UTaddi; [ifetch HCi HXi 0%nat | ]. pcnN 0x1C04.
    eapply UTaddi; [ifetch HCi HXi 1%nat | ]. pcnN 0x1C08.
    eapply UTaddi; [ifetch HCi HXi 2%nat | ]. pcnN 0x1C0C.
    eapply UTecall; [ifetch HCi HXi 3%nat | ].
    ftrap. unfold RelRecvRp. rsimp. repeat rewrite add_ZToReg32.
    refine (conj eq_refl (conj eq_refl eq_refl)).
  Qed.

  Lemma iphaseN_resume regs mem xa lg h :
    UEnv cfgP2 mem xa h ->
    UTsN 6 (USt (pcZ 0x1C10) regs mem xa lg h) (RelAfter (getReg regs 11) mem xa lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi).
    unfold RelAfter. destruct (Utility.reg_eqb (getReg regs 11) (ZToReg (-1))) eqn:Hb.
    - eapply UTaddi; [ifetch HCi HXi 4%nat | ]. pcnN 0x1C14.
      eapply UTbeqt; [ifetch HCi HXi 5%nat | rsimp; repeat rewrite add_ZToReg32; exact Hb | vm_compute; reflexivity | ].
      pcnN 0x1C00. apply iphaseN_start. exact HE.
    - eapply UTsN_wm; [ | | intros t Ht; exact Ht]; [ | exact (le_n_S _ _ (le_n_S _ _ (le_n_S _ _ (le_n_S _ _ (le_S _ _ (le_n _))))))].
      eapply UTaddi; [ifetch HCi HXi 4%nat | ]. pcnN 0x1C14.
      eapply UTbeqn; [ifetch HCi HXi 5%nat | rsimp; repeat rewrite add_ZToReg32; exact Hb | ]. pcnN 0x1C18.
      eapply UTaddi; [ifetch HCi HXi 6%nat | ]. pcnN 0x1C1C.
      eapply UTaddi; [ifetch HCi HXi 7%nat | ]. pcnN 0x1C20.
      eapply UTecall; [ifetch HCi HXi 8%nat | ].
      ftrap. unfold RelSendRp. rsimp. repeat rewrite add_ZToReg32.
      refine (conj eq_refl (conj eq_refl eq_refl)).
  Qed.

  Lemma iphaseN_resume2 regs mem xa lg h :
    UEnv cfgP2 mem xa h ->
    UTsN 5 (USt (pcZ 0x1C24) regs mem xa lg h) (TrapAt 0x1C0C RelRecvRp (EqEnv mem xa) lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi).
    eapply UTjal; [ifetch HCi HXi 9%nat | vm_compute; reflexivity | ]. pcnN 0x1C00.
    apply iphaseN_start. exact HE.
  Qed.
End IdleN.
