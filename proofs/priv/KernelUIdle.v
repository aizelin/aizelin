(** * N = 3 : phases du processus 2 (code machine de [KernelProgs.idle_prog], à partir de 0x1C00).

    Le processus 2 cède la main indéfiniment : [li a7, 0 ; ecall ; li a7, 0 ; ecall ; j _start].  Il ne touche ni la
    mémoire ni les registres autres que [a7] : trois phases, le départ (0x1C00) jusqu'à l'[ecall] de 0x1C04, la reprise
    après ce premier [ecall] (0x1C08) jusqu'à l'[ecall] de 0x1C0C, et la reprise après le second (0x1C10) jusqu'à
    l'[ecall] de 0x1C04 ; mémoire et adresses exécutables inchangées. *)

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
Require Import coqutil.Datatypes.List.
Require Import coqutil.Word.LittleEndianList.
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
Require Import processor.KernelUProd processor.KernelPmpProc.
Import ListNotations.

Local Open Scope Z_scope.

Section Idle.
  Context {BW: Bitwidth 32}.
  Local Notation word := (bits 32).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Local Notation UTaddi := (UT_addi (width := 32)).
  Local Notation UTjal := (UT_jal (width := 32)).
  Local Notation UTecall := (UT_ecall (Hw := eq_refl)).

  Ltac ifetch HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ idle_prog (pcZ 0x1C00) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch2 h0 n); [lia | lia | exact Hp]
      end ].

  (** Registres au point d'arrêt d'un [ecall] de la boucle (0x1C04, 0x1C0C) : [a7 = 0] (yield). *)
  Definition IdleRp (r: Registers) : Prop := getReg r 17 = ZToReg 0.

  (** Départ à 0x1C00 : [li a7, 0], puis l'[ecall] de 0x1C04. *)
  Lemma iphase_start regs mem xa lg h :
    UEnv cfgP2 mem xa h ->
    UTs (USt (pcZ 0x1C00) regs mem xa lg h) (TrapAt 0x1C04 IdleRp (EqEnv mem xa) lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi).
    eapply UTaddi; [ifetch HCi HXi 0%nat | ]. pcn 0x1C04.
    eapply UTecall; [ifetch HCi HXi 1%nat | ].
    ftrap. unfold IdleRp. rsimp. repeat rewrite add_ZToReg32. reflexivity.
  Qed.

  (** Reprise à 0x1C08 après le premier [ecall] : [li a7, 0], puis l'[ecall] de 0x1C0C. *)
  Lemma iphase_resume regs mem xa lg h :
    UEnv cfgP2 mem xa h ->
    UTs (USt (pcZ 0x1C08) regs mem xa lg h) (TrapAt 0x1C0C IdleRp (EqEnv mem xa) lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi).
    eapply UTaddi; [ifetch HCi HXi 2%nat | ]. pcn 0x1C0C.
    eapply UTecall; [ifetch HCi HXi 3%nat | ].
    ftrap. unfold IdleRp. rsimp. repeat rewrite add_ZToReg32. reflexivity.
  Qed.

  (** Reprise à 0x1C10 après le second [ecall] : [j _start] (0x1C00), puis comme le départ. *)
  Lemma iphase_resume2 regs mem xa lg h :
    UEnv cfgP2 mem xa h ->
    UTs (USt (pcZ 0x1C10) regs mem xa lg h) (TrapAt 0x1C04 IdleRp (EqEnv mem xa) lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi).
    eapply UTjal; [ifetch HCi HXi 4%nat | vm_compute; reflexivity | ]. pcn 0x1C00.
    apply iphase_start. exact HE.
  Qed.
End Idle.
