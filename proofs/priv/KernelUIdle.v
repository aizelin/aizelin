(** * Relais N = 3 : phases du processus 2 (code machine de [KernelProgs.idle_prog], le relais de sw/user/relay.s, à partir de 0x1C00).

    Le relais reçoit sur l'endpoint 0 et envoie sur l'endpoint 1 ; il ne touche ni la mémoire ni la pile, seulement a0, a1, a7 et t0.  Trois
    phases : le départ (0x1C00) jusqu'à l'[ecall] [recv] de 0x1C0C ; la reprise après le [recv] (0x1C10), qui retourne au [recv] si rien n'est
    arrivé (a1 = −1) ou va jusqu'à l'[ecall] [send] de 0x1C20 ; la reprise après le [send] (0x1C24) jusqu'au [recv] ; mémoire et adresses
    exécutables inchangées. *)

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
  Local Notation UTbeqt := (UT_beq_taken (width := 32)).
  Local Notation UTbeqn := (UT_beq_not (width := 32)).
  Local Notation UTecall := (UT_ecall (Hw := eq_refl)).

  Ltac ifetch HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ idle_prog (pcZ 0x1C00) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch2 h0 n); [lia | lia | exact Hp]
      end ].

  (** Registres aux points d'arrêt : au [recv] (0x1C0C) a7 = 2, a0 = 0 et a1 = −1 (sentinelle) ; au [send] (0x1C20) a7 = 1, a0 = 1 et a1 = le message reçu. *)
  Definition RelRecvRp (r: Registers) : Prop := getReg r 17 = ZToReg 2 /\ getReg r 10 = ZToReg 0 /\ getReg r 11 = ZToReg (-1).
  Definition RelSendRp (v: word) (r: Registers) : Prop := getReg r 17 = ZToReg 1 /\ getReg r 10 = ZToReg 1 /\ getReg r 11 = v.

  (** Les états d'arrivée après la reprise de 0x1C10 : le message reçu [v] (a1) est la sentinelle −1 (file vide) et le relais
      retourne au [recv], ou c'est un message et le relais l'envoie. *)
  Definition RelAfter (v: word) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) : MPrivMachine -> Prop :=
    if Utility.reg_eqb v (ZToReg (-1)) then TrapAt 0x1C0C RelRecvRp (EqEnv mem xa) lg h
    else TrapAt 0x1C20 (RelSendRp v) (EqEnv mem xa) lg h.

  (** Départ à 0x1C00 : trois [li], puis l'[ecall] de 0x1C0C (recv(0) avec la sentinelle dans a1). *)
  Lemma iphase_start regs mem xa lg h :
    UEnv cfgP2 mem xa h ->
    UTs (USt (pcZ 0x1C00) regs mem xa lg h) (TrapAt 0x1C0C RelRecvRp (EqEnv mem xa) lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi).
    eapply UTaddi; [ifetch HCi HXi 0%nat | ]. pcn 0x1C04.
    eapply UTaddi; [ifetch HCi HXi 1%nat | ]. pcn 0x1C08.
    eapply UTaddi; [ifetch HCi HXi 2%nat | ]. pcn 0x1C0C.
    eapply UTecall; [ifetch HCi HXi 3%nat | ].
    ftrap. unfold RelRecvRp. rsimp. repeat rewrite add_ZToReg32.
    refine (conj eq_refl (conj eq_refl eq_refl)).
  Qed.

  (** Reprise à 0x1C10 après le [recv] : a1 = −1 (rien reçu), [beq] pris et retour au départ ; sinon [li a0,1 ; li a7,1] et l'[ecall] de 0x1C20. *)
  Lemma iphase_resume regs mem xa lg h :
    UEnv cfgP2 mem xa h ->
    UTs (USt (pcZ 0x1C10) regs mem xa lg h) (RelAfter (getReg regs 11) mem xa lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi).
    unfold RelAfter. destruct (Utility.reg_eqb (getReg regs 11) (ZToReg (-1))) eqn:Hb.
    - eapply UTaddi; [ifetch HCi HXi 4%nat | ]. pcn 0x1C14.
      eapply UTbeqt; [ifetch HCi HXi 5%nat | rsimp; repeat rewrite add_ZToReg32; exact Hb | vm_compute; reflexivity | ].
      pcn 0x1C00. apply iphase_start. exact HE.
    - eapply UTaddi; [ifetch HCi HXi 4%nat | ]. pcn 0x1C14.
      eapply UTbeqn; [ifetch HCi HXi 5%nat | rsimp; repeat rewrite add_ZToReg32; exact Hb | ]. pcn 0x1C18.
      eapply UTaddi; [ifetch HCi HXi 6%nat | ]. pcn 0x1C1C.
      eapply UTaddi; [ifetch HCi HXi 7%nat | ]. pcn 0x1C20.
      eapply UTecall; [ifetch HCi HXi 8%nat | ].
      ftrap. unfold RelSendRp. rsimp. repeat rewrite add_ZToReg32.
      refine (conj eq_refl (conj eq_refl eq_refl)).
  Qed.

  (** Reprise à 0x1C24 après le [send] : [j _start] (0x1C00), puis comme le départ. *)
  Lemma iphase_resume2 regs mem xa lg h :
    UEnv cfgP2 mem xa h ->
    UTs (USt (pcZ 0x1C24) regs mem xa lg h) (TrapAt 0x1C0C RelRecvRp (EqEnv mem xa) lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & HCi & HXi).
    eapply UTjal; [ifetch HCi HXi 9%nat | vm_compute; reflexivity | ]. pcn 0x1C00.
    apply iphase_start. exact HE.
  Qed.
End Idle.
