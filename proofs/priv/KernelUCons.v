(** * J7 : phases du consommateur (code machine de [KernelProgs.cons_prog], à partir de 0x3000).

    Le consommateur appelle [sys_recv] (a7 = 2, endpoint 0), écrit le caractère reçu sur le port de sortie
    (registre LED, [0x1001200c], rangement d'un mot dans un périphérique) quand il n'est pas −1, puis cède la main
    ([sys_yield]) et recommence.  Chaque phase est une suite droite entre deux [ecall] ; l'état utilisateur
    entre deux phases est porté par les registres (sauvés dans le contexte par le noyau) et la mémoire. *)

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

Section Cons.
  Context {BW: Bitwidth 32}.
  Local Notation word := (bits 32).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Local Notation UTaddi := (UT_addi (width := 32)).
  Local Notation UTadd := (UT_add (width := 32)).
  Local Notation UTlui := (UT_lui (width := 32)).
  Local Notation UTauipc := (UT_auipc (width := 32)).
  Local Notation UTslli := (UT_slli (width := 32)).
  Local Notation UTjal := (UT_jal (width := 32)).
  Local Notation UTjalr := (UT_jalr (width := 32)).
  Local Notation UTbeqt := (UT_beq_taken (width := 32)).
  Local Notation UTbeqn := (UT_beq_not (width := 32)).
  Local Notation UTswm := (UT_sw_mmio (width := 32)).
  Local Notation UTecall := (UT_ecall (Hw := eq_refl)).

  (** Le port de sortie est un périphérique de la plateforme (hypothèse sur le système, voir [docs/tcb.md]). *)
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Ltac cfetch HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ cons_prog (pcZ 0x3000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch c h0 n); [first [left; split; [reflexivity | lia] | right; split; [reflexivity | lia]] | exact Hp]
      end ].

  (** Registres aux points d'arrêt : [sys_recv] (a7 = 2, ra vers la suite de l'appel) et [sys_yield]. *)
  Definition RecvRp (r: Registers) : Prop := getReg r 17 = ZToReg 2 /\ getReg r 1 = pcZ 0x3030.
  Definition CYieldRp (r: Registers) : Prop := getReg r 17 = ZToReg 0 /\ getReg r 1 = pcZ 0x304c.

  (** De [0x3048] (appel de [sys_yield]) jusqu'à l'[ecall] de [0x3074]. *)
  Lemma cphase_tail regs mem xa lg h a :
    UEnv cfgP1 mem xa h -> getReg regs 11 = a ->
    UTs (USt (pcZ 0x3048) regs mem xa lg h) (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = a) (fun m x => UEnv cfgP1 m x h) lg h).
  Proof.
    intros HE H11. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HC & HX & Hl0 & _ & _).
    eapply UTjal; [cfetch HC HX 18%nat | vm_compute; reflexivity | ]. pcn 0x3070.
    eapply UTaddi; [cfetch HC HX 28%nat | ]. pcn 0x3074.
    eapply UTecall; [cfetch HC HX 29%nat | ].
    ftrap.
    - unfold CYieldRp. rsimp. repeat rewrite add_ZToReg32. refine (conj (conj eq_refl eq_refl) _); rsimp; exact H11.
    - rewrite Hm, Hx. exact HE.
  Qed.

  (** Reprise après [sys_recv] à [0x3068] : le caractère reçu est dans a1, il est écrit sur le port s'il n'est pas −1. *)
  (** Le journal après la reprise de [sys_recv] : le caractère reçu [v] (registre a1), décalé de 16 bits, est écrit sur le
      port de sortie, sauf s'il vaut −1 (file vide). *)
  Definition cons_out (v: word) (lg: list LogItem) : list LogItem :=
    if Utility.reg_eqb v (ZToReg (-1)) then lg
    else mmioStoreEvent (n := 4) (pcZ 0x1001200c) (regToInt32 (Utility.sll v 16)) :: lg.

  (** a1 au [ecall] de [sys_yield] : le caractère reçu s'il vaut -1 (file vide), sinon l'adresse du port (0x1001200c). *)
  Definition cy_a (v: word) : word := if Utility.reg_eqb v (ZToReg (-1)) then v else ZToReg 268509196.

  Lemma cphase_after_recv regs mem xa lg h :
    UEnv cfgP1 mem xa h -> getReg regs 1 = pcZ 0x3030 ->
    UTs (USt (pcZ 0x3068) regs mem xa lg h)
        (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = cy_a (getReg regs 11)) (fun m x => UEnv cfgP1 m x h) (cons_out (getReg regs 11) lg) h).
  Proof.
    intros HE Hra. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HC & HX & Hl0 & _ & _).
    assert (Ha0: Utility.add (getReg regs 11) (ZToReg 0) = getReg regs 11) by exact (add_of_Z0 _).
    unfold cons_out, cy_a. destruct (Utility.reg_eqb (getReg regs 11) (ZToReg (-1))) eqn:Hb.
    all: eapply UTaddi; [cfetch HC HX 26%nat | ]; pcn 0x306c;
      eapply UTjalr; [cfetch HC HX 27%nat | rsimp; rewrite Hra; vm_compute; reflexivity | ];
      rewrite setReg_0; rsimp; rewrite Hra; pcn 0x3030;
      eapply UTaddi; [cfetch HC HX 12%nat | ]; pcn 0x3034.
    - eapply UTbeqt; [cfetch HC HX 13%nat | rsimp; repeat rewrite add_ZToReg32; rewrite Ha0; exact Hb | vm_compute; reflexivity | ].
      pcn 0x3048. eapply cphase_tail; [exact HE | rsimp; reflexivity].
    - eapply UTbeqn; [cfetch HC HX 13%nat | rsimp; repeat rewrite add_ZToReg32; rewrite Ha0; exact Hb | ].
      pcn 0x3038.
      eapply UTlui; [cfetch HC HX 14%nat | ]. pcn 0x303c.
      eapply UTaddi; [cfetch HC HX 15%nat | ]. pcn 0x3040.
      eapply UTslli; [cfetch HC HX 16%nat | ]. pcn 0x3044.
      lazymatch goal with |- UTs (USt ?p ?r ?m ?x ?lg ?hh) ?P =>
        assert (Hr11: getReg r 11 = ZToReg 268509196) by (rsimp; repeat rewrite add_ZToReg32; reflexivity);
        assert (Hr12: getReg r 12 = Utility.sll (getReg regs 11) 16) by (rsimp; rewrite Ha0; reflexivity);
        revert Hr11 Hr12; generalize r; intros R Hr11 Hr12 end.
      eapply UTswm;
        [ cfetch HC HX 17%nat
        | rewrite Hr11, add_ZToReg32; exact (gate_mmio h Hpmp)
        | rewrite Hr11, add_ZToReg32; exact (store_none_led _ _ Hl0)
        | rewrite Hr11, add_ZToReg32; exact (proj1 Hled)
        | rewrite Hr11, add_ZToReg32; exact (proj2 Hled)
        | ].
      rewrite Hr11, Hr12, add_ZToReg32. pcn 0x3048.
      eapply cphase_tail; [exact (UEnv_mmio cfgP1 _ _ _ HE) | first [exact Hr11 | (rsimp; exact Hr11)]].
  Qed.

  (** Du haut de la boucle [0x3028] jusqu'à l'[ecall] de [sys_recv] à [0x3064]. *)
  Lemma cphase_loop_top regs mem xa lg h :
    UEnv cfgP1 mem xa h ->
    UTs (USt (pcZ 0x3028) regs mem xa lg h) (TrapAt 0x3064 (fun r => RecvRp r /\ RecvV r) (EqEnv mem xa) lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HC & HX & Hl0 & _ & _).
    eapply UTaddi; [cfetch HC HX 10%nat | ]. pcn 0x302c.
    eapply UTjal; [cfetch HC HX 11%nat | vm_compute; reflexivity | ]. pcn 0x305c.
    eapply UTaddi; [cfetch HC HX 23%nat | ]. pcn 0x3060.
    eapply UTaddi; [cfetch HC HX 24%nat | ]. pcn 0x3064.
    eapply UTecall; [cfetch HC HX 25%nat | ].
    ftrap. unfold RecvRp, RecvV. rsimp. repeat rewrite add_ZToReg32.
    refine (conj (conj eq_refl eq_refl) (conj eq_refl eq_refl)).
  Qed.

  (** Reprise après [sys_yield] à [0x3078]. *)
  Lemma cphase_yield_resume regs mem xa lg h :
    UEnv cfgP1 mem xa h -> getReg regs 1 = pcZ 0x304c ->
    UTs (USt (pcZ 0x3078) regs mem xa lg h) (TrapAt 0x3064 (fun r => RecvRp r /\ RecvV r) (EqEnv mem xa) lg h).
  Proof.
    intros HE Hra. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HC & HX & Hl0 & _ & _).
    eapply UTjalr; [cfetch HC HX 30%nat | rewrite Hra; vm_compute; reflexivity | ].
    rewrite setReg_0, Hra. pcn 0x304c.
    eapply UTjal; [cfetch HC HX 19%nat | vm_compute; reflexivity | ]. pcn 0x3028.
    apply cphase_loop_top. exact HE.
  Qed.

  (** Départ du consommateur à [0x3000] : prologue (sp = 0x7ff0, deux rangements), puis jusqu'au premier [ecall]. *)
  Lemma cphase_start regs mem xa lg h :
    UEnv cfgP1 mem xa h ->
    UTs (USt (pcZ 0x3000) regs mem xa lg h) (TrapAt 0x3064 (fun r => RecvRp r /\ RecvV r) (fun m x => UEnv cfgP1 m x h) lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HC & HX & Hl0 & _ & _).
    eapply UTauipc; [cfetch HC HX 0%nat | ]. pcn 0x3004.
    eapply UTaddi; [cfetch HC HX 1%nat | ]. pcn 0x3008.
    eapply UTjal; [cfetch HC HX 2%nat | vm_compute; reflexivity | ]. pcn 0x3018.
    eapply UTaddi; [cfetch HC HX 6%nat | ]. pcn 0x301c.
    eapply UTaddi; [cfetch HC HX 7%nat | ]. pcn 0x3020.
    lazymatch goal with |- UTs (USt ?p ?r ?m ?x ?lg ?hh) ?P =>
      assert (Hsp: getReg r 2 = ZToReg 32752) by (rsimp; repeat rewrite add_ZToReg32; reflexivity);
      revert Hsp; generalize r; intros R Hsp end.
    eapply (sw_stack_u cfgP1 _ _ _ _ _ _ 30 0 32752); [exact HE | cfetch HC HX 8%nat | exact Hsp | (right; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem1 xa1 HE1. pcn 0x3024. pose proof HE1 as (HCp1 & HXp1 & Hpmp1 & Hmsg1 & Hz1 & Hram1 & HC1 & HX1 & Hl1 & _ & _).
    eapply (sw_stack_u cfgP1 _ _ _ _ _ _ 1 4 32752); [exact HE1 | cfetch HC1 HX1 9%nat | exact Hsp | (right; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem2 xa2 HE2. pcn 0x3028.
    refine (UTs_weak _ _ _ (cphase_loop_top _ _ _ _ _ HE2) _).
    intros t Ht. refine (TrapAt_weak _ _ _ _ _ _ _ Ht _).
    exact (EqEnv_UEnv cfgP1 _ _ _ HE2).
  Qed.
End Cons.
