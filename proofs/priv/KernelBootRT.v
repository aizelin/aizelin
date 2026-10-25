(** * A2 (fin) : [boot.s] en forme « introduction ».

    [KernelBoot.boot_correct] est un triplet [Trip] (forme élimination : il suppose déjà [RT]).  Pour partir de
    l'état de reset il faut la direction inverse, comme [KernelMT.v] pour les stubs : si [RT] tient depuis l'état
    d'arrivée du [mret] ([StRet]), alors [RT] tient depuis le reset ([St pc regs mem xa lg h] avec le code
    d'amorçage lisible et exécutable).  [MT_simple] (pendant de [Trip_simple]) et [MT_lui] sont dans [KernelPmpSnip]. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteI.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelModel.
Require Import processor.KernelProg.
Require Import processor.KernelTrip.
Require Import processor.KernelConf2.
Require Import riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRSpec riscv.Spec.ExecuteCSR riscv.Spec.Machine.
Require Import processor.KernelRT.
Require Import processor.KernelUT.
Require Import processor.KernelSaves.
Require Import processor.KernelExit.
Require Import processor.KernelBoot.
Require Import processor.KernelMT.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelBootRT.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (** [boot.s] : si [RT] tient depuis l'état d'arrivée du [mret], il tient depuis le reset. *)
  Theorem boot_RT (pc: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) P :
    CodeAt mem pc boot_prog -> XAt xa pc 23 ->
    RTs (StRet (fst (exec_list boot_head regs h)) mem xa lg (hboot h)) P ->
    RTs (St pc regs mem xa lg h) P.
  Proof.
    intros HC HX Hnext.
    unfold boot_prog in HC. apply CodeAt_app in HC. destruct HC as [HC1 HC2].
    replace 23%nat with (length boot_head + 1)%nat in HX by reflexivity.
    apply XAt_add in HX. destruct HX as [HX1 HX2].
    cbn [length CodeAt XAt] in HC2, HX2.
    destruct HC2 as (Hl & Hv & _). destruct HX2 as (Hx & _).
    apply (MT_simple (Hw := Hw) boot_head pc regs mem xa lg h P HC1 HX1 (boot_simple (Hw := Hw) regs h)).
    rewrite (boot_hw_final (Hw := Hw)).
    exact (MT_mret (adv pc (length boot_head)) (fst (exec_list boot_head regs h)) mem xa lg (hboot h) P
             (conj Hx (conj Hl Hv)) (hw_ok_mret (hboot h)) Hnext).
  Qed.
End KernelBootRT.
