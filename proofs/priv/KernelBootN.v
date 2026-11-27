(** * T14 lot 5.5 (a) : [boot.s] avec compte (engendré par scripts/mk-bootn.py à partir de KernelBootRT.v).

    [boot_RTN] : de l'état de reset, la tête de [boot.s], le saut et le bloc final (dont le [mret]) atteignent l'état d'arrivée du [mret] en [26 + n] pas (21 + 1 + 4 : boot.s exécute 26 instructions). *)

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
Require Import processor.KernelMT processor.KernelMTN processor.KernelSnipN processor.KernelCount.
Import ListNotations.

Local Open Scope Z_scope.

Local Open Scope Z_scope.

Section KernelBootN.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (** [boot.s] : si [RT] tient depuis l'état d'arrivée du [mret], il tient depuis le reset.  Deux blocs de code :
      la tête (en [pc], 22 mots dont le [jal]) et le bloc final (en [pc2], 4 mots). *)
  Lemma boot_RTN_core {n: nat} (pc pc2: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) P
        (r1 r2: Registers) (h1 h2: HW) :
    CodeAt mem pc boot_prog -> XAt xa pc 22 ->
    CodeAt mem pc2 boot_stub -> XAt xa pc2 4 ->
    Utility.add (adv pc 21) (ZToReg 132) = pc2 ->
    Utility.remu pc2 (ZToReg 4) = ZToReg 0 ->
    r1 = fst (exec_list boot_head regs h) -> h1 = snd (exec_list boot_head regs h) ->
    r2 = fst (exec_list boot_stub1 r1 h1) -> h2 = snd (exec_list boot_stub1 r1 h1) ->
    regToZ_unsigned (getReg r2 5) = 0x80 ->
    RTsN n (StRet r2 mem xa lg (csr_set h2 (lookupCSR 0x300) 0x80)) P ->
    RTsN (length boot_head + S (length boot_stub1 + S (S n))) (St pc regs mem xa lg h) P.
  Proof.
    intros HC1 HX1 HC2 HX2 Hpc2 Hal Hr1 Hh1 Hr2 Hh2 Hx5 Hnext.
    unfold boot_prog in HC1. apply CodeAt_app in HC1 as [HCa HCj].
    rewrite boot_head_len in HCj.
    change 22%nat with (21 + 1)%nat in HX1. apply XAt_add in HX1 as [HXa HXj].
    unfold boot_stub in HC2. apply CodeAt_app in HC2 as [HCs1 HCs2].
    change 4%nat with (length boot_stub1 + 2)%nat in HX2. apply XAt_add in HX2 as [HXs1 HXs2].
    cbn [CodeAt] in HCj. destruct HCj as (Hlj & Hvj & _).
    cbn [XAt] in HXj. destruct HXj as (Hxj & _).
    cbn [CodeAt] in HCs2. destruct HCs2 as (Hlm & Hvm & HCs2). destruct HCs2 as (Hlr & Hvr & _).
    cbn [XAt] in HXs2. destruct HXs2 as (Hxm & Hxr & _).
    apply (MTN_simple (Hw := Hw) boot_head pc regs mem xa lg h P HCa HXa (boot_simple (Hw := Hw) regs h)).
    rewrite boot_head_len. rewrite <- Hr1, <- Hh1.
    eapply (MTN_jal (adv pc 21) r1 mem xa lg h1 0 132 P (conj Hxj (conj Hlj Hvj))
              (ltac:(rewrite Hpc2; exact Hal))).
    rewrite setReg_zero. rewrite Hpc2.
    apply (MTN_simple (Hw := Hw) boot_stub1 pc2 r1 mem xa lg h1 P HCs1 HXs1 (boot_stub1_simple (Hw := Hw) r1 h1)).
    rewrite <- Hr2, <- Hh2.
    change (length boot_stub1) with 2%nat.
    eapply (MTN_csrrw (Hw := Hw) (adv pc2 2) r2 mem xa lg h2 0 5 0x300 P (conj Hxm (conj Hlm Hvm))
              mstatus_perm mstatus_ccls
              (ltac:(intros Hk; rewrite Hx5; exact (hw_okM_mstatus_80 (Hw := Hw) h2 Hk)))).
    cbn [negb Z.eqb]. rewrite Hx5.
    change (Zmod.add (adv pc2 2) 4) with (adv (adv pc2 2) 1).
    exact (MTN_mret (adv (adv pc2 2) 1) r2 mem xa lg (csr_set h2 (lookupCSR 0x300) 0x80) P
             (conj Hxr (conj Hlr Hvr)) (hw_ok_mret _) Hnext).
  Qed.

  Theorem boot_RTN {n: nat} (pc pc2: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) P :
    CodeAt mem pc boot_prog -> XAt xa pc 22 ->
    CodeAt mem pc2 boot_stub -> XAt xa pc2 4 ->
    Utility.add (adv pc 21) (ZToReg 132) = pc2 ->
    Utility.remu pc2 (ZToReg 4) = ZToReg 0 ->
    RTsN n (StRet (boot_regs regs h) mem xa lg (hboot h)) P ->
    RTsN (length boot_head + S (length boot_stub1 + S (S n))) (St pc regs mem xa lg h) P.
  Proof.
    intros HC1 HX1 HC2 HX2 Hpc2 Hal Hnext.
    rewrite <- (boot_hw_final (Hw := Hw) regs h) in Hnext.
    refine (boot_RTN_core pc pc2 regs mem xa lg h P (boot_regs1 regs h) (boot_regs regs h) (boot_hw1 regs h) (boot_hw2 regs h)
              HC1 HX1 HC2 HX2 Hpc2 Hal eq_refl eq_refl eq_refl eq_refl _ Hnext).
    pose proof (stub1_x5 (Hw := Hw) regs h) as E. unfold boot_regs in E |- *. rewrite E.
    apply regToZ_ZToReg. rewrite Hw. split; [lia | reflexivity].
  Qed.
End KernelBootN.
