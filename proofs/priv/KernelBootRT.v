(** * A2 (fin) : [boot.s] en forme « introduction ».

    [KernelBoot.boot_correct] est un triplet [Trip] (forme élimination : il suppose déjà [RT]).  Pour partir de
    l'état de reset il faut la direction inverse, comme [KernelMT.v] pour les stubs : si [RT] tient depuis l'état
    d'arrivée du [mret] ([StRet]), alors [RT] tient depuis le reset ([St pc regs mem xa h] avec le code
    d'amorçage lisible et exécutable).  [MT_simple] est le pendant de [Trip_simple] ; il manquait la règle
    [MT_lui]. *)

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

  (* Les tactiques de [KernelMT.v] sont locales à sa section : on les recopie. *)
  Ltac mloop :=
    repeat first
      [ rewrite sat_bind | rewrite sat_ret | rewrite sat_getRegister | rewrite sat_getPC | rewrite sat_leakEvent
      | rewrite sat_setRegister | rewrite sat_setPC | rewrite sat_endCycleNormal | (progress cbn beta) ].

  Ltac mfin2 :=
    cbn in *; subst;
    (split; [assumption|]); eexists _, _; (split; [reflexivity|]); cbn; repeat split; reflexivity.

  Ltac mdestr m Hpc Hnp Hr Hm Hx :=
    destruct m as [?r0 ?p0 ?n0 ?m0 ?x0 ?l0 ?t0];
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs] in Hpc, Hnp, Hr, Hm, Hx; subst.

  Ltac mprep :=
    unfold tail_of;
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I];
    mloop; cbv [Execute.execute ExecuteI.execute]; mloop;
    cbn [RiscvMachine.getPc RiscvMachine.getRegs RiscvMachine.withLeakageEvent].

  (** [lui] *)
  Lemma MT_lui pc regs mem xa h rd imm P :
    fetchable pc mem xa (IInstruction (Lui rd imm)) ->
    RTs (St (Zmod.add pc 4) (setReg rd (ZToReg imm) regs) mem xa h) P ->
    RTs (St pc regs mem xa h) P.
  Proof.
    intros Hf Hnext.
    refine (MT_tail pc regs mem xa h _ P _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx. mdestr m Hpc Hnp Hr Hm Hx.
    mprep. mfin2.
  Qed.

  (** Une suite d'instructions simples ([addi], [lui], [csrrw] de classe « cinq ») : pendant de [Trip_simple]. *)
  Lemma MT_simple L : forall pc regs mem xa h P,
    CodeAt mem pc L -> XAt xa pc (length L) -> simple_all L regs h ->
    RTs (St (adv pc (length L)) (fst (exec_list L regs h)) mem xa (snd (exec_list L regs h))) P ->
    RTs (St pc regs mem xa h) P.
  Proof.
    induction L as [|i L IH]; intros pc regs mem xa h P HC HX HS Hnext.
    - exact Hnext.
    - cbn [CodeAt] in HC. destruct HC as (Hl & Hv & HC').
      cbn [XAt length] in HX. destruct HX as (Hx & HX').
      cbn [simple_all] in HS. destruct HS as (Hok & HS').
      assert (Hf: fetchable pc mem xa i) by exact (conj Hx (conj Hl Hv)).
      cbn [length adv exec_list] in Hnext.
      pose proof (IH (Zmod.add pc 4) (fst (exec1 i regs h)) mem xa (snd (exec1 i regs h)) P HC' HX' HS' Hnext) as Hrest.
      destruct i as [ii | ? | ? | ? | ? | ? | ? | ? | ci | ?]; cbn [simple_ok] in Hok; try contradiction Hok.
      + destruct ii; try contradiction Hok.
        * exact (MT_addi _ _ _ _ _ _ _ _ P Hf Hrest).
        * exact (MT_lui _ _ _ _ _ _ _ P Hf Hrest).
      + destruct ci; try contradiction Hok.
        destruct Hok as (Hp & Hc & Hh).
        exact (MT_csrrw (Hw := Hw) _ _ _ _ _ _ _ _ P Hf Hp Hc Hh Hrest).
  Qed.

  (** [boot.s] : si [RT] tient depuis l'état d'arrivée du [mret], il tient depuis le reset. *)
  Theorem boot_RT (pc: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (h: HW) P :
    CodeAt mem pc boot_prog -> XAt xa pc 23 ->
    RTs (StRet (fst (exec_list boot_head regs h)) mem xa (hboot h)) P ->
    RTs (St pc regs mem xa h) P.
  Proof.
    intros HC HX Hnext.
    unfold boot_prog in HC. apply CodeAt_app in HC. destruct HC as [HC1 HC2].
    replace 23%nat with (length boot_head + 1)%nat in HX by reflexivity.
    apply XAt_add in HX. destruct HX as [HX1 HX2].
    cbn [length CodeAt XAt] in HC2, HX2.
    destruct HC2 as (Hl & Hv & _). destruct HX2 as (Hx & _).
    apply (MT_simple boot_head pc regs mem xa h P HC1 HX1 (boot_simple (Hw := Hw) regs h)).
    rewrite (boot_hw_final (Hw := Hw)).
    exact (MT_mret (adv pc (length boot_head)) (fst (exec_list boot_head regs h)) mem xa (hboot h) P
             (conj Hx (conj Hl Hv)) (hw_ok_mret (hboot h)) Hnext).
  Qed.
End KernelBootRT.
