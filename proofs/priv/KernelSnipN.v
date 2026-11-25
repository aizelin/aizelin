(** * T14 lot 3c : la routine PMP (KernelPmpSnip) et les suites d'instructions simples avec compte (engendré par
    scripts/mk-mtn.py à partir de la section [KernelSnipRT] de KernelPmpSnip.v).  [MTN_snip] : 15 instructions. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import coqutil.Z.bitblast.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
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
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform.
Require Import processor.PmpSpec.
Require Import processor.CsrSpec.
Require Import processor.KernelModel.
Require Import processor.KernelProg.
Require Import processor.KernelStep.
Require Import processor.KernelMem.
Require Import processor.KernelRuns.
Require Import processor.KernelRT.
Require Import processor.KernelTrip.
Require Import processor.KernelSaves.
Require Import processor.KernelEntry.
Require Import processor.KernelPmpProc processor.KernelConf2 processor.KernelPhase processor.KernelUT processor.KernelMT.
Import ListNotations.

Require Import processor.KernelPmpSnip processor.KernelMTN processor.KernelCount.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelSnipN.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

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
  Lemma MTN_lui pc regs mem xa lg h rd imm P {n: nat} :
    fetchable pc mem xa (IInstruction (Lui rd imm)) ->
    RTsN n (St (Zmod.add pc 4) (setReg rd (ZToReg imm) regs) mem xa lg h) P ->
    RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hnext.
    refine (MTN_tail pc regs mem xa lg h _ P _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx.
    mprep. mfin2.
  Qed.

  (** [jalr] *)
  Lemma MTN_jalr pc regs mem xa lg h rd rs imm P {n: nat} :
    fetchable pc mem xa (IInstruction (Jalr rd rs imm)) ->
    Utility.remu (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1))) (ZToReg 4) = ZToReg 0 ->
    RTsN n (St (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1)))
            (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h) P ->
    RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hal Hnext.
    refine (MTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx.
    mprep.
    rewrite Hal.
    match goal with |- context [if ?c then _ else _] => replace c with false by (symmetry; exact (negb_reg_eqb_refl _)) end.
    cbn iota. mloop.
    mfin2.
  Qed.

  (** Une suite d'instructions simples ([addi], [lui], [csrrw] de classe « cinq ») : pendant de [Trip_simple]. *)
  Lemma MTN_simple L {n: nat} : forall pc regs mem xa lg h P,
    CodeAt mem pc L -> XAt xa pc (length L) -> simple_all L regs h ->
    RTsN n (St (adv pc (length L)) (fst (exec_list L regs h)) mem xa lg (snd (exec_list L regs h))) P ->
    RTsN (length L + n) (St pc regs mem xa lg h) P.
  Proof.
    induction L as [|i L IH]; intros pc regs mem xa lg h P HC HX HS Hnext.
    - exact Hnext.
    - cbn [CodeAt] in HC. destruct HC as (Hl & Hv & HC').
      cbn [XAt length] in HX. destruct HX as (Hx & HX').
      cbn [simple_all] in HS. destruct HS as (Hok & HS').
      assert (Hf: fetchable pc mem xa i) by exact (conj Hx (conj Hl Hv)).
      cbn [length adv exec_list] in Hnext.
      pose proof (IH (Zmod.add pc 4) (fst (exec1 i regs h)) mem xa lg (snd (exec1 i regs h)) P HC' HX' HS' Hnext) as Hrest.
      destruct i as [ii | ? | ? | ? | ? | ? | ? | ? | ci | ?]; cbn [simple_ok] in Hok; try contradiction Hok.
      + destruct ii; try contradiction Hok.
        * exact (MTN_addi _ _ _ _ _ _ _ _ _ P Hf Hrest).
        * exact (MTN_lui _ _ _ _ _ _ _ _ P Hf Hrest).
      + destruct ci; try contradiction Hok.
        destruct Hok as (Hp & Hc & Hh).
        exact (MTN_csrrw (Hw := Hw) _ _ _ _ _ _ _ _ _ P Hf Hp Hc Hh Hrest).
  Qed.

  (** La routine du processus [c], forme introduction. *)
  Lemma MTN_snip c pc0 regs mem xa lg h P {n: nat} :
    (c = cfgP0 \/ c = cfgP1 \/ c = cfgP2) -> CodeAt mem pc0 (snip_prog c) -> XAt xa pc0 15 ->
    Zmod.unsigned (getReg regs 1) mod 4 = 0 ->
    RTsN n (St (getReg regs 1) (fst (exec_list (snip_head c) regs h)) mem xa lg (hs_pmp h c)) P ->
    RTsN (15 + n) (St pc0 regs mem xa lg h) P.
  Proof.
    intros Hc HC HX Hal Hnext.
    unfold snip_prog in HC. apply CodeAt_app in HC as [HC1 HC2].
    pose proof (snip_len c Hc) as Hlen.
    replace 15%nat with (length (snip_head c) + 1)%nat in HX by (rewrite Hlen; reflexivity).
    apply XAt_add in HX as [HX1 HX2].
    replace (15 + n)%nat with (length (snip_head c) + (1 + n))%nat by (rewrite Hlen; reflexivity).
    apply (MTN_simple (snip_head c) pc0 regs mem xa lg h P HC1 HX1 (snip_simple (Hw := Hw) c regs h)).
    rewrite (snip_hw (Hw := Hw) c regs h Hc).
    cbn [CodeAt XAt] in HC2, HX2. destruct HC2 as (Hl & Hv & _). destruct HX2 as (Hx & _).
    set (regs1 := fst (exec_list (snip_head c) regs h)) in *.
    assert (Hr1: getReg regs1 1 = getReg regs 1) by (apply (snip_regs (Hw := Hw)); [exact Hc | lia]).
    destruct (jalr_target_aligned (Hw := Hw) (getReg regs 1) Hal) as [Et Ea].
    refine (MTN_jalr (adv pc0 (length (snip_head c))) regs1 mem xa lg (hs_pmp h c) 0 1 0 P (conj Hx (conj Hl Hv)) _ _);
      rewrite Hr1, Et; [exact Ea |].
    exact Hnext.
  Qed.
End KernelSnipN.
