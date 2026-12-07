(** * Interruptions, palier 3 : les états d'arrivée de trap sans borne sur la cause.

    [KernelPhase.TrapState] borne [cause < 2^31] (traps synchrones).  Une interruption arrive avec [mcause = 2^31 + 3]
    ou [2^31 + 7] : [TrapStateG] est la même forme avec [cause < 2^32].  [TrapState_G] : tout [TrapState] est un
    [TrapStateG] ; [TrapStateG_irq] : l'entrée d'interruption [irq_entry] d'un état utilisateur est un [TrapStateG]
    (cause [irq_mcause], info nulle).  [hw_ok_trap_i_userG] : les CSR d'arrivée sont valides. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Spec.Machine riscv.Spec.Decode riscv.Spec.Primitives riscv.Platform.Memory riscv.Utility.Monads.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelUser processor.KernelPmpSnip processor.KernelPhase.
Import ListNotations.

Local Open Scope Z_scope.

Section TrapG.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation mkM := mkMetricRiscvMachine.

  Definition TrapStateG (h: HW) (s t: MPrivMachine) : Prop :=
    exists cause info mach' mc',
      @hw_ok width h /\ s.(mpcsrs) = of_hw h /\ s.(mpmode) = User /\
      0 <= cause < 2 ^ 32 /\ 0 <= info < 2 ^ width /\
      t = mkMPrivMachine (mkM mach' mc')
            (of_hw (trap_hw_i h User (regToZ_unsigned s.(mpbase).(getMachine).(RiscvMachine.getPc)) cause info))
            Machine /\
      mach'.(RiscvMachine.getPc) = trap_target h /\
      mach'.(RiscvMachine.getNextPc) = Zmod.add (trap_target h) 4 /\
      mach'.(RiscvMachine.getRegs) = s.(mpbase).(getMachine).(RiscvMachine.getRegs) /\
      mach'.(RiscvMachine.getMem) = s.(mpbase).(getMachine).(RiscvMachine.getMem) /\
      mach'.(RiscvMachine.getXAddrs) = s.(mpbase).(getMachine).(RiscvMachine.getXAddrs) /\
      mach'.(RiscvMachine.getLog) = s.(mpbase).(getMachine).(RiscvMachine.getLog).

  Lemma TrapState_G h s t : TrapState h s t -> TrapStateG h s t.
  Proof.
    intros (cause & info & mach' & mc' & H1 & H2 & H3 & (Hc0 & Hc1) & H5).
    exists cause, info, mach', mc'.
    refine (conj H1 (conj H2 (conj H3 (conj (conj Hc0 _) H5)))).
    change (2 ^ 31) with 2147483648 in Hc1. change (2 ^ 32) with 4294967296. lia.
  Qed.

  (** Les CSR de l'état d'arrivée sont valides, la cause pouvant avoir le bit 31 (interruption). *)
  Lemma hw_ok_trap_i_userG h pc cause info :
    @hw_ok width h -> 0 <= pc < 2 ^ 32 -> 0 <= cause < 2 ^ 32 -> 0 <= info < 2 ^ width ->
    @hw_ok width (trap_hw_i h User pc cause info).
  Proof.
    intros Hok Hpc Hc Hi.
    pose proof (hw_ok_mepc (Hw := Hw) h pc Hok Hpc) as H1.
    destruct H1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    destruct Hok as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17).
    cbv [hw_ok trap_hw_i hs_mepc u32 encodePrivMode] in *.
    cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp
      h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3] in *.
    subst width. change (2 ^ 32) with 4294967296 in *.
    repeat split; try assumption; first [lia | left; reflexivity | right; reflexivity].
  Qed.

  (** L'entrée d'interruption depuis un état utilisateur dont les CSR sont [of_hw h0] est un état d'arrivée de trap. *)
  Lemma TrapStateG_irq h0 m mc :
    @hw_ok width h0 ->
    TrapStateG h0 (mkMPrivMachine (mkM m mc) (of_hw h0) User)
                  (irq_entry (mkMPrivMachine (mkM m mc) (of_hw h0) User)).
  Proof.
    intros Hok. destruct m as [regs pc npc mem xa lg tr].
    pose proof (@irq_mcause_bounds width (of_hw h0)) as Hb.
    eexists (irq_mcause (of_hw h0)), 0, _, _.
    refine (conj Hok (conj eq_refl (conj eq_refl (conj _ (conj _ (conj _ _)))))).
    - change (2 ^ 32) with 4294967296. lia.
    - rewrite Hw. lia.
    - cbv [irq_entry]. cbn [mpbase getMachine getMetrics mpcsrs mpmode getPc].
      rewrite irq_final_hw. reflexivity.
    - cbv [trap_target of_hw MinimalMMIO.updatePc RiscvMachine.withNextPc RiscvMachine.getPc RiscvMachine.getNextPc
           RiscvMachine.getRegs RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog].
      cbn. repeat split; reflexivity.
  Qed.
End TrapG.
