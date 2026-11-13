(** * La spécification de riscv-coq pour un chargement de demi-mot (LH, LHU)

    [exec_load2] : comme [SailSpecMem.exec_loadw] pour [loadHalf] (garde [pmp_gate Execute] sur 2 octet(s), [load_bytes 2]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteM.
Require Import riscv.Spec.Primitives riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.Primitives.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailSpec.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

  Lemma exec_load2 rd rs1 (f: bits 32 -> bits 32) (g: w16 -> bits 32) (s: MPrivMachine) v :
    let addr := f (MinimalMMIO.getReg (sregs s) rs1) in
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = true ->
    Memory.load_bytes 2 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr = Some v ->
    exists m1, exec_free (Monads.Bind (getRegister rs1) (fun a =>
      Monads.Bind (translate Load (ZToReg 2) (f a)) (fun addr =>
        Monads.Bind (loadHalf Execute addr) (fun x => setRegister rd (g x))))) s
    = ONormal tt (mkMPrivMachine (mkMetricRiscvMachine
        (RiscvMachine.withRegs (MinimalMMIO.setReg rd (g v) (sregs s)) s.(mpbase).(MetricRiscvMachine.getMachine)) m1)
        s.(mpcsrs) s.(mpmode)).
  Proof.
    intros addr Hg Hl. eexists.
    cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate load_Z]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
    cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
    match goal with |- context [pmp_gate ?a ?b ?c ?d ?e ?g] => replace (pmp_gate a b c d e g) with true by (symmetry; exact Hg) end. cbv iota. cbv [exec_load]. cbv iota.
    cbv beta in Hl. destruct (load_Z (getMem (mpbase s)) addr 2) as [z|] eqn:E; [|discriminate Hl]. injection Hl as Hv.
    match goal with |- context [load_Z ?m ?a 2] => replace (load_Z m a 2) with (Some z) by (symmetry; exact E) end.
    cbv iota. subst v. unfold sregs.
    reflexivity.
  Qed.

End T.
