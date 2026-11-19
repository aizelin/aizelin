(** * Lien du fetch Sail avec celui de la spécification (première brique d'un pas complet)

    Côté spécification : [exec_fetchw] : si [pmp_gate] accepte la lecture de l'instruction (accès [Fetch], 4 octets) et si les quatre octets sont en mémoire,
    [exec_free (loadWord Fetch addr)] rend l'instruction lue sans rien changer (hors compteurs de métriques).

    Axiomes : aucun (hors ceux d'[exec_free]). *)

From Stdlib Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteM.
Require Import riscv.Spec.Primitives riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailSpec Aizelin.Sail.SailInvMsExc Aizelin.Sail.SailSpecMemFault.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

  Lemma exec_fetchw (s: MPrivMachine) (addr: bits 32) (v: w32) :
    pmp_gate Fetch s.(mpcsrs) s.(mpmode) (ld_access Fetch) (regToZ_unsigned addr) 4 = true ->
    isXAddr4B addr (getXAddrs s.(mpbase).(MetricRiscvMachine.getMachine)) = true ->
    Memory.load_bytes 4 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr = Some v ->
    exists m1, exec_free (Spec.Machine.loadWord Fetch addr) s
      = ONormal v (mkMPrivMachine (mkMetricRiscvMachine s.(mpbase).(MetricRiscvMachine.getMachine) m1) s.(mpcsrs) s.(mpmode)).
  Proof.
    intros Hg Hx Hl. eexists.
    cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate load_Z isXAddr4B]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
    cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
    match goal with |- context [if ?c then _ else _] => replace c with true by (symmetry; exact Hg) end.
    cbv iota. cbv [exec_load]. cbv iota.
    cbv beta in Hx. match goal with |- context [isXAddr4B ?a ?x] => replace (isXAddr4B a x) with true by (symmetry; exact Hx) end. cbv iota.
    cbv beta in Hl. destruct (load_Z (getMem (mpbase s)) addr 4) as [z|] eqn:E; [|discriminate Hl]. injection Hl as Hv.
    match goal with |- context [load_Z ?m ?a 4] => replace (load_Z m a 4) with (Some z) by (symmetry; exact E) end.
    cbv iota. rewrite <- Hv. unfold sregs.
    reflexivity.
  Qed.
End T.
