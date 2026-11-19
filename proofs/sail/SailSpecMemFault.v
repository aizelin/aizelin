(** * La spécification de riscv-coq pour un chargement ou un rangement refusé par la PMP

    Si [pmp_gate] refuse l'accès, [exec_free] du calcul de LW (ou SW) est une fin anticipée [OEarly s'] où [s'] est l'état
    de [pmp_fault] : cause 5 (chargement) ou 7 (rangement), [mtval] = l'adresse, [mepc] = le pc, mode Machine, pc = base de
    [mtvec] ; c'est [exc_final] ([SailInvMsExc.v]).  Les registres et la mémoire ne changent pas.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteM.
Require Import riscv.Spec.Primitives riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailSpec Aizelin.Sail.SailInvMsExc.
Require Import riscv.Platform.Memory.
Require Import riscv.Spec.Machine riscv.Spec.Primitives.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

  Lemma exec_loadw_fault rd rs1 (f: bits 32 -> bits 32) (g: w32 -> bits 32) (s: MPrivMachine) :
    let addr := f (MinimalMMIO.getReg (sregs s) rs1) in
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = false ->
    exists s', exec_free (Monads.Bind (getRegister rs1) (fun a =>
      Monads.Bind (translate Load (ZToReg 4) (f a)) (fun addr =>
        Monads.Bind (loadWord Execute addr) (fun x => setRegister rd (g x))))) s = OEarly s'
      /\ exc_final s s' 5 (regToZ_unsigned addr).
  Proof.
    intros addr Hg. eexists. split.
    - cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate load_Z]. cbn [exec_free].
      cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
      cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
      match goal with |- context [pmp_gate ?a ?b ?c ?d ?e ?g] => replace (pmp_gate a b c d e g) with false by (symmetry; exact Hg) end.
      cbv iota. reflexivity.
    - destruct s as [[m mt] cs md]. destruct m. unfold exc_final. cbv [pmp_fault pmp_fault_final MinimalMMIO.updatePc RiscvMachine.withNextPc sregs spc snpc].
      cbn. repeat split; reflexivity.
  Qed.

  Lemma exec_loadh_fault rd rs1 (f: bits 32 -> bits 32) (g: w16 -> bits 32) (s: MPrivMachine) :
    let addr := f (MinimalMMIO.getReg (sregs s) rs1) in
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 2 = false ->
    exists s', exec_free (Monads.Bind (getRegister rs1) (fun a =>
      Monads.Bind (translate Load (ZToReg 2) (f a)) (fun addr =>
        Monads.Bind (loadHalf Execute addr) (fun x => setRegister rd (g x))))) s = OEarly s'
      /\ exc_final s s' 5 (regToZ_unsigned addr).
  Proof.
    intros addr Hg. eexists. split.
    - cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate load_Z]. cbn [exec_free].
      cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
      cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
      match goal with |- context [pmp_gate ?a ?b ?c ?d ?e ?g] => replace (pmp_gate a b c d e g) with false by (symmetry; exact Hg) end.
      cbv iota. reflexivity.
    - destruct s as [[m mt] cs md]. destruct m. unfold exc_final. cbv [pmp_fault pmp_fault_final MinimalMMIO.updatePc RiscvMachine.withNextPc sregs spc snpc].
      cbn. repeat split; reflexivity.
  Qed.

  Lemma exec_loadb_fault rd rs1 (f: bits 32 -> bits 32) (g: w8 -> bits 32) (s: MPrivMachine) :
    let addr := f (MinimalMMIO.getReg (sregs s) rs1) in
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 1 = false ->
    exists s', exec_free (Monads.Bind (getRegister rs1) (fun a =>
      Monads.Bind (translate Load (ZToReg 1) (f a)) (fun addr =>
        Monads.Bind (loadByte Execute addr) (fun x => setRegister rd (g x))))) s = OEarly s'
      /\ exc_final s s' 5 (regToZ_unsigned addr).
  Proof.
    intros addr Hg. eexists. split.
    - cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate load_Z]. cbn [exec_free].
      cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
      cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
      match goal with |- context [pmp_gate ?a ?b ?c ?d ?e ?g] => replace (pmp_gate a b c d e g) with false by (symmetry; exact Hg) end.
      cbv iota. reflexivity.
    - destruct s as [[m mt] cs md]. destruct m. unfold exc_final. cbv [pmp_fault pmp_fault_final MinimalMMIO.updatePc RiscvMachine.withNextPc sregs spc snpc].
      cbn. repeat split; reflexivity.
  Qed.

  Lemma exec_storew_fault rs1 rs2 (f: bits 32 -> bits 32) (h: bits 32 -> w32) (s: MPrivMachine) :
    let addr := f (MinimalMMIO.getReg (sregs s) rs1) in
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Store (regToZ_unsigned addr) 4 = false ->
    exists s', exec_free (Monads.Bind (getRegister rs1) (fun a =>
      Monads.Bind (Spec.Machine.getRegister rs2) (fun x => Spec.Machine.storeWord Spec.Machine.Execute (f a) (h x)))) s = OEarly s'
      /\ exc_final s s' 7 (regToZ_unsigned addr).
  Proof.
    intros addr Hg. eexists. split.
    - cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate invalidateWrittenXAddrs]. cbn [exec_free].
      cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
      cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
      match goal with |- context [pmp_gate ?a ?b ?c ?d ?e ?g] => replace (pmp_gate a b c d e g) with false by (symmetry; exact Hg) end.
      cbv iota. reflexivity.
    - destruct s as [[m mt] cs md]. destruct m. unfold exc_final. cbv [pmp_fault pmp_fault_final MinimalMMIO.updatePc RiscvMachine.withNextPc sregs spc snpc].
      cbn. repeat split; reflexivity.
  Qed.

  Lemma exec_storeh_fault rs1 rs2 (f: bits 32 -> bits 32) (h: bits 32 -> w16) (s: MPrivMachine) :
    let addr := f (MinimalMMIO.getReg (sregs s) rs1) in
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Store (regToZ_unsigned addr) 2 = false ->
    exists s', exec_free (Monads.Bind (getRegister rs1) (fun a =>
      Monads.Bind (Spec.Machine.getRegister rs2) (fun x => Spec.Machine.storeHalf Spec.Machine.Execute (f a) (h x)))) s = OEarly s'
      /\ exc_final s s' 7 (regToZ_unsigned addr).
  Proof.
    intros addr Hg. eexists. split.
    - cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate invalidateWrittenXAddrs]. cbn [exec_free].
      cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
      cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
      match goal with |- context [pmp_gate ?a ?b ?c ?d ?e ?g] => replace (pmp_gate a b c d e g) with false by (symmetry; exact Hg) end.
      cbv iota. reflexivity.
    - destruct s as [[m mt] cs md]. destruct m. unfold exc_final. cbv [pmp_fault pmp_fault_final MinimalMMIO.updatePc RiscvMachine.withNextPc sregs spc snpc].
      cbn. repeat split; reflexivity.
  Qed.

  Lemma exec_storeb_fault rs1 rs2 (f: bits 32 -> bits 32) (h: bits 32 -> w8) (s: MPrivMachine) :
    let addr := f (MinimalMMIO.getReg (sregs s) rs1) in
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Store (regToZ_unsigned addr) 1 = false ->
    exists s', exec_free (Monads.Bind (getRegister rs1) (fun a =>
      Monads.Bind (Spec.Machine.getRegister rs2) (fun x => Spec.Machine.storeByte Spec.Machine.Execute (f a) (h x)))) s = OEarly s'
      /\ exc_final s s' 7 (regToZ_unsigned addr).
  Proof.
    intros addr Hg. eexists. split.
    - cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate invalidateWrittenXAddrs]. cbn [exec_free].
      cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
      cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
      match goal with |- context [pmp_gate ?a ?b ?c ?d ?e ?g] => replace (pmp_gate a b c d e g) with false by (symmetry; exact Hg) end.
      cbv iota. reflexivity.
    - destruct s as [[m mt] cs md]. destruct m. unfold exc_final. cbv [pmp_fault pmp_fault_final MinimalMMIO.updatePc RiscvMachine.withNextPc sregs spc snpc].
      cbn. repeat split; reflexivity.
  Qed.

  (** Fetch refusé : l'instruction lue à [addr] (le pc), accès [Instr], 4 octets. *)
  Lemma exec_fetch_fault (s: MPrivMachine) (addr: bits 32) :
    pmp_gate Fetch s.(mpcsrs) s.(mpmode) (ld_access Fetch) (regToZ_unsigned addr) 4 = false ->
    exists s', exec_free (Spec.Machine.loadWord Fetch addr) s = OEarly s'
      /\ exc_final s s' 1 (regToZ_unsigned addr).
  Proof.
    intros Hg. eexists. split.
    - cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate load_Z]. cbn [exec_free].
      cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
      cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
      match goal with |- context [pmp_gate ?a ?b ?c ?d ?e ?g] => replace (pmp_gate a b c d e g) with false by (symmetry; exact Hg) end.
      cbv iota. reflexivity.
    - destruct s as [[m mt] cs md]. destruct m. unfold exc_final. cbv [pmp_fault pmp_fault_final MinimalMMIO.updatePc RiscvMachine.withNextPc sregs spc snpc].
      cbn. repeat split; reflexivity.
  Qed.
End T.
