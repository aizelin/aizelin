(** * La spécification de riscv-coq pour un chargement de mot (LW)

    [exec_loadw] : pour un état [s] de la plateforme privilégiée, si la garde PMP [pmp_gate Execute] accepte l'adresse
    [f (x_rs1)] sur 4 octets et si [load_bytes 4] de la mémoire de [s] rend [v], alors [exec_free] du calcul
    « lire rs1, traduire, charger un mot, écrire rd » est normal : l'état final a le banc de registres de [s] avec
    [rd := g v], la même mémoire, les mêmes CSR et le même mode ; seules les métriques changent (existentielle).
    C'est la brique spécification de l'équivalence de LW (le calcul de [Execute.execute (Lw ...)] est cette forme,
    à la conversion près, comme pour [SailSpec.exec_alu1]).

    [exec_storew] : de même pour un rangement de mot : si la garde [pmp_gate Execute] accepte l'écriture et si
    [store_bytes 4] rend [m2], l'état final a la mémoire [m2], les adresses exécutables invalidées
    ([invalidateWrittenXAddrs]), registres, CSR et mode inchangés.  La valeur écrite est [h x] avec [h] abstraite
    (instanciée par [regToInt32]) : avec [regToInt32] déplié, le [cbv] du terme monadique ne terminait pas.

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

  Lemma exec_loadw rd rs1 (f: bits 32 -> bits 32) (g: w32 -> bits 32) (s: MPrivMachine) v :
    let addr := f (MinimalMMIO.getReg (sregs s) rs1) in
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true ->
    Memory.load_bytes 4 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr = Some v ->
    exists m1, exec_free (Monads.Bind (getRegister rs1) (fun a =>
      Monads.Bind (translate Load (ZToReg 4) (f a)) (fun addr =>
        Monads.Bind (loadWord Execute addr) (fun x => setRegister rd (g x))))) s
    = ONormal tt (mkMPrivMachine (mkMetricRiscvMachine
        (RiscvMachine.withRegs (MinimalMMIO.setReg rd (g v) (sregs s)) s.(mpbase).(MetricRiscvMachine.getMachine)) m1)
        s.(mpcsrs) s.(mpmode)).
  Proof.
    intros addr Hg Hl. eexists.
    cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate load_Z]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
    cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
    match goal with |- context [pmp_gate ?a ?b ?c ?d ?e ?g] => replace (pmp_gate a b c d e g) with true by (symmetry; exact Hg) end. cbv iota. cbv [exec_load]. cbv iota.
    cbv beta in Hl. destruct (load_Z (getMem (mpbase s)) addr 4) as [z|] eqn:E; [|discriminate Hl]. injection Hl as Hv.
    match goal with |- context [load_Z ?m ?a 4] => replace (load_Z m a 4) with (Some z) by (symmetry; exact E) end.
    cbv iota. subst v. unfold sregs.
    reflexivity.
  Qed.

  Lemma exec_storew rs1 rs2 (f: bits 32 -> bits 32) (h: bits 32 -> w32) (s: MPrivMachine) m2 :
    let addr := f (MinimalMMIO.getReg (sregs s) rs1) in
    let val := h (MinimalMMIO.getReg (sregs s) rs2) in
    pmp_gate Execute s.(mpcsrs) s.(mpmode) Store (regToZ_unsigned addr) 4 = true ->
    Memory.store_bytes 4 (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr val = Some m2 ->
    exists m1, exec_free (Monads.Bind (getRegister rs1) (fun a =>
      Monads.Bind (Spec.Machine.getRegister rs2) (fun x => Spec.Machine.storeWord Spec.Machine.Execute (f a) (h x)))) s
    = ONormal tt (mkMPrivMachine (mkMetricRiscvMachine
        (RiscvMachine.withXAddrs (invalidateWrittenXAddrs 4 addr (getXAddrs s.(mpbase).(MetricRiscvMachine.getMachine)))
           (RiscvMachine.withMem m2 s.(mpbase).(MetricRiscvMachine.getMachine))) m1)
        s.(mpcsrs) s.(mpmode)).
  Proof.
    intros addr val Hg Hs. eexists.
    Timeout 30 cbv -[exec_free exec_aprim exec_priv exec_action pmp_gate invalidateWrittenXAddrs]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap sregs].
    cbn [snd fst pbase pcsrs pmode getRegs mpbase mpcsrs mpmode getMachine getMetrics withBase]. cbv iota.
    match goal with |- context [pmp_gate ?a ?b ?c ?d ?e ?g] => replace (pmp_gate a b c d e g) with true by (symmetry; exact Hg) end.
    cbv iota. cbv [exec_store]. cbv iota.
    match goal with |- context [Memory.store_bytes 4 ?m ?a ?v] => replace (Memory.store_bytes 4 m a v) with (Some m2) by (symmetry; exact Hs) end.
    cbv iota. reflexivity.
  Qed.
End T.
