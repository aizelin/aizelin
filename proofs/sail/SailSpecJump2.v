(** * Sauts avec lien dans la spécification [exec_free] (aligné)

    Calcule [exec_free] pour [JAL] et [JALR] de riscv-coq : lecture du pc (et de [rs1]), puis [rd := pc + 4] et
    [setPC] si la cible est alignée.  Le banc de registres est celui de [upd_regs s rd (pc + 4)], le pc est conservé,
    le pc suivant vaut la cible ; l'énoncé est existentiel parce que [setPC] met aussi les métriques à jour.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteM.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailSpec Aizelin.Sail.SailSpecJump.
Local Open Scope Z_scope.
Local Open Scope alu_scope.

Section SpecJump2.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation sregs := (@sregs Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).
  Local Notation upd_regs := (@upd_regs Mem Registers).

  Lemma exec_getpc {T} (K: bits 32 -> free _ _ T) (s: MPrivMachine) :
    exec_free (Monads.Bind getPC (fun pc => K pc)) s = exec_free (K (spc s)) s.
  Proof.
    destruct s as [[[mm] met] c md]. cbv -[exec_free exec_aprim exec_priv exec_action]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap sregs spc]. cbn [snd]. reflexivity.
  Qed.

  Lemma exec_getreg_pc1 rs1 {T} (K: bits 32 -> bits 32 -> free _ _ T) (s: MPrivMachine) :
    exec_free (Monads.Bind (getRegister rs1) (fun x => Monads.Bind getPC (fun pc => K x pc))) s
    = exec_free (K (MinimalMMIO.getReg (sregs s) rs1) (spc s)) s.
  Proof.
    destruct s as [[[mm] met] c md]. cbv -[exec_free exec_aprim exec_priv exec_action]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap sregs spc]. cbn [snd]. reflexivity.
  Qed.

  Lemma exec_setreg_k rd (v: bits 32) {T} (K: unit -> free _ _ T) (s: MPrivMachine) :
    exec_free (Monads.Bind (setRegister rd v) K) s = exec_free (K tt) (upd_regs s rd v).
  Proof.
    destruct s as [[[mm] met] c md]. cbv -[exec_free exec_aprim exec_priv exec_action]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap sregs spc upd_regs]. cbn [snd]. reflexivity.
  Qed.

  Lemma spc_upd s rd v : spc (upd_regs s rd v) = spc s.
  Proof. unfold spc, upd_regs. destruct s as [[m met] c md]. destruct m. reflexivity. Qed.

  Lemma snpc_upd s rd v : snpc (upd_regs s rd v) = snpc s.
  Proof. unfold snpc, upd_regs. destruct s as [[m met] c md]. destruct m. reflexivity. Qed.

  Lemma exec_jal rd imm (s: MPrivMachine) :
    (remu (spc s + fromImm imm) (ZToReg 4) /= ZToReg 0) = false ->
    exists s', exec_free (Monads.Bind getPC (fun pc => let newPC := pc + fromImm imm in
         if (remu newPC (ZToReg 4) /= ZToReg 0) : bool then raiseExceptionWithInfo (ZToReg 0) (ZToReg 0) (id newPC)
         else Monads.Bind (setRegister rd (pc + ZToReg 4)) (fun _ => setPC newPC))) s = ONormal tt s'
      /\ sregs s' = sregs (upd_regs s rd (spc s + ZToReg 4)) /\ spc s' = spc s /\ snpc s' = spc s + fromImm imm.
  Proof.
    intros Hal. rewrite exec_getpc. cbv beta zeta. rewrite Hal. cbv iota. rewrite exec_setreg_k.
    match goal with |- context [exec_free (setPC ?v) ?t] => destruct (exec_setpc v t) as (s1 & E1 & P1 & N1 & R1) end.
    exists s1. rewrite E1. rewrite spc_upd in P1. repeat split; assumption.
  Qed.

  Lemma exec_jalr rd rs1 imm (s: MPrivMachine) :
    (remu (and (MinimalMMIO.getReg (sregs s) rs1 + fromImm imm) (lnot (ZToReg 1))) (ZToReg 4) /= ZToReg 0) = false ->
    exists s', exec_free (Monads.Bind (getRegister rs1) (fun x => Monads.Bind getPC (fun pc =>
         let newPC := and (x + fromImm imm) (lnot (ZToReg 1)) in
         if (remu newPC (ZToReg 4) /= ZToReg 0) : bool then raiseExceptionWithInfo (ZToReg 0) (ZToReg 0) (id newPC)
         else Monads.Bind (setRegister rd (pc + ZToReg 4)) (fun _ => setPC newPC)))) s = ONormal tt s'
      /\ sregs s' = sregs (upd_regs s rd (spc s + ZToReg 4)) /\ spc s' = spc s
      /\ snpc s' = and (MinimalMMIO.getReg (sregs s) rs1 + fromImm imm) (lnot (ZToReg 1)).
  Proof.
    intros Hal. rewrite exec_getreg_pc1. cbv beta zeta. rewrite Hal. cbv iota. rewrite exec_setreg_k.
    match goal with |- context [exec_free (setPC ?v) ?t] => destruct (exec_setpc v t) as (s1 & E1 & P1 & N1 & R1) end.
    exists s1. rewrite E1. rewrite spc_upd in P1. repeat split; assumption.
  Qed.
End SpecJump2.
