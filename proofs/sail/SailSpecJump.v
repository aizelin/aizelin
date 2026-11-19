(** * Sauts et branchements dans la spécification [exec_free] (aligné)

    Calcule [exec_free] pour la forme commune des six branchements de riscv-coq : lecture de deux registres et du
    pc, puis [setPC] si la condition est vraie et la cible alignée.  Seul le pc suivant change (le banc de registres
    et le pc sont conservés) ; l'énoncé est existentiel parce que [setPC] met aussi les métriques à jour.  Le cas
    de la cible mal alignée (trap) n'est pas traité.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteM.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailSpec.
Local Open Scope Z_scope.
Local Open Scope alu_scope.

Section SpecJump.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation sregs := (@sregs Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).

  Lemma exec_getreg_pc rs1 rs2 {T} (K: bits 32 -> bits 32 -> bits 32 -> free _ _ T) (s: MPrivMachine) :
    exec_free (Monads.Bind (getRegister rs1) (fun x => Monads.Bind (getRegister rs2) (fun y => Monads.Bind getPC (fun pc => K x y pc)))) s
    = exec_free (K (MinimalMMIO.getReg (sregs s) rs1) (MinimalMMIO.getReg (sregs s) rs2) (spc s)) s.
  Proof.
    destruct s as [[[mm] met] c md]. cbv -[exec_free exec_aprim exec_priv exec_action]. cbn [exec_free].
    cbv [exec_aprim exec_priv exec_action lift rewrap sregs spc]. cbn [snd]. reflexivity.
  Qed.

  Lemma exec_setpc (v: bits 32) (s: MPrivMachine) :
    exists s', exec_free (setPC v) s = ONormal tt s' /\ spc s' = spc s /\ snpc s' = v /\ sregs s' = sregs s.
  Proof.
    eexists. split.
    - cbv -[exec_free exec_aprim exec_priv exec_action]. cbn [exec_free].
      cbv [exec_aprim exec_priv exec_action lift rewrap]. reflexivity.
    - unfold spc, snpc, sregs. destruct s as [[m met] c md]. destruct m. repeat split; reflexivity.
  Qed.

  Lemma exec_branch rs1 rs2 imm (c: bits 32 -> bits 32 -> bool) (s: MPrivMachine) :
    (c (MinimalMMIO.getReg (sregs s) rs1) (MinimalMMIO.getReg (sregs s) rs2) = true ->
     (remu (spc s + fromImm imm) (ZToReg 4) /= ZToReg 0) = false) ->
    exists s', exec_free (Monads.Bind (getRegister rs1) (fun x => Monads.Bind (getRegister rs2) (fun y => Monads.Bind getPC (fun pc =>
       when (c x y) (let newPC := pc + fromImm imm in
         if (remu newPC (ZToReg 4) /= ZToReg 0) : bool then raiseExceptionWithInfo (ZToReg 0) (ZToReg 0) (id newPC) else setPC newPC))))) s = ONormal tt s'
      /\ sregs s' = sregs s /\ spc s' = spc s
      /\ snpc s' = (if c (MinimalMMIO.getReg (sregs s) rs1) (MinimalMMIO.getReg (sregs s) rs2) then spc s + fromImm imm else snpc s).
  Proof.
    intros Hal. rewrite exec_getreg_pc. cbv beta.
    destruct (c (MinimalMMIO.getReg (sregs s) rs1) (MinimalMMIO.getReg (sregs s) rs2)) eqn:Ec.
    - pose proof (Hal eq_refl) as Hal'. unfold when. cbv beta zeta. rewrite Hal'. cbv iota.
      match goal with |- context [exec_free (setPC ?v) _] => destruct (exec_setpc v s) as (s1 & E1 & P1 & N1 & R1) end. exists s1. rewrite E1.
      repeat split; assumption.
    - unfold when. cbv beta zeta iota. exists s. split; [reflexivity|]. repeat split; reflexivity.
  Qed.
End SpecJump.
