(** * FENCE, FENCE.TSO et FENCE.I : [InvM] conservé

    Sous [runB] ([SailFence] : l'effet de barrière est sans effet sur l'état, comme dans la spécification), Sail rend [RETIRE_SUCCESS] sans modifier l'état et
    la spécification rend l'issue normale sans modifier l'état (quels que soient le privilège et les champs) : [InvM] est conservé trivialement, privilège
    inchangé.  Ce sont les versions [InvM_*] des trois équivalences [equiv_FENCE], [equiv_FENCE_TSO] et [equiv_FENCEI], pour les composer avec les autres
    [InvM_*] ; la différence avec elles tient à l'état d'arrivée, identique à celui de départ.

    Axiomes : ceux de [SailFence] (aucun hors [functional_extensionality_dep]). *)

From Stdlib Require Import ZArith List.
From SailStdpp Require Import Base.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailFence
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs.
Import Defs.
Local Open Scope Z_scope.

Section F.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_FENCE (st: sstate) (s: MPrivMachine) fm pred succ rs rd P S :
    InvM st (mpcsrs s) ->
    exists st' s', runB (execute_FENCE fm pred succ rs rd) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (IInstruction (Fence P S))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = st cur_privilege.
  Proof.
    intros HI. exists st, s. refine (conj (runB_execute_FENCE fm pred succ rs rd st) (conj eq_refl (conj HI eq_refl))).
  Qed.

  Theorem InvM_FENCE_TSO (st: sstate) (s: MPrivMachine) P S :
    InvM st (mpcsrs s) ->
    exists st' s', runB (execute_FENCE_TSO tt) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (IInstruction (Fence P S))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = st cur_privilege.
  Proof.
    intros HI. exists st, s. refine (conj (runB_execute_FENCE_TSO st) (conj eq_refl (conj HI eq_refl))).
  Qed.

  Theorem InvM_FENCEI (st: sstate) (s: MPrivMachine) f rs rd :
    InvM st (mpcsrs s) ->
    exists st' s', runB (execute_FENCEI f rs rd) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (IInstruction Fence_i)) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = st cur_privilege.
  Proof.
    intros HI. exists st, s. refine (conj (runB_execute_FENCEI f rs rd st) (conj eq_refl (conj HI eq_refl))).
  Qed.
End F.
