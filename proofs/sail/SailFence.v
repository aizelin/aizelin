(** * FENCE et FENCE.I : modèle Sail et spécification

    Le modèle Sail exprime [fence] et [fence.i] par un effet de barrière ([Interface.Barrier]) que l'interprète [run]
    refuse.  [runB] est [run] où une barrière est sans effet sur l'état (un seul cœur, sans cache ni
    réordonnancement : c'est le choix de la spécification, [patches/riscv-coq/0002], qui traite [fence] et [fence.i]
    comme des nop).  Ce choix d'interprétation est le seul ajout à [run].

    Théorèmes : [equiv_FENCE], [equiv_FENCE_TSO] et [equiv_FENCEI] : pour tous les champs, quel que soit le privilège et [menvcfg],
    [senvcfg], [henvcfg], le modèle Sail rend [RETIRE_SUCCESS] sans modifier l'état, la spécification rend l'issue
    normale sans modifier l'état, et la relation [rel] est conservée.

    Restrictions : pas de décodage ici ; l'effet de barrière n'est pas observé (pas de modèle mémoire concurrent).

    Axiomes : aucun (hors ceux de [exec_free]). *)

From Stdlib Require Import ZArith List.
From SailStdpp Require Import Base.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv.
Import Defs.
Local Open Scope Z_scope.

Fixpoint runB {A: Type} (m: monad exception A) (st: sstate) : option (A * sstate) :=
  match m with
  | Interface.Ret a => Some (a, st)
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad exception A) -> option (A * sstate) with
      | Interface.RegRead r _ => fun k => runB (k (st r)) st
      | Interface.RegWrite r _ v => fun k => runB (k tt) (supd st r v)
      | Interface.Message _ => fun k => runB (k tt) st
      | Interface.Barrier _ => fun k => runB (k tt) st
      | _ => fun _ => None
      end k
  end.

Lemma runB_ret {A} (a: A) st : runB (returnM a) st = Some (a, st).
Proof. reflexivity. Qed.

Lemma runB_bind {A B} (m: monad exception A) (f: A -> monad exception B) st :
  runB (m >>= f) st = match runB m st with Some (a, st') => runB (f a) st' | None => None end.
Proof.
  unfold bind. revert st. induction m as [a | T o k IH]; intros st; [reflexivity|].
  cbn [Interface.iMon_bind runB].
  destruct o; try reflexivity; apply IH.
Qed.

Lemma runB_bind0 {A} (m: monad exception unit) (n: monad exception A) st :
  runB (m >> n) st = match runB m st with Some (_, st') => runB n st' | None => None end.
Proof. unfold bind0. rewrite runB_bind. reflexivity. Qed.

Lemma runB_barrier b st : runB (sail_barrier b) st = Some (tt, st).
Proof. reflexivity. Qed.

Lemma runB_read_reg r st : runB (read_reg r) st = Some (st r, st).
Proof. reflexivity. Qed.

Lemma runB_fiom st : exists b, runB (is_fiom_active tt) st = Some (b, st).
Proof.
  unfold is_fiom_active. rewrite runB_bind, runB_read_reg.
  destruct (st cur_privilege); repeat (rewrite runB_bind, runB_read_reg); rewrite ?runB_ret; eexists; reflexivity.
Qed.

Lemma runB_generate_event e st : runB (generate_event e) st = Some (tt, st).
Proof. unfold generate_event. rewrite runB_bind, runB_read_reg. reflexivity. Qed.

Lemma runB_execute_FENCE fm pred succ rs rd st :
  runB (execute_FENCE fm pred succ rs rd) st = Some (RETIRE_SUCCESS, st).
Proof.
  unfold execute_FENCE. rewrite runB_bind. destruct (runB_fiom st) as [b Hb]. rewrite Hb. cbv beta iota.
  rewrite runB_bind0, runB_bind0.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [rewrite runB_barrier | rewrite runB_ret]; cbv iota beta; rewrite runB_generate_event, runB_ret; reflexivity.
Qed.

Lemma runB_execute_FENCEI f rs rd st :
  runB (execute_FENCEI f rs rd) st = Some (RETIRE_SUCCESS, st).
Proof. reflexivity. Qed.

Lemma runB_execute_FENCE_TSO st : runB (execute_FENCE_TSO tt) st = Some (RETIRE_SUCCESS, st).
Proof. reflexivity. Qed.

Lemma run_runB {A} (m: monad exception A) st r : run m st = Some r -> runB m st = Some r.
Proof.
  revert st r. induction m as [a | T o k IH]; intros st r H; [exact H|].
  destruct o; cbn [run runB] in *; try discriminate; apply IH; exact H.
Qed.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem equiv_FENCE st s fm pred succ rs rd P S : rel st s ->
    exists st' s', runB (execute_FENCE fm pred succ rs rd) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (IInstruction (Fence P S))) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hrel. exists st, s. split; [apply runB_execute_FENCE|]. split; [reflexivity | exact Hrel].
  Qed.

  Theorem equiv_FENCEI st s f rs rd : rel st s ->
    exists st' s', runB (execute_FENCEI f rs rd) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (IInstruction Fence_i)) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hrel. exists st, s. split; [apply runB_execute_FENCEI|]. split; [reflexivity | exact Hrel].
  Qed.

  Theorem equiv_FENCE_TSO st s P S : rel st s ->
    exists st' s', runB (execute_FENCE_TSO tt) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (IInstruction (Fence P S))) s = ONormal tt s' /\ rel st' s'.
  Proof.
    intros Hrel. exists st, s. split; [apply runB_execute_FENCE_TSO|]. split; [reflexivity | exact Hrel].
  Qed.
End T.
