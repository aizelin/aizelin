(** * L'interprète avec lectures en mémoire et barrières : [runmB]

    [runmB] est [SailRunMem.runm] où l'issue [Barrier] n'a pas d'effet sur l'état (comme [SailFence.runB] par rapport à [run]).  [runm_to_runmB] : tout calcul que [runm] mène à terme,
    [runmB] le mène au même résultat (le fetch ne contient aucune barrière).  [runB_to_runmB] : un calcul sans lecture de mémoire mené à terme par [runB] l'est par [runmB], mémoire inchangée.

    Axiomes : aucun. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRunMem Aizelin.Sail.SailFence.
Import Defs.
Local Open Scope Z_scope.

Fixpoint runmB {E A: Type} (m: monad E A) (ms: mstate) : option (A * mstate) :=
  match m with
  | Interface.Ret a => Some (a, ms)
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad E A) -> option (A * mstate) with
      | Interface.RegRead r _ => fun k => runmB (k (fst ms r)) ms
      | Interface.RegWrite r _ v => fun k => runmB (k tt) (supd (fst ms) r v, snd ms)
      | Interface.MemRead mr => fun k =>
          runmB (k (inl (Z_to_bv (8 * Interface.MemReq.size mr) (memval_nat (snd ms) (bv_unsigned (Interface.MemReq.address mr)) (N.to_nat (Interface.MemReq.size mr))),
                         Z_to_bv (Interface.MemReq.num_tag mr) 0))) ms
      | Interface.MemWrite mr value _ => fun k =>
          runmB (k (inl (Some true))) (fst ms, memwrite (snd ms) (bv_unsigned (Interface.MemReq.address mr)) (Z.of_N (Interface.MemReq.size mr)) (bv_unsigned value))
      | Interface.MemAddressAnnounce _ => fun k => runmB (k tt) ms
      | Interface.Message _ => fun k => runmB (k tt) ms
      | Interface.Barrier _ => fun k => runmB (k tt) ms
      | _ => fun _ => None
      end k
  end.

Lemma runmB_bind {E A B} (m: monad E A) (f: A -> monad E B) ms :
  runmB (m >>= f) ms = match runmB m ms with Some (a, ms') => runmB (f a) ms' | None => None end.
Proof.
  unfold bind. revert ms. induction m as [a | T o k IH]; intros ms; [reflexivity|].
  cbn [Interface.iMon_bind runmB]. destruct o; try reflexivity; apply IH.
Qed.

Lemma runm_to_runmB {E A} (m: monad E A) (ms ms': mstate) (a: A) : runm m ms = Some (a, ms') -> runmB m ms = Some (a, ms').
Proof.
  revert ms. induction m as [a0 | T o k IH]; intros ms H.
  - exact H.
  - cbn [runm runmB] in *. destruct o; try discriminate; exact (IH _ _ H).
Qed.

Lemma runB_to_runmB {A} (m: monad exception A) (st st': sstate) (a: A) (mem: pmem) :
  runB m st = Some (a, st') -> runmB m (st, mem) = Some (a, (st', mem)).
Proof.
  revert st. induction m as [a0 | T o k IH]; intros st H.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [runB runmB] in *. destruct o; try discriminate; exact (IH _ _ H).
Qed.
