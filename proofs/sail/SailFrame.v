(** * Lemme de cadre sur la monade libre de Sail

    [nw prot m] : aucune écriture de registre de [m] ne vise un registre protégé, quelles que soient les valeurs lues
    (les autres effets, mémoire, messages, échecs, sont acceptés avec toute réponse).  [nw] se propage par [bind]
    ([nw_bind]) ; [nw_run] : si [nw prot m] et [runG m st = Some (a, st')], les registres protégés de [st'] sont ceux
    de [st].  [prot] : les registres que lit [csr_rel] ([csr_tblA]), [mst_rel], [mtv_rel], et [cur_privilege], [misa],
    [mstatus], [mtvec].

    Axiomes : aucun. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailJump.
Import Defs.
Local Open Scope Z_scope.

(** Registres protégés. *)
Definition prot (r: register) : Prop :=
  r = pmpcfg_n \/ r = pmpaddr_n \/ r = mscratch \/ r = mtval \/ r = mepc \/ r = mcause \/ r = mtvec \/ r = mstatus
  \/ r = misa \/ r = cur_privilege.

Fixpoint nw {E A: Type} (m: monad E A) : Prop :=
  match m with
  | Interface.Ret a => True
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad E A) -> Prop with
      | Interface.RegRead r _ => fun k => forall v, nw (k v)
      | Interface.RegWrite r _ v => fun k => ~ prot r /\ nw (k tt)
      | _ => fun k => forall x, nw (k x)
      end k
  end.

Lemma nw_ret {E A} (a: A) : nw (returnm a : monad E A).
Proof. exact I. Qed.

Lemma nw_bind {E A B} (m: monad E A) (f: A -> monad E B) : nw m -> (forall a, nw (f a)) -> nw (m >>= f).
Proof.
  unfold bind. induction m as [a | T o k IH]; intros Hm Hf.
  - exact (Hf a).
  - cbn [Interface.iMon_bind nw] in *. destruct o; try (intros x; apply IH; [apply Hm | exact Hf]);
      (split; [apply Hm | apply IH; [apply Hm | exact Hf]]).
Qed.

Lemma nw_bind0 {E A} (m: monad E unit) (n: monad E A) : nw m -> nw n -> nw (m >> n).
Proof. intros Hm Hn. unfold bind0. apply nw_bind; [exact Hm | intros _; exact Hn]. Qed.

(** [nw] garantit la conservation des registres protégés par [runG]. *)
Lemma nw_runG {E A} (m: monad E A) (st st': sstate) (a: A) :
  nw m -> runG m st = Some (a, st') -> forall r, prot r -> st' r = st r.
Proof.
  revert st. induction m as [a0 | T o k IH]; intros st Hn H r Hr.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [runG nw] in *. destruct o; try discriminate.
    + exact (IH _ _ (Hn _) H r Hr).
    + destruct Hn as [Hn1 Hn2]. rewrite (IH _ _ Hn2 H r Hr). apply supd_other. intros E'. apply Hn1. subst. exact Hr.
    + exact (IH _ _ (Hn _) H r Hr).
Qed.

Lemma nw_run {A} (m: monad exception A) (st st': sstate) (a: A) :
  nw m -> run m st = Some (a, st') -> forall r, prot r -> st' r = st r.
Proof. intros Hn H. rewrite run_runG in H. exact (nw_runG m st st' a Hn H). Qed.
