(** * Cadre de [nextPC] sur la monade libre de Sail

    [nwn m] : aucune écriture de registre de [m] ne vise [nextPC], quelles que soient les valeurs lues (comme [SailFrame.nw] pour les registres protégés, avec
    [nextPC] à la place).  [nwn_run] : si [nwn m] et [run m st = Some (a, st')], alors [st' nextPC = st nextPC].  Les sept classes d'instructions de calcul
    ([RTYPE], [ITYPE], [SHIFTIOP], [UTYPE], [MUL], [DIV], [REM]) n'écrivent que des registres entiers : [nwn_RTYPE], etc.

    Sert à [SailStepA] : [nextPC] écrit par le pas de Sail avant [execute] est encore celui que lit [tick_pc] après.

    Axiomes : aucun. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailJump Aizelin.Sail.SailFrame.
Import Defs.
Local Open Scope Z_scope.

Fixpoint nwn {E A: Type} (m: monad E A) : Prop :=
  match m with
  | Interface.Ret a => True
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad E A) -> Prop with
      | Interface.RegRead r _ => fun k => forall v, nwn (k v)
      | Interface.RegWrite r _ v => fun k => r <> nextPC /\ nwn (k tt)
      | _ => fun k => forall x, nwn (k x)
      end k
  end.

Lemma nwn_ret {E A} (a: A) : nwn (returnm a : monad E A).
Proof. exact I. Qed.

Lemma nwn_bind {E A B} (m: monad E A) (f: A -> monad E B) : nwn m -> (forall a, nwn (f a)) -> nwn (m >>= f).
Proof.
  unfold bind. induction m as [a | T o k IH]; intros Hm Hf.
  - exact (Hf a).
  - cbn [Interface.iMon_bind nwn] in *. destruct o; try (intros x; apply IH; [apply Hm | exact Hf]);
      (split; [apply Hm | apply IH; [apply Hm | exact Hf]]).
Qed.

Lemma nwn_bind0 {E A} (m: monad E unit) (n: monad E A) : nwn m -> nwn n -> nwn (m >> n).
Proof. intros Hm Hn. unfold bind0. apply nwn_bind; [exact Hm | intros _; exact Hn]. Qed.

Lemma nwn_runG {E A} (m: monad E A) (st st': sstate) (a: A) :
  nwn m -> runG m st = Some (a, st') -> st' nextPC = st nextPC.
Proof.
  revert st. induction m as [a0 | T o k IH]; intros st Hn H.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [runG nwn] in *. destruct o; try discriminate.
    + exact (IH _ _ (Hn _) H).
    + destruct Hn as [Hn1 Hn2]. rewrite (IH _ _ Hn2 H). apply supd_other. intros E'. apply Hn1. first [exact E' | exact (eq_sym E')].
    + exact (IH _ _ (Hn _) H).
Qed.

Lemma nwn_run {A} (m: monad exception A) (st st': sstate) (a: A) :
  nwn m -> run m st = Some (a, st') -> st' nextPC = st nextPC.
Proof. intros Hn H. rewrite run_runG in H. exact (nwn_runG m st st' a Hn H). Qed.

Ltac nwnleaf := cbn [nwn]; repeat first [ exact I | intro | (split; [let Hp := fresh "Hp" in intro Hp; discriminate Hp | ]) ].

Lemma nwn_rX n : nwn (rX (Regno n)).
Proof.
  unfold rX. repeat (match goal with |- context [if ?c then _ else _] => destruct c end); nwnleaf.
Qed.

Lemma nwn_wX n v : nwn (wX (Regno n) v).
Proof.
  unfold wX. repeat (match goal with |- context [if ?c then _ else _] => destruct c end); nwnleaf.
Qed.

Lemma nwn_rX_bits r : nwn (rX_bits r).
Proof. destruct r as [i]. apply nwn_rX. Qed.

Lemma nwn_wX_bits r v : nwn (wX_bits r v).
Proof. destruct r as [i]. apply nwn_wX. Qed.

Ltac nwni := repeat (first [ apply nwn_bind0 | apply nwn_bind | apply nwn_rX_bits | apply nwn_wX_bits | apply nwn_ret | intro
                           | match goal with |- nwn (match ?x with _ => _ end) => destruct x end
                           | match goal with |- nwn (if ?c then _ else _) => destruct c end ]).

Lemma nwn_RTYPE rs2 rs1 rd op : nwn (execute_RTYPE rs2 rs1 rd op).
Proof. unfold execute_RTYPE. nwni. Qed.

Lemma nwn_ITYPE imm rs1 rd op : nwn (execute_ITYPE imm rs1 rd op).
Proof. unfold execute_ITYPE. nwni. Qed.

Lemma nwn_SHIFTIOP sh rs1 rd op : nwn (execute_SHIFTIOP sh rs1 rd op).
Proof. unfold execute_SHIFTIOP. nwni. Qed.

Lemma nwn_UTYPE imm rd op : nwn (execute_UTYPE imm rd op).
Proof. unfold execute_UTYPE. nwni. Qed.

Lemma nwn_MUL rs2 rs1 rd mop : nwn (execute_MUL rs2 rs1 rd mop).
Proof. unfold execute_MUL. nwni. Qed.

Lemma nwn_DIV rs2 rs1 rd u : nwn (execute_DIV rs2 rs1 rd u).
Proof. unfold execute_DIV. nwni. Qed.

Lemma nwn_REM rs2 rs1 rd u : nwn (execute_REM rs2 rs1 rd u).
Proof. unfold execute_REM. nwni. Qed.
