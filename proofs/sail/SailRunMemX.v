(** * L'interprète avec mémoire et retours anticipés

    [runmX m ms] : comme [runm] (registres et mémoire d'octets), mais une exception ([ExtraOutcome e], donc un retour anticipé
    de la monade [monadR]) est un résultat : [Some (inl e, ms)] ; une valeur normale est [Some (inr a, ms)].  Lemmes :
    [runmX_bind], [runmX_try_catch], [runm_try_catch_throw] (le résultat de [try_catch] quand le corps sort par une exception :
    c'est [catch_early_return]), [runmX_untilMT_throw] (le premier tour d'une boucle sort par une exception).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailJump Aizelin.Sail.SailRunMem.
Import Defs.
Local Open Scope Z_scope.

Fixpoint runmX {E A: Type} (m: monad E A) (ms: mstate) : option ((E + A) * mstate) :=
  match m with
  | Interface.Ret a => Some (inr a, ms)
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad E A) -> option ((E + A) * mstate) with
      | Interface.RegRead r _ => fun k => runmX (k (fst ms r)) ms
      | Interface.RegWrite r _ v => fun k => runmX (k tt) (supd (fst ms) r v, snd ms)
      | Interface.MemRead mr => fun k =>
          runmX (k (inl (Z_to_bv (8 * Interface.MemReq.size mr) (memval_nat (snd ms) (bv_unsigned (Interface.MemReq.address mr)) (N.to_nat (Interface.MemReq.size mr))),
                        Z_to_bv (Interface.MemReq.num_tag mr) 0))) ms
      | Interface.MemWrite mr value _ => fun k =>
          runmX (k (inl (Some true))) (fst ms, memwrite (snd ms) (bv_unsigned (Interface.MemReq.address mr)) (Z.of_N (Interface.MemReq.size mr)) (bv_unsigned value))
      | Interface.MemAddressAnnounce _ => fun k => runmX (k tt) ms
      | Interface.Message _ => fun k => runmX (k tt) ms
      | Interface.ExtraOutcome e => fun _ => Some (inl e, ms)
      | _ => fun _ => None
      end k
  end.

Lemma runmX_of_runm {E A} (m: monad E A) ms a ms' : runm m ms = Some (a, ms') -> runmX m ms = Some (inr a, ms').
Proof.
  revert ms. induction m as [a0 | T o k IH]; intros ms H.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [runm runmX] in *. destruct o; try discriminate; apply IH; exact H.
Qed.

Lemma runmX_bind {E A B} (m: monad E A) (f: A -> monad E B) ms :
  runmX (m >>= f) ms = match runmX m ms with
    | Some (inr a, ms') => runmX (f a) ms'
    | Some (inl e, ms') => Some (inl e, ms')
    | None => None end.
Proof.
  unfold bind. revert ms. induction m as [a | T o k IH]; intros ms; [reflexivity|].
  cbn [Interface.iMon_bind runmX]. destruct o; try reflexivity; apply IH.
Qed.

Lemma runmX_ret {E A} (a: A) ms : runmX (returnm a : monad E A) ms = Some (inr a, ms).
Proof. reflexivity. Qed.

Lemma runmX_throw {E A} (e: E) ms : runmX (throw e : monad E A) ms = Some (inl e, ms).
Proof. reflexivity. Qed.

Lemma runmX_retR {E R A} (a: A) ms : runmX (returnR R a : monadR R E A) ms = Some (inr a, ms).
Proof. reflexivity. Qed.

Lemma runmX_early {E R A} (r: R) ms : runmX (early_return r : monadR R E A) ms = Some (inl (inl r), ms).
Proof. reflexivity. Qed.

Lemma runmX_try_catch {E1 E2 A} (m: monad E1 A) (h: E1 -> monad E2 A) ms :
  runmX (try_catch m h) ms = match runmX m ms with
    | Some (inr a, ms') => Some (inr a, ms')
    | Some (inl e, ms') => runmX (h e) ms'
    | None => None end.
Proof.
  revert ms. induction m as [a | T o k IH]; intros ms; [reflexivity|].
  cbn [try_catch runmX]. destruct o; try reflexivity; apply IH.
Qed.

Lemma runmX_liftR {R E A} (m: monad E A) ms a ms' :
  runm m ms = Some (a, ms') -> runmX (liftR m : monadR R E A) ms = Some (inr a, ms').
Proof. intros H. unfold liftR. rewrite runmX_try_catch. rewrite (runmX_of_runm _ _ _ _ H). reflexivity. Qed.

(** Le corps d'un [try_catch] sort par une exception : le résultat est celui du gestionnaire. *)
Lemma runm_try_catch_throw {E1 E2 A} (m: monad E1 A) (h: E1 -> monad E2 A) ms e ms' :
  runmX m ms = Some (inl e, ms') -> runm (try_catch m h) ms = runm (h e) ms'.
Proof.
  revert ms. induction m as [a | T o k IH]; intros ms H.
  - cbn in H. discriminate.
  - cbn [try_catch runm runmX] in *. destruct o; try discriminate; cbn; first [apply IH; exact H | (inversion H; subst; reflexivity)].
Qed.

(** Premier tour d'une boucle [untilMT] : le corps sort par une exception. *)
Lemma runmX_untilMT_throw {E Vars} (vars: Vars) (measure: Vars -> Z) (cond: Vars -> monad E bool) (body: Vars -> monad E Vars)
  (ms ms1: mstate) e :
  measure vars >= 0 ->
  runmX (body vars) ms = Some (inl e, ms1) ->
  runmX (untilMT vars measure cond body) ms = Some (inl e, ms1).
Proof.
  intros Hm Hb. unfold untilMT. generalize (Zwf_guarded (measure vars)) as acc. intros acc. destruct acc as [f]. cbn [untilMT'].
  destruct (Z_ge_dec (measure vars) 0) as [H|H]; [|lia].
  rewrite runmX_bind, Hb. reflexivity.
Qed.

(** [catch_early_return] : un retour anticipé du corps est le résultat. *)
Lemma runm_catch_early {E A} (m: monadR A E A) ms r ms' :
  runmX m ms = Some (inl (inl r), ms') -> runm (catch_early_return m : monad E A) ms = Some (r, ms').
Proof.
  intros H. unfold catch_early_return. rewrite (runm_try_catch_throw m _ ms (inl r) ms' H). reflexivity.
Qed.

Lemma runm_catch_normal {E A} (m: monadR A E A) ms a ms' :
  runmX m ms = Some (inr a, ms') -> runm (catch_early_return m : monad E A) ms = Some (a, ms').
Proof.
  intros H. unfold catch_early_return.
  revert ms H. induction m as [a0 | T o k IH]; intros ms H.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [try_catch runm runmX] in *. destruct o; try discriminate; cbn; apply IH; exact H.
Qed.
