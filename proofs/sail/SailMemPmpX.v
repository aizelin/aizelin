(** * Interprète avec exceptions et retours anticipés : base de [pmpCheck] avec une PMP active

    [runX m st] : comme [runG], mais une exception ([ExtraOutcome e], donc un retour anticipé ou une exception de la
    monade [monadR]) est un résultat : [Some (inl e, st)] ; une valeur normale est [Some (inr a, st)].  Lemmes :
    [runX_bind], [runX_try_catch], [runX_of_runG] (un calcul sans exception se lit dans [runX]),
    [runX_foreach_early] (une boucle dont les tours avant [k] ne font rien et dont le tour [k] sort par retour anticipé
    sort par ce retour), [runG_catch_early_return] (le résultat de [catch_early_return]).

    Ces lemmes ne servent qu'à la preuve : l'interprète est un choix de lecture du modèle Sail, il ne change pas le modèle.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailBits Aizelin.Sail.SailJump.
Import Defs.
Local Open Scope Z_scope.

Fixpoint runX {E A: Type} (m: monad E A) (st: sstate) : option ((E + A) * sstate) :=
  match m with
  | Interface.Ret a => Some (inr a, st)
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad E A) -> option ((E + A) * sstate) with
      | Interface.RegRead r _ => fun k => runX (k (st r)) st
      | Interface.RegWrite r _ v => fun k => runX (k tt) (supd st r v)
      | Interface.Message _ => fun k => runX (k tt) st
      | Interface.ExtraOutcome e => fun _ => Some (inl e, st)
      | _ => fun _ => None
      end k
  end.

Lemma runX_of_runG {E A} (m: monad E A) st a st' : runG m st = Some (a, st') -> runX m st = Some (inr a, st').
Proof.
  revert st. induction m as [a0 | T o k IH]; intros st H.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [runG runX] in *. destruct o; try discriminate; apply IH; exact H.
Qed.

Lemma runX_bind {E A B} (m: monad E A) (f: A -> monad E B) st :
  runX (m >>= f) st = match runX m st with
    | Some (inr a, st') => runX (f a) st'
    | Some (inl e, st') => Some (inl e, st')
    | None => None end.
Proof.
  unfold bind. revert st. induction m as [a | T o k IH]; intros st; [reflexivity|].
  cbn [Interface.iMon_bind runX]. destruct o; try reflexivity; apply IH.
Qed.

Lemma runX_try_catch {E1 E2 A} (m: monad E1 A) (h: E1 -> monad E2 A) st :
  runX (try_catch m h) st = match runX m st with
    | Some (inr a, st') => Some (inr a, st')
    | Some (inl e, st') => runX (h e) st'
    | None => None end.
Proof.
  revert st. induction m as [a | T o k IH]; intros st; [reflexivity|].
  cbn [try_catch runX]. destruct o; try reflexivity; apply IH.
Qed.

Lemma runX_ret {E A} (a: A) st : runX (returnm a : monad E A) st = Some (inr a, st).
Proof. reflexivity. Qed.

Lemma runX_throw {E A} (e: E) st : runX (throw e : monad E A) st = Some (inl e, st).
Proof. reflexivity. Qed.

Lemma runX_retR {E R A} (a: A) st : runX (returnR R a : monadR R E A) st = Some (inr a, st).
Proof. reflexivity. Qed.

Lemma runX_early {E R A} (r: R) st : runX (early_return r : monadR R E A) st = Some (inl (inl r), st).
Proof. reflexivity. Qed.

Lemma runX_liftR {R E A} (m: monad E A) st a st' :
  runG m st = Some (a, st') -> runX (liftR m : monadR R E A) st = Some (inr a, st').
Proof. intros H. unfold liftR. rewrite runX_try_catch. rewrite (runX_of_runG _ _ _ _ H). reflexivity. Qed.

Lemma runG_catch_early_return_early {E A} (m: monadR A E A) st r st' :
  runX m st = Some (inl (inl r), st') -> runG (catch_early_return m : monad E A) st = Some (r, st').
Proof.
  intros H. unfold catch_early_return.
  assert (K: runX (try_catch m (fun r0 => match r0 with inl a => returnm a | inr e => throw e end) : monad E A) st = Some (inr r, st')).
  { rewrite runX_try_catch, H. reflexivity. }
  clear H. revert st K. generalize (try_catch m (fun r0 => match r0 with inl a => returnm a | inr e => throw e end) : monad E A) as t.
  intros t st K. revert st K. induction t as [a | T o k IH]; intros st K.
  - cbn in K. inversion K; subst. reflexivity.
  - cbn [runX runG] in *. destruct o; try discriminate; apply IH; exact K.
Qed.

Lemma runG_catch_early_return_normal {E A} (m: monadR A E A) st a st' :
  runX m st = Some (inr a, st') -> runG (catch_early_return m : monad E A) st = Some (a, st').
Proof.
  intros H. unfold catch_early_return.
  assert (K: runX (try_catch m (fun r0 => match r0 with inl a => returnm a | inr e => throw e end) : monad E A) st = Some (inr a, st')).
  { rewrite runX_try_catch, H. reflexivity. }
  clear H. revert st K. generalize (try_catch m (fun r0 => match r0 with inl a => returnm a | inr e => throw e end) : monad E A) as t.
  intros t st K. revert st K. induction t as [a0 | T o k IH]; intros st K.
  - cbn in K. inversion K; subst. reflexivity.
  - cbn [runX runG] in *. destruct o; try discriminate; apply IH; exact K.
Qed.

(** Boucle : les tours [from .. k-1] ne font rien (rendent [vars], état inchangé), le tour [k] sort par exception [e]. *)
Lemma runX_foreach_early {E Vars} (body: Z -> Vars -> monad E Vars) (vars: Vars) (st: sstate) (to step k: Z) e :
  0 < step ->
  forall (n: nat) from, from <= k -> k <= to -> (k - from) / step < Z.of_nat n ->
  (forall i, from <= i < k -> runX (body i vars) st = Some (inr vars, st)) ->
  runX (body k vars) st = Some (inl e, st) ->
  step = 1 ->
  runX (@foreach_ZM_up' E Vars from to step n vars body) st = Some (inl e, st).
Proof.
  intros Hs n. induction n as [|n IH]; intros from Hfk Hkt Hn Hb Hk H1; subst step; rewrite Z.div_1_r in Hn.
  - lia.
  - cbn [foreach_ZM_up'].
    destruct (Z.leb_spec from to) as [Hft|Hft]; [|lia].
    rewrite runX_bind.
    destruct (Z.eq_dec from k) as [Heq|Hne].
    + subst from. rewrite Hk. reflexivity.
    + rewrite (Hb from) by lia. cbv beta iota. apply IH.
      * lia.
      * lia.
      * rewrite Z.div_1_r. lia.
      * intros i Hi. apply Hb. lia.
      * exact Hk.
      * reflexivity.
Qed.
