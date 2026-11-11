(** * Interprète de la sortie Rocq du modèle Sail RISC-V sur un état de registres complet

    La sortie Rocq de Sail exprime chaque instruction dans une monade libre [iMon] (ConcurrencyInterfaceV2) dont
    les effets sont des résultats ([outcome]).  Ce fichier interprète les lectures et écritures de registres
    (tous les registres du modèle) ; tout autre effet (mémoire, échec, non-déterminisme) fait échouer
    l'interprète ([None]) : un théorème sur [run] établit donc que l'instruction n'en utilise pas.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List.
From Stdlib Require Import Logic.Eqdep_dec.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types.
Import Defs.
Local Open Scope Z_scope.

(** L'état : la valeur de chaque registre du modèle. *)
Definition sstate := forall r : register, Arch.reg_type r.

Definition supd (st: sstate) (r: register) (v: Arch.reg_type r) : sstate :=
  fun r' => match Arch.reg_eq r r' with
            | left e => eq_rect r (fun r0 => Arch.reg_type r0) v r' e
            | right _ => st r'
            end.

Lemma reg_eq_dec_eq (r r' : register) : {r = r'} + {r <> r'}.
Proof. destruct (Arch.reg_eq r r') as [e|n]; [left; exact e | right; exact n]. Defined.

Lemma supd_same st r v : supd st r v r = v.
Proof.
  unfold supd. destruct (Arch.reg_eq r r) as [e|n]; [|contradiction (n eq_refl)].
  assert (e = eq_refl) by (apply Eqdep_dec.UIP_dec; intros x y; destruct (Arch.reg_eq x y); [left|right]; assumption).
  subst e. reflexivity.
Qed.

Lemma supd_other st r v r' : r <> r' -> supd st r v r' = st r'.
Proof. unfold supd. intros H. destruct (Arch.reg_eq r r') as [e|_]; [contradiction | reflexivity]. Qed.

(** L'interprète.  [k] est la suite de l'instruction. *)
Fixpoint run {A: Type} (m: monad exception A) (st: sstate) : option (A * sstate) :=
  match m with
  | Interface.Ret a => Some (a, st)
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad exception A) -> option (A * sstate) with
      | Interface.RegRead r _ => fun k => run (k (st r)) st
      | Interface.RegWrite r _ v => fun k => run (k tt) (supd st r v)
      | Interface.Message _ => fun k => run (k tt) st
      | _ => fun _ => None
      end k
  end.

(** Équations de réécriture de [run]. *)
Lemma run_ret {A} (a: A) st : run (returnM a) st = Some (a, st).
Proof. reflexivity. Qed.

Lemma run_bind {A B} (m: monad exception A) (f: A -> monad exception B) st :
  run (m >>= f) st = match run m st with Some (a, st') => run (f a) st' | None => None end.
Proof.
  unfold bind. revert st. induction m as [a | T o k IH]; intros st; [reflexivity|].
  cbn [Interface.iMon_bind run].
  destruct o; try reflexivity; apply IH.
Qed.

Lemma run_bind0 {A} (m: monad exception unit) (n: monad exception A) st :
  run (m >> n) st = match run m st with Some (_, st') => run n st' | None => None end.
Proof. unfold bind0. rewrite run_bind. reflexivity. Qed.
