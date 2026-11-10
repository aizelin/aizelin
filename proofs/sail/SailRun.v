(** * Interprète des registres de 32 bits de la sortie Rocq du modèle Sail RISC-V

    La sortie Rocq de Sail exprime chaque instruction dans une monade libre [iMon] (ConcurrencyInterfaceV2) dont
    les effets sont des résultats ([outcome]).  Ce fichier interprète le sous-ensemble des effets qu'utilisent
    les instructions registre-registre, registre-immédiat et de multiplication : lecture et écriture d'un registre
    de 32 bits ([PC], [nextPC], [x1]..[x31], [R_bitvector_32]).  Tout autre effet (mémoire, autre registre, échec,
    non-déterminisme) fait échouer l'interprète ([None]) : un théorème sur [run] établit donc que l'instruction
    n'en utilise pas.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types.
Import Defs.
Local Open Scope Z_scope.

(** L'état : la valeur de chaque registre de 32 bits (les autres registres de Sail ne sont jamais lus). *)
Definition sstate := register_bitvector_32 -> mword 32.

Definition supd (st: sstate) (r: register_bitvector_32) (v: mword 32) : sstate :=
  fun r' => if register_bitvector_32_eq_dec r r' then v else st r'.

Lemma supd_same st r v : supd st r v r = v.
Proof. unfold supd. destruct (register_bitvector_32_eq_dec r r) as [_|n]; [reflexivity | contradiction (n eq_refl)]. Qed.

Lemma supd_other st r v r' : r <> r' -> supd st r v r' = st r'.
Proof. unfold supd. intros H. destruct (register_bitvector_32_eq_dec r r') as [e|_]; [contradiction | reflexivity]. Qed.

(** L'interprète.  [k] est la suite de l'instruction. *)
Fixpoint run {A: Type} (m: monad exception A) (st: sstate) : option (A * sstate) :=
  match m with
  | Interface.Ret a => Some (a, st)
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad exception A) -> option (A * sstate) with
      | Interface.RegRead r _ =>
          match r as r0 return (Arch.reg_type r0 -> monad exception A) -> option (A * sstate) with
          | R_bitvector_32 r' => fun k => run (k (st r')) st
          | _ => fun _ => None
          end
      | Interface.RegWrite r _ v =>
          match r as r0 return Arch.reg_type r0 -> (unit -> monad exception A) -> option (A * sstate) with
          | R_bitvector_32 r' => fun v k => run (k tt) (supd st r' v)
          | _ => fun _ _ => None
          end v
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
  destruct o; try reflexivity.
  - destruct reg; try reflexivity. cbn [Arch.reg_type] in *. apply IH.
  - destruct reg; try reflexivity. apply IH.
Qed.

Lemma run_bind0 {A} (m: monad exception unit) (n: monad exception A) st :
  run (m >> n) st = match run m st with Some (_, st') => run n st' | None => None end.
Proof. unfold bind0. rewrite run_bind. reflexivity. Qed.
