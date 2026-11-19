(** * L'interprète avec lectures en mémoire

    [runm] interprète la monade libre de Sail comme [runG] et traite en plus [MemRead] : l'état est un couple (registres,
    mémoire d'octets), et la lecture de [n] octets à l'adresse [a] rend leur valeur little-endian ([memval_nat]).
    [MemWrite] réussit toujours (réponse [inl (Some true)]) et met à jour la mémoire ([memwrite], little-endian) ;
    [MemAddressAnnounce] et [Message] rendent [tt] ; les autres effets restent refusés (résultat [None]).
    [runG_to_runm] : tout calcul de [runG] (donc de [run], par [run_runG]) se relève en [runm], la mémoire étant
    conservée ; les lemmes déjà démontrés (PMP, PMA, traduction d'adresse…) s'appliquent donc tels quels.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailJump.
Import Defs.
Local Open Scope Z_scope.

(** Mémoire d'octets : l'octet de l'adresse physique [a] (entier de 0 à 255). *)
Definition pmem := Z -> Z.

(** Valeur little-endian de [n] octets lus à partir de l'adresse [a]. *)
Fixpoint memval_nat (mem: pmem) (a: Z) (n: nat) : Z :=
  match n with
  | O => 0
  | S k => Z.lor (mem a mod 256) (Z.shiftl (memval_nat mem (a + 1) k) 8)
  end.

(** Écriture de [n] octets de [v] (little-endian) à partir de l'adresse [a]. *)
Definition memwrite (mem: pmem) (a n v: Z) : pmem :=
  fun x => if (a <=? x) && (x <? a + n) then (v / 2 ^ (8 * (x - a))) mod 256 else mem x.

Definition mstate := (sstate * pmem)%type.

(** L'interprète avec lectures en mémoire : comme [runG], et [MemRead] rend les octets de la mémoire. *)
Fixpoint runm {E A: Type} (m: monad E A) (ms: mstate) : option (A * mstate) :=
  match m with
  | Interface.Ret a => Some (a, ms)
  | Interface.Next o k =>
      match o in (Interface.outcome _ T) return (T -> monad E A) -> option (A * mstate) with
      | Interface.RegRead r _ => fun k => runm (k (fst ms r)) ms
      | Interface.RegWrite r _ v => fun k => runm (k tt) (supd (fst ms) r v, snd ms)
      | Interface.MemRead mr => fun k =>
          runm (k (inl (Z_to_bv (8 * Interface.MemReq.size mr) (memval_nat (snd ms) (bv_unsigned (Interface.MemReq.address mr)) (N.to_nat (Interface.MemReq.size mr))),
                        Z_to_bv (Interface.MemReq.num_tag mr) 0))) ms
      | Interface.MemWrite mr value _ => fun k =>
          runm (k (inl (Some true))) (fst ms, memwrite (snd ms) (bv_unsigned (Interface.MemReq.address mr)) (Z.of_N (Interface.MemReq.size mr)) (bv_unsigned value))
      | Interface.MemAddressAnnounce _ => fun k => runm (k tt) ms
      | Interface.Message _ => fun k => runm (k tt) ms
      | _ => fun _ => None
      end k
  end.

Lemma runm_bind {E A B} (m: monad E A) (f: A -> monad E B) ms :
  runm (m >>= f) ms = match runm m ms with Some (a, ms') => runm (f a) ms' | None => None end.
Proof.
  unfold bind. revert ms. induction m as [a | T o k IH]; intros ms; [reflexivity|].
  cbn [Interface.iMon_bind runm]. destruct o; try reflexivity; apply IH.
Qed.

Lemma runm_ret {E A} (a: A) ms : runm (returnm a : monad E A) ms = Some (a, ms).
Proof. reflexivity. Qed.

(** Tout calcul de [runG] (sans mémoire) se relève en [runm] : la mémoire est conservée. *)
Lemma runG_to_runm {E A} (m: monad E A) (st st': sstate) (a: A) (mem: pmem) :
  runG m st = Some (a, st') -> runm m (st, mem) = Some (a, (st', mem)).
Proof.
  revert st. induction m as [a0 | T o k IH]; intros st H.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [runG runm] in *. destruct o; try discriminate; cbn; apply IH; exact H.
Qed.

(** Boucle [untilMT] dont le premier tour termine : le résultat est celui du corps. *)
Lemma runm_untilMT_once {E Vars} (vars: Vars) (measure: Vars -> Z) (cond: Vars -> monad E bool) (body: Vars -> monad E Vars)
  (ms ms1 ms2: mstate) (v: Vars) :
  measure vars >= 0 ->
  runm (body vars) ms = Some (v, ms1) ->
  runm (cond v) ms1 = Some (true, ms2) ->
  runm (untilMT vars measure cond body) ms = Some (v, ms2).
Proof.
  intros Hm Hb Hc. unfold untilMT. generalize (Zwf_guarded (measure vars)) as acc. intros acc. destruct acc as [f]. cbn [untilMT'].
  destruct (Z_ge_dec (measure vars) 0) as [H|H]; [|lia].
  rewrite runm_bind, Hb. cbv beta iota. rewrite runm_bind, Hc. cbv beta iota. apply runm_ret.
Qed.

Lemma runm_try_catch {E1 E2 A} (m: monad E1 A) (h: E1 -> monad E2 A) ms a ms' :
  runm m ms = Some (a, ms') -> runm (try_catch m h) ms = Some (a, ms').
Proof.
  revert ms. induction m as [a0 | T o k IH]; intros ms H.
  - cbn in H. inversion H; subst. reflexivity.
  - cbn [try_catch runm] in *. destruct o; try discriminate; cbn; apply IH; exact H.
Qed.

Lemma runm_liftR {R E A} (m: monad E A) ms a ms' :
  runm m ms = Some (a, ms') -> runm (liftR m : monadR R E A) ms = Some (a, ms').
Proof. intros H. unfold liftR. apply runm_try_catch. exact H. Qed.

(** Un calcul de [run] (sans mémoire) donne le même résultat dans [runm], la mémoire étant conservée. *)
Lemma run_to_runm {A} (m: monad exception A) (st st': sstate) (a: A) (mem: pmem) :
  run m st = Some (a, st') -> runm m (st, mem) = Some (a, (st', mem)).
Proof. intros H. apply runG_to_runm. rewrite <- run_runG. exact H. Qed.
