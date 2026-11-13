(** * Lecture et écriture d'un registre arbitraire dans l'interprète [run] : tactiques [rd], [rdb], [wr], [wrb], [rsteps]

    [read_reg r] a le type [monad e (Arch.reg_type r)] ; le modèle l'annote souvent [M (mword n)], qui n'en est
    qu'une conversion.  Une réécriture par un lemme échoue alors (l'unification ne remonte pas de [mword n] à
    [Arch.reg_type ?r]) ; [change], qui travaille à la conversion, réussit.  Les tactiques ci-dessous cherchent une
    lecture ou une écriture de registre dans [run] et la remplacent par sa valeur ; [rsteps] y ajoute liaisons et
    retours, et se répète tant qu'elle s'applique.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun.
Import Defs.
Local Open Scope Z_scope.

(** [run (read_reg r) st] vaut [Some (st r, st)]. *)
Ltac rd := match goal with |- context [@run ?A (@read_reg ?e ?reg) ?s] =>
  change (@run A (@read_reg e reg) s) with (Some (s reg, s)) end.

(** [run (read_reg r >>= k) st] vaut [run (k (st r)) st]. *)
Ltac rdb := match goal with |- context [@run ?A (@bind ?T ?B ?e (@read_reg ?e ?reg) ?k) ?s] =>
  change (@run A (@bind T B e (@read_reg e reg) k) s) with (@run A (k (s reg)) s) end.

(** [run (write_reg r v) st] vaut [Some (tt, supd st r v)]. *)
Ltac wr := match goal with |- context [@run ?A (@write_reg ?e ?reg ?v) ?s] =>
  change (@run A (@write_reg e reg v) s) with (Some (tt, supd s reg v)) end.

(** [run (write_reg r v >>= k) st] vaut [run (k tt) (supd st r v)]. *)
Ltac wrb := match goal with |- context [@run ?A (@bind ?T ?B ?e (@write_reg ?e ?reg ?v) ?k) ?s] =>
  change (@run A (@bind T B e (@write_reg e reg v) k) s) with (@run A (k tt) (supd s reg v)) end.

Lemma run_retm_t {A} (a: A) st : run (returnm a) st = Some (a, st).
Proof. apply run_ret. Qed.
Lemma run_Ret_t {A} (a: A) st : run (Interface.Ret a) st = Some (a, st).
Proof. apply run_ret. Qed.

(** Un pas : lecture/écriture de registre, sinon liaison ou retour de [SailRun], puis réductions. *)
Ltac rstep :=
  first [ rdb | wrb | rd | wr | rewrite run_bind0 | rewrite run_bind | rewrite run_ret | rewrite run_retm_t | rewrite run_Ret_t ]; cbv beta iota.

Ltac rsteps := repeat rstep.

(** Évalue la condition (sans variable) d'un [if] et réduit. *)
Ltac ifc := match goal with |- context [if ?c then _ else _] =>
  let r := eval vm_compute in c in change c with r end; cbv iota.
