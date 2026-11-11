(** * Les registres entiers de Sail et leur lecture/écriture par [rX] et [wX]

    [xreg n] est le registre [xn] de Sail (1 <= n <= 31).  [sget st n] lit le registre [n] (0 pour x0) et
    [sset st n v] l'écrit (sans effet pour x0), comme le font [rX] et [wX] du modèle.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun.
Import Defs.
Local Open Scope Z_scope.

Definition xreg (n: Z) : register_bitvector_32 :=
  if Z.eqb n 1 then x1 else if Z.eqb n 2 then x2 else if Z.eqb n 3 then x3 else if Z.eqb n 4 then x4 else
  if Z.eqb n 5 then x5 else if Z.eqb n 6 then x6 else if Z.eqb n 7 then x7 else if Z.eqb n 8 then x8 else
  if Z.eqb n 9 then x9 else if Z.eqb n 10 then x10 else if Z.eqb n 11 then x11 else if Z.eqb n 12 then x12 else
  if Z.eqb n 13 then x13 else if Z.eqb n 14 then x14 else if Z.eqb n 15 then x15 else if Z.eqb n 16 then x16 else
  if Z.eqb n 17 then x17 else if Z.eqb n 18 then x18 else if Z.eqb n 19 then x19 else if Z.eqb n 20 then x20 else
  if Z.eqb n 21 then x21 else if Z.eqb n 22 then x22 else if Z.eqb n 23 then x23 else if Z.eqb n 24 then x24 else
  if Z.eqb n 25 then x25 else if Z.eqb n 26 then x26 else if Z.eqb n 27 then x27 else if Z.eqb n 28 then x28 else
  if Z.eqb n 29 then x29 else if Z.eqb n 30 then x30 else if Z.eqb n 31 then x31 else PC.

Definition sget (st: sstate) (n: Z) : mword 32 :=
  if Z.eqb n 0 then zeros' 32 else st (R_bitvector_32 (xreg n)).

Definition sset (st: sstate) (n: Z) (v: mword 32) : sstate :=
  if Z.eqb n 0 then st else supd st (R_bitvector_32 (xreg n)) v.

Lemma regno_cases (n: Z) : 0 <= n < 32 ->
  n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8 \/ n = 9 \/ n = 10 \/ n = 11 \/
  n = 12 \/ n = 13 \/ n = 14 \/ n = 15 \/ n = 16 \/ n = 17 \/ n = 18 \/ n = 19 \/ n = 20 \/ n = 21 \/ n = 22 \/
  n = 23 \/ n = 24 \/ n = 25 \/ n = 26 \/ n = 27 \/ n = 28 \/ n = 29 \/ n = 30 \/ n = 31.
Proof. lia. Qed.

Ltac cases32 n H :=
  destruct (regno_cases n H) as [?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|[?|?]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]; subst n.

(** [rX] lit le registre. *)
Lemma rX_run (n: Z) (H: 0 <= n < 32) st : run (rX (Regno n)) st = Some (sget st n, st).
Proof. cases32 n H; reflexivity. Qed.

(** [wX] l'écrit. *)
Lemma wX_run (n: Z) (H: 0 <= n < 32) (v: mword 32) st : run (wX (Regno n) v) st = Some (tt, sset st n v).
Proof. cases32 n H; reflexivity. Qed.
