(** * Décodage de Sail : l'instruction DIVU (engendré par scripts/sail-gen-decode.py)

    Sur tout mot [w] connu par un masque et une valeur, [encdec_backwards] du modèle Sail rend l'instruction
    (champs de registres et d'immédiat = tranches de [w]), et ne change pas l'état.  Les instructions de M
    supposent que [misa] vaut la valeur du cœur.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode.
Import Defs.
Local Open Scope Z_scope.

Lemma dec_DIVU (w: mword 32) (st: sstate) : known w 0xFE00707F 0x2005033 -> st misa = misa_coeur -> run (encdec_backwards w) st = Some (DIV (Regidx (subrange_vec_dec w 24 20), Regidx (subrange_vec_dec w 19 15), Regidx (subrange_vec_dec w 11 7), true), st).
Proof. intros Hk Hm. dec Hk. Qed.

