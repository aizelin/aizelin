(** * Décodage de Sail : l'instruction BGEU (engendré par scripts/sail-gen-decode.py)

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

Lemma dec_BGEU (w: mword 32) (st: sstate) : known w 0x707F 0x7063 -> run (encdec_backwards w) st = Some (BTYPE (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1), Regidx (subrange_vec_dec w 24 20), Regidx (subrange_vec_dec w 19 15), BGEU), st).
Proof. intros Hk. dec Hk. Qed.

