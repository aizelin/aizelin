(** * Décodage de Sail : l'instruction AUIPC (engendré par scripts/sail-gen-decode.py)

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

Lemma dec_AUIPC (w: mword 32) (st: sstate) : known w 0x7F 0x17 -> run (encdec_backwards w) st = Some (UTYPE (subrange_vec_dec w 31 12, Regidx (subrange_vec_dec w 11 7), AUIPC), st).
Proof. intros Hk. dec Hk. Qed.

