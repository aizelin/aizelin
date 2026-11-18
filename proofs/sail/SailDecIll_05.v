(** * Décodage de Sail : opcode 0x05, aucune instruction traitée (engendré par scripts/sail-gen-dec-ill.py)

    Sur tout mot [w] dont les sept bits bas valent 0x05, [encdec_backwards] du modèle Sail rend [ILLEGAL w] et ne change pas l'état :
    les extensions qui utilisent cet opcode sont absentes de la configuration du cœur.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailDecIllLib.
Import Defs.
Local Open Scope Z_scope.

Lemma dec_ill_05 (w: mword 32) (st: sstate) : known w 0x7F 0x05 ->
  run (encdec_backwards w) st = Some (ILLEGAL w, st).
Proof.
  intros Hk. pre. repeat (rewrite skip_block; [|first [pn Hk | skip_cl]]).
  rewrite skip_last; [reflexivity | prove_none Hk].
Qed.
