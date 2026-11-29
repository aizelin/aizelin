(** * Décodage de Sail : SRET

    Sur le mot entièrement connu 0x10200073, [encdec_backwards] du modèle Sail rend [SRET ()] et ne change pas l'état.  Même méthode que [SailDecEcall] et [SailDecWfi].

    Axiomes : aucun. *)

Set Default Timeout 14400.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailDecode Aizelin.Sail.SailDecFence Aizelin.Sail.SailDecEcall.
Import Defs.
Local Open Scope Z_scope.

Lemma dec_SRET (w: mword 32) (st: sstate) : known w 0xFFFFFFFF 0x10200073 ->
  run (encdec_backwards w) st = Some (SRET tt, st).
Proof.
  intros Hk. pre. repeat (rewrite skip_block; [|first [prove_none Hk | skip_cl]]). erewrite take_block.
  2: { repeat match goal with |- context [eq_vec w ?K] =>
         first [ rewrite (word_true w _ K Hk ltac:(vm_compute; reflexivity)) | rewrite (word_false w _ K Hk ltac:(vm_compute; intro H; discriminate H)) ]; cbv iota beta end.
       reflexivity. }
  reflexivity.
Qed.
