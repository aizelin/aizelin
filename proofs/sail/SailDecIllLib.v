(** * Décodage de Sail : outils pour les cellules d'opcode illégal (engendré par scripts/sail-gen-dec-ill.py)

    [skip_last] : dernier bloc de [encdec_backwards] (le repli [ILLEGAL w]) ; [slice_false_60] et [kill_uop] : les prédicats [*_matches] dont
    l'argument est un mot de sept bits (déclaré [mword 7], donc [eq_vec] d'indice 7 et non [6 - 0 + 1]) ; [pn] : saut d'un bloc de
    [encdec_backwards] qui ne rend [None] que sur un mot dont les sept bits bas sont connus.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode.
Import Defs.
Local Open Scope Z_scope.

Lemma skip_last (M1: M (option instruction)) (d: instruction) st :
  run M1 st = Some (None, st) ->
  run (M1 >>= (fun r => returnM (match r with Some x => x | None => d end))) st = Some (d, st).
Proof. intros H. rewrite run_bind, H. cbv beta iota. apply run_ret. Qed.

Lemma slice_false_60 (w: mword 32) M V (K: mword 7) : known w M V ->
  bad_from 7 0 0 (uint K) M V = true -> @eq_vec 7 (subrange_vec_dec w 6 0) K = false.
Proof. intros Hk Hb. exact (slice_false w M V 6 0 K Hk ltac:(lia) ltac:(lia) Hb). Qed.

Ltac kill_uop Hk :=
  unfold encdec_uop_backwards_matches;
  rewrite (slice_false_60 _ _ _ ('b"0110111" : mword 7) Hk ltac:(vm_compute; reflexivity));
  rewrite (slice_false_60 _ _ _ ('b"0010111" : mword 7) Hk ltac:(vm_compute; reflexivity));
  cbv iota; simpb2; reflexivity.

Ltac pn Hk := first [prove_none Hk | kill_uop Hk].
