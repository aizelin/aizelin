(** * Jonction décodage -> classe : opcode 0x37 (engendré par scripts/sail-gen-dec-handled.py)

    Pour tout mot [w] dont les sept bits bas valent 0x37, [encdec_backwards w] rend une instruction de la classe [class_ast].

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailDecAll Aizelin.Sail.SailDecCls Aizelin.Sail.SailDecHLib.
Import Defs.
Local Open Scope Z_scope.

Lemma dech_37 (w: mword 32) (st: sstate) : in_set [0x37] w ->
  exists i, run (encdec_backwards w) st = Some (i, st) /\ class_ast i.
Proof.
  intros Hs. pre.
  walk_loop Hs.
Qed.
