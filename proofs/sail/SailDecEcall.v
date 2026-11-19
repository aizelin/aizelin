(** * Décodage de Sail : ECALL et MRET

    Sur le mot entièrement connu 0x00000073 (resp. 0x30200073), [encdec_backwards] du modèle Sail rend [ECALL ()] (resp. [MRET ()]) et ne change pas l'état.
    Même méthode que [SailDecFence.dec_FENCE_TSO] (mot entièrement connu : [word_true]).

    Les preuves sont longues (la tactique [pre] de [SailDecode] dure environ deux minutes, le saut des blocs qui précèdent plusieurs minutes) : [Set Default Timeout] est relevé.

    Axiomes : aucun. *)

Set Default Timeout 14400.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailDecode Aizelin.Sail.SailDecFence.
Import Defs.
Local Open Scope Z_scope.

Lemma word_false (w: mword 32) V (K: mword 32) : known w 0xFFFFFFFF V -> uint K <> V -> eq_vec w K = false.
Proof.
  intros Hk Hu. destruct (eq_vec w K) eqn:E; [|reflexivity]. exfalso. apply Hu.
  apply eq_vec_true_iff in E. apply (f_equal uint) in E.
  pose proof (uint_range32 w) as B. unfold known in Hk. change 0xFFFFFFFF with (Z.ones 32) in Hk. rewrite Z.land_ones in Hk by lia.
  rewrite Z.mod_small in Hk by lia.
  rewrite <- E. exact Hk.
Qed.

Lemma dec_MRET (w: mword 32) (st: sstate) : known w 0xFFFFFFFF 0x30200073 ->
  run (encdec_backwards w) st = Some (MRET tt, st).
Proof.
  intros Hk. pre. repeat (rewrite skip_block; [|first [prove_none Hk | skip_cl]]). erewrite take_block.
  2: { repeat match goal with |- context [eq_vec w ?K] =>
         first [ rewrite (word_true w _ K Hk ltac:(vm_compute; reflexivity)) | rewrite (word_false w _ K Hk ltac:(vm_compute; intro H; discriminate H)) ]; cbv iota beta end.
       reflexivity. }
  reflexivity.
Qed.

Lemma dec_ECALL (w: mword 32) (st: sstate) : known w 0xFFFFFFFF 0x73 ->
  run (encdec_backwards w) st = Some (ECALL tt, st).
Proof.
  intros Hk. pre. repeat (rewrite skip_block; [|first [prove_none Hk | skip_cl]]). erewrite take_block.
  2: { repeat match goal with |- context [eq_vec w ?K] =>
         first [ rewrite (word_true w _ K Hk ltac:(vm_compute; reflexivity)) | rewrite (word_false w _ K Hk ltac:(vm_compute; intro H; discriminate H)) ]; cbv iota beta end.
       reflexivity. }
  reflexivity.
Qed.
