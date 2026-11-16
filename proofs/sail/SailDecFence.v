(** * Décodage de Sail : FENCE, FENCE.TSO et FENCE.I

    Sur tout mot [w] connu par un masque et une valeur, [encdec_backwards] du modèle Sail rend l'instruction et ne
    change pas l'état.  Le mot 0x8330000F est décodé en [FENCE_TSO] (et non [FENCE]) : [dec_FENCE] l'exclut par
    l'hypothèse [eq_vec w 0x8330000F = false], [dec_FENCE_TSO] le traite seul (mot entièrement connu).  [FENCE.I]
    suppose [Zifencei] activée, ce que le modèle compilé fait ([hartSupports] rend vrai).

    Les preuves sont longues (la tactique [pre] de [SailDecode] dure environ deux minutes, le saut des blocs qui
    précèdent [FENCE] plusieurs minutes) : [Set Default Timeout] est relevé.

    Axiomes : aucun. *)

Set Default Timeout 14400.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailDecode.
Import Defs.
Local Open Scope Z_scope.

Lemma word_true (w: mword 32) V (K: mword 32) : known w 0xFFFFFFFF V -> uint K = V -> eq_vec w K = true.
Proof.
  intros Hk Hu. apply eq_vec_true_iff. apply mw_ext. rewrite Hu. rewrite <- Hk.
  pose proof (uint_range32 w) as B. change 0xFFFFFFFF with (Z.ones 32). rewrite Z.land_ones by lia.
  symmetry. apply Z.mod_small. lia.
Qed.

Lemma ce_Zifencei_run (st: sstate) : run (currentlyEnabled Ext_Zifencei) st = Some (true, st).
Proof. cbv. reflexivity. Qed.

Lemma dec_FENCE_TSO (w: mword 32) (st: sstate) : known w 0xFFFFFFFF 0x8330000F ->
  run (encdec_backwards w) st = Some (FENCE_TSO tt, st).
Proof.
  intros Hk. pre. repeat (rewrite skip_block; [|first [prove_none Hk | skip_cl]]). erewrite take_block.
  2: { match goal with |- context [eq_vec ?w' ?K] => rewrite (word_true w' _ K Hk ltac:(vm_compute; reflexivity)) end. reflexivity. }
  reflexivity.
Qed.

Lemma dec_FENCE (w: mword 32) (st: sstate) : known w 0x707F 0xF -> eq_vec w (Ox"8330000F" : mword 32) = false ->
  run (encdec_backwards w) st = Some (FENCE (subrange_vec_dec w 31 28, subrange_vec_dec w 27 24, subrange_vec_dec w 23 20,
    Regidx (subrange_vec_dec w 19 15), Regidx (subrange_vec_dec w 11 7)), st).
Proof.
  intros Hk Hne. pre. repeat (rewrite skip_block; [|first [prove_none Hk | skip_cl]]). erewrite take_block.
  2: { rewrite Hne. prove_some Hk. }
  reflexivity.
Qed.

Lemma dec_FENCEI (w: mword 32) (st: sstate) : known w 0x707F 0x100F ->
  run (encdec_backwards w) st = Some (FENCEI (subrange_vec_dec w 31 20, Regidx (subrange_vec_dec w 19 15),
    Regidx (subrange_vec_dec w 11 7)), st).
Proof.
  intros Hk. pre. repeat (rewrite skip_block; [|first [prove_none Hk | skip_cl]]). erewrite take_block.
  2: { prove_some Hk; try (rewrite ce_Zifencei_run; cbv iota beta; reflexivity). }
  reflexivity.
Qed.
