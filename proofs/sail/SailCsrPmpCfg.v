(** * CSR : [pmpcfg0] dans le modèle Sail, octet par octet

    [pmpWriteCfg old b] pour un octet [b] légal (bits 7 à 4 nuls) et une entrée [old] non verrouillée rend
    [lbyte b] : l'octet lui-même, sauf quand W = 1 et R = 0, où R, W et X sont effacés ([PMP_ClearPermissions]).
    C'est l'octet de [pmp_legal] de la spécification ([legal_nib]).

    Axiomes : aucun (hors ceux des fonctions du modèle que les définitions mentionnent). *)

Set Default Timeout 600.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailDecode Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrMepc.
Import Defs.
Local Open Scope Z_scope.

Definition legal_nib (c: Z) : Z := if Z.eqb (Z.land c 3) 2 then Z.land c 8 else c.

Definition nibs : list Z := map Z.of_nat (seq 0 16).

Lemma mw8_of_uint (b: mword 8) : b = (mword_of_int (uint b) : mword 8).
Proof.
  apply mw_ext_gen. rewrite uint_of_int by lia. pose proof (uint_range b) as R. cbn in R. specialize (R ltac:(lia)).
  rewrite Z.mod_small by (cbn; lia). reflexivity.
Qed.

Lemma nibs_ok : forallb (fun c => andb (0 <=? legal_nib c) (legal_nib c <? 16)) nibs = true.
Proof. vm_compute. reflexivity. Qed.

Lemma in_nibs (c: Z) : 0 <= c < 16 -> In c nibs.
Proof. intros H. unfold nibs. apply in_map_iff. exists (Z.to_nat c). split; [lia|]. apply in_seq. lia. Qed.

Lemma legal_nib_range (c: Z) : 0 <= c < 16 -> 0 <= legal_nib c < 16.
Proof.
  intros H. pose proof (proj1 (forallb_forall _ _) nibs_ok c (in_nibs c H)) as G.
  apply Bool.andb_true_iff in G. destruct G as [G1 G2].
  apply Z.leb_le in G1. apply Z.ltb_lt in G2. lia.
Qed.

Definition lbyte (b: mword 8) : mword 8 := mword_of_int (legal_nib (uint b)).

Lemma run_pmpWriteCfg_ex_c (old: mword 8) (c: Z) (st: sstate) : pmpLocked old = false -> In c nibs ->
  exists r, run (pmpWriteCfg old (mword_of_int c : mword 8)) st = Some (r, st) /\ uint r = legal_nib c.
Proof.
  intros HL Hin. unfold pmpWriteCfg. rewrite HL. cbv iota.
  unfold nibs in Hin. cbn in Hin.
  repeat (destruct Hin as [E|Hin]; [rewrite <- E; eexists; split; vm_compute; reflexivity|]).
  contradiction.
Qed.

Lemma run_pmpWriteCfg_ex (old b: mword 8) (st: sstate) : pmpLocked old = false -> uint b < 16 ->
  exists r, run (pmpWriteCfg old b) st = Some (r, st) /\ uint r = legal_nib (uint b).
Proof.
  intros HL Hb. pose proof (uint_range b) as R. cbn in R. specialize (R ltac:(lia)).
  pose proof (run_pmpWriteCfg_ex_c old (uint b) st HL (in_nibs (uint b) ltac:(lia))) as H.
  rewrite <- (mw8_of_uint b) in H. exact H.
Qed.

Lemma run_pmpWriteCfg_ok (old b: mword 8) (st: sstate) : pmpLocked old = false -> uint b < 16 ->
  run (pmpWriteCfg old b) st = Some (lbyte b, st).
Proof.
  intros HL Hb. destruct (run_pmpWriteCfg_ex old b st HL Hb) as [r [Hr Hu]].
  rewrite Hr. unfold lbyte. f_equal. f_equal. apply mw_ext_gen. rewrite Hu.
  pose proof (uint_range b) as R. cbn in R. specialize (R ltac:(lia)).
  pose proof (legal_nib_range (uint b) ltac:(lia)) as L.
  rewrite uint_of_int by lia. rewrite Z.mod_small by (cbn; lia). reflexivity.
Qed.
