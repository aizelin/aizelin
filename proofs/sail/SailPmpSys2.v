(** * Les deux processus du système : la PMP de Sail accepte leurs accès

    Instanciation de [SailPmpRel2.pmpCheck_user_of_pmp_ok] aux deux réglages du système (docs/c4-isolation-memoire.md) :
    - producteur : [pmpcfg0] = 0x0B000D00, [pmpaddr0..3] = 0x800, 0xC00, 0x1000, 0x1800 (entrées 0 et 2 à OFF ; entrée 1 TOR en
      R-X sur [0x2000, 0x3000) ; entrée 3 TOR en R+W sur [0x4000, 0x6000)) ;
    - consommateur : [pmpcfg0] = 0x0B000D08, [pmpaddr0..3] = 0xC00, 0x1000, 0x1800, 0x4004C00 (entrée 0 TOR sans droit sur
      [0, 0x3000) ; entrée 1 TOR en R-X sur [0x3000, 0x4000) ; entrée 2 à OFF ; entrée 3 TOR en R+W sur [0x6000, 0x10013000)).
    Sous [pmp_csr_rel] pour le réglage, [pmpCheck] de Sail (mode U) accepte tout chargement de 1 à 4 octets dans la fenêtre de code
    ou de données du processus, et tout rangement dans sa fenêtre de données.  Le consommateur a l'entrée 0 en TOR : c'est pourquoi
    ces lemmes passent par la PMP de la spécification (quatre entrées OFF ou TOR) et non par [pmpCheck_tor13_allow].
    Les refus (rangement dans le code, accès hors fenêtre) ne sont pas traités.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailBits Aizelin.Sail.SailJump
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailPmpRel2.
Require riscv.Spec.Machine processor.PmpSpec.
Import Defs.
Local Open Scope Z_scope.

Definition cfgP0 := 0x0B000D00.
Definition cfgP1 := 0x0B000D08.

Module M := riscv.Spec.Machine.

Lemma em_range_false cfg0 a0 a1 a2 a3 n lo hi w0 w1 :
  PmpSpec.region cfg0 a0 a1 a2 a3 n = Some (lo, hi) -> (hi <= lo \/ w1 < lo \/ hi <= w0) ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 n w0 w1 = false.
Proof.
  intros R H. unfold PmpSpec.entry_match. rewrite R. unfold PmpSpec.overlaps.
  rewrite !Bool.andb_false_iff, !Z.ltb_nlt, !Z.leb_nle. lia.
Qed.

Lemma em_range_true cfg0 a0 a1 a2 a3 n lo hi w0 w1 :
  PmpSpec.region cfg0 a0 a1 a2 a3 n = Some (lo, hi) -> lo < hi -> lo <= w1 -> w0 < hi ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 n w0 w1 = true.
Proof.
  intros R H1 H2 H3. unfold PmpSpec.entry_match. rewrite R. unfold PmpSpec.overlaps.
  rewrite !Bool.andb_true_iff, !Z.ltb_lt, !Z.leb_le. lia.
Qed.

Lemma em_none cfg0 a0 a1 a2 a3 n w0 w1 :
  PmpSpec.region cfg0 a0 a1 a2 a3 n = None -> PmpSpec.entry_match cfg0 a0 a1 a2 a3 n w0 w1 = false.
Proof. intros R. unfold PmpSpec.entry_match. rewrite R. reflexivity. Qed.

Lemma eok_user cfg0 a0 a1 a2 a3 at_ n lo hi w0 w1 :
  PmpSpec.region cfg0 a0 a1 a2 a3 n = Some (lo, hi) -> lo <= w0 -> w1 < hi -> PmpSpec.perm (PmpSpec.pmp_cfg cfg0 n) at_ = true ->
  PmpSpec.entry_ok cfg0 a0 a1 a2 a3 M.User at_ n w0 w1 = true.
Proof.
  intros R H1 H2 Hp. unfold PmpSpec.entry_ok. rewrite R. unfold PmpSpec.contains.
  rewrite Bool.andb_true_iff. split; [|exact Hp]. rewrite Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
Qed.

Lemma pmp_ok_hit1 cfg0 a0 a1 a2 a3 at_ addr sz :
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 0 (addr / 4) ((addr + sz - 1) / 4) = false ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 1 (addr / 4) ((addr + sz - 1) / 4) = true ->
  PmpSpec.entry_ok cfg0 a0 a1 a2 a3 M.User at_ 1 (addr / 4) ((addr + sz - 1) / 4) = true ->
  PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 M.User at_ addr sz = true.
Proof. intros H0 H1 Hok. unfold PmpSpec.pmp_ok. cbv zeta. rewrite H0, H1. exact Hok. Qed.

Lemma pmp_ok_hit3 cfg0 a0 a1 a2 a3 at_ addr sz :
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 0 (addr / 4) ((addr + sz - 1) / 4) = false ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 1 (addr / 4) ((addr + sz - 1) / 4) = false ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 2 (addr / 4) ((addr + sz - 1) / 4) = false ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 3 (addr / 4) ((addr + sz - 1) / 4) = true ->
  PmpSpec.entry_ok cfg0 a0 a1 a2 a3 M.User at_ 3 (addr / 4) ((addr + sz - 1) / 4) = true ->
  PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 M.User at_ addr sz = true.
Proof. intros H0 H1 H2 H3 Hok. unfold PmpSpec.pmp_ok. cbv zeta. rewrite H0, H1, H2, H3. exact Hok. Qed.

Lemma div4_lo x lo : lo * 4 <= x -> lo <= x / 4.
Proof. intros. apply Z.div_le_lower_bound; lia. Qed.
Lemma div4_hi x hi : x < hi * 4 -> x / 4 < hi.
Proof. intros. apply Z.div_lt_upper_bound; lia. Qed.

(** Côté spécification : les fenêtres des deux processus sont acceptées. *)
Section Spec.
  Variable at_ : M.AccessType.
  Variables addr sz : Z.
  Hypothesis Hsz : 0 < sz.

  Lemma p0_data :
    (at_ = M.Load \/ at_ = M.Store) -> 0x4000 <= addr -> addr + sz <= 0x6000 ->
    PmpSpec.pmp_ok cfgP0 0x800 0xC00 0x1000 0x1800 M.User at_ addr sz = true.
  Proof.
    intros Hat H1 H3. assert (A: 0x1000 <= addr / 4) by (apply div4_lo; lia). assert (B: (addr + sz - 1) / 4 < 0x1800) by (apply div4_hi; lia).
    apply pmp_ok_hit3.
    - apply em_none. reflexivity.
    - apply (em_range_false _ _ _ _ _ 1 0x800 0xC00); [reflexivity | right; right; lia].
    - apply em_none. reflexivity.
    - apply (em_range_true _ _ _ _ _ 3 0x1000 0x1800); [reflexivity|lia|lia|lia].
    - apply (eok_user _ _ _ _ _ _ 3 0x1000 0x1800); [reflexivity|lia|lia|idtac]. destruct Hat as [-> | ->]; reflexivity.
  Qed.

  Lemma p0_code :
    at_ = M.Load -> 0x2000 <= addr -> addr + sz <= 0x3000 ->
    PmpSpec.pmp_ok cfgP0 0x800 0xC00 0x1000 0x1800 M.User at_ addr sz = true.
  Proof.
    intros Hat H1 H3. assert (A: 0x800 <= addr / 4) by (apply div4_lo; lia). assert (B: (addr + sz - 1) / 4 < 0xC00) by (apply div4_hi; lia).
    apply pmp_ok_hit1.
    - apply em_none. reflexivity.
    - apply (em_range_true _ _ _ _ _ 1 0x800 0xC00); [reflexivity|lia|lia|lia].
    - apply (eok_user _ _ _ _ _ _ 1 0x800 0xC00); [reflexivity|lia|lia|idtac]. subst. reflexivity.
  Qed.

  Lemma p1_data :
    (at_ = M.Load \/ at_ = M.Store) -> 0x6000 <= addr -> addr + sz <= 0x10013000 ->
    PmpSpec.pmp_ok cfgP1 0xC00 0x1000 0x1800 0x4004C00 M.User at_ addr sz = true.
  Proof.
    intros Hat H1 H3. assert (A: 0x1800 <= addr / 4) by (apply div4_lo; lia). assert (B: (addr + sz - 1) / 4 < 0x4004C00) by (apply div4_hi; lia).
    apply pmp_ok_hit3.
    - apply (em_range_false _ _ _ _ _ 0 0 0xC00); [reflexivity | right; right; lia].
    - apply (em_range_false _ _ _ _ _ 1 0xC00 0x1000); [reflexivity | right; right; lia].
    - apply em_none. reflexivity.
    - apply (em_range_true _ _ _ _ _ 3 0x1800 0x4004C00); [reflexivity|lia|lia|lia].
    - apply (eok_user _ _ _ _ _ _ 3 0x1800 0x4004C00); [reflexivity|lia|lia|idtac]. destruct Hat as [-> | ->]; reflexivity.
  Qed.

  Lemma p1_code :
    at_ = M.Load -> 0x3000 <= addr -> addr + sz <= 0x4000 ->
    PmpSpec.pmp_ok cfgP1 0xC00 0x1000 0x1800 0x4004C00 M.User at_ addr sz = true.
  Proof.
    intros Hat H1 H3. assert (A: 0xC00 <= addr / 4) by (apply div4_lo; lia). assert (B: (addr + sz - 1) / 4 < 0x1000) by (apply div4_hi; lia).
    apply pmp_ok_hit1.
    - apply (em_range_false _ _ _ _ _ 0 0 0xC00); [reflexivity | right; right; lia].
    - apply (em_range_true _ _ _ _ _ 1 0xC00 0x1000); [reflexivity|lia|lia|lia].
    - apply (eok_user _ _ _ _ _ _ 1 0xC00 0x1000); [reflexivity|lia|lia|idtac]. subst. reflexivity.
  Qed.
End Spec.

Lemma cfgP0_legal : forall n, (n < 4)%nat -> Z.testbit (PmpSpec.pmp_cfg cfgP0 n) 4 = false.
Proof. intros n Hn. destruct n as [|[|[|[|n]]]]; try reflexivity; lia. Qed.

Lemma cfgP1_legal : forall n, (n < 4)%nat -> Z.testbit (PmpSpec.pmp_cfg cfgP1 n) 4 = false.
Proof. intros n Hn. destruct n as [|[|[|[|n]]]]; try reflexivity; lia. Qed.

(** Côté Sail : [pmpCheck] accepte. *)
Lemma sail_accepts st cfg0 a0 a1 a2 a3 (a: mword 34) sz access at_ :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> 0 < sz < 2 ^ 32 -> acc_ok access at_ ->
  PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 M.User at_ (uint a) sz = true ->
  run (pmpCheck (Physaddr a) sz access User) st = Some (None, st).
Proof.
  intros R Hsz Hacc Hok.
  assert (HF: exists f, run (accessFaultFromAccessType access) st = Some (f, st)).
  { destruct Hacc as [[-> _] | [-> _]]; eexists; reflexivity. }
  destruct HF as [f HF]. exact (pmpCheck_user_of_pmp_ok st cfg0 a0 a1 a2 a3 a sz access at_ f R Hsz Hacc HF Hok).
Qed.

Lemma acc_ok_ls access at_ : acc_ok access at_ -> at_ = M.Load \/ at_ = M.Store.
Proof. intros [[_ ->] | [_ ->]]; [left|right]; reflexivity. Qed.

Theorem sail_p0_data st (a: mword 34) sz access at_ :
  pmp_csr_rel st cfgP0 0x800 0xC00 0x1000 0x1800 -> 0 < sz -> 0x4000 <= uint a -> uint a + sz <= 0x6000 -> acc_ok access at_ ->
  run (pmpCheck (Physaddr a) sz access User) st = Some (None, st).
Proof.
  intros R Hsz H1 H2 Hacc. apply (sail_accepts st _ _ _ _ _ a sz access at_ R); [lia|exact Hacc|].
  apply p0_data; [lia|exact (acc_ok_ls _ _ Hacc)|lia|lia].
Qed.

Theorem sail_p0_code st (a: mword 34) sz :
  pmp_csr_rel st cfgP0 0x800 0xC00 0x1000 0x1800 -> 0 < sz -> 0x2000 <= uint a -> uint a + sz <= 0x3000 ->
  run (pmpCheck (Physaddr a) sz (Load Data) User) st = Some (None, st).
Proof.
  intros R Hsz H1 H2. apply (sail_accepts st _ _ _ _ _ a sz (Load Data) M.Load R); [lia|left; split; reflexivity|].
  apply p0_code; [lia|reflexivity|lia|lia].
Qed.

Theorem sail_p1_data st (a: mword 34) sz access at_ :
  pmp_csr_rel st cfgP1 0xC00 0x1000 0x1800 0x4004C00 -> 0 < sz -> 0x6000 <= uint a -> uint a + sz <= 0x10013000 -> acc_ok access at_ ->
  run (pmpCheck (Physaddr a) sz access User) st = Some (None, st).
Proof.
  intros R Hsz H1 H2 Hacc. apply (sail_accepts st _ _ _ _ _ a sz access at_ R); [lia|exact Hacc|].
  apply p1_data; [lia|exact (acc_ok_ls _ _ Hacc)|lia|lia].
Qed.

Theorem sail_p1_code st (a: mword 34) sz :
  pmp_csr_rel st cfgP1 0xC00 0x1000 0x1800 0x4004C00 -> 0 < sz -> 0x3000 <= uint a -> uint a + sz <= 0x4000 ->
  run (pmpCheck (Physaddr a) sz (Load Data) User) st = Some (None, st).
Proof.
  intros R Hsz H1 H2. apply (sail_accepts st _ _ _ _ _ a sz (Load Data) M.Load R); [lia|left; split; reflexivity|].
  apply p1_code; [lia|reflexivity|lia|lia].
Qed.
