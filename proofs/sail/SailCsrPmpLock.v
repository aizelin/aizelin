(** * CSR : les entrées PMP 0 à 3 ne sont pas verrouillées sous [csr_rel]

    [lockfree k st] : l'entrée [k] n'est pas verrouillée et l'entrée [k + 1] n'est pas une TOR verrouillée (les deux
    conditions qui rendent [pmpWriteAddrReg] sans effet).  [lockfree_of_rel] : [csr_rel] sur [csr_tblP] en donne
    la preuve pour [k < 4] : les octets 0 à 3 de Sail égalent ceux de la spécification, dont les bits 7 à 4 sont
    nuls ([pmp_legal]), et l'entrée [e_pl4] dit que le bit L de l'octet 4 est nul.

    Axiomes : aucun (hors ceux des fonctions du modèle que les définitions mentionnent). *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import processor.PrivPlatform.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailDecode
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrPmp.
Import Defs.
Local Open Scope Z_scope.

Definition bytes_lt128 : list Z := map Z.of_nat (seq 0 128).

Lemma bytes_unlocked :
  forallb (fun c => andb (negb (pmpLocked (mword_of_int c : mword 8))) (negb (pmpTORLocked (mword_of_int c : mword 8)))) bytes_lt128 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma lt128 (x: Z) : 0 <= x < 256 -> Z.testbit x 7 = false -> x < 128.
Proof.
  intros R H. destruct (Z_lt_dec x 128) as [Hl|Hge]; [exact Hl|exfalso].
  assert (Hd: x / 128 = 1) by (symmetry; apply Z.div_unique_pos with (r := x - 128); lia).
  assert (Hs: Z.shiftr x 7 = 1) by (rewrite Z.shiftr_div_pow2 by lia; exact Hd).
  assert (Hb: Z.testbit x 7 = Z.testbit (Z.shiftr x 7) 0) by (rewrite Z.shiftr_spec by lia; reflexivity).
  rewrite Hs in Hb. rewrite H in Hb. discriminate.
Qed.

Lemma byte_L_false (b: mword 8) : Z.testbit (uint b) 7 = false -> pmpLocked b = false /\ pmpTORLocked b = false.
Proof.
  intros H. pose proof (uint_range b) as R. cbn in R. specialize (R ltac:(lia)).
  assert (Hlt: 0 <= uint b < 128) by (pose proof (lt128 (uint b) ltac:(lia) H); lia).
  assert (Hb: b = mword_of_int (uint b)).
  { apply mw_ext_gen. rewrite uint_of_int by lia. rewrite Z.mod_small by (cbn; lia). reflexivity. }
  assert (Hin: In (uint b) bytes_lt128).
  { unfold bytes_lt128. apply in_map_iff. exists (Z.to_nat (uint b)). split; [lia|]. apply in_seq. lia. }
  pose proof (proj1 (forallb_forall _ _) bytes_unlocked _ Hin) as G.
  apply Bool.andb_true_iff in G. destruct G as [G1 G2].
  apply Bool.negb_true_iff in G1. apply Bool.negb_true_iff in G2.
  rewrite <- Hb in G1, G2. split; assumption.
Qed.

Definition lockfree (k: Z) (st: sstate) : Prop :=
  pmpLocked (vec_access_dec (st pmpcfg_n) k) = false /\ pmpTORLocked (vec_access_dec (st pmpcfg_n) (k + 1)) = false.

Lemma legal_bit7 (c: Z) (n: nat) : Z.land c 4042322160 = 0 -> (n < 4)%nat ->
  Z.testbit (PmpSpec.pmp_cfg c n) 7 = false.
Proof.
  intros H Hn. unfold PmpSpec.pmp_cfg.
  assert (Hb: Z.testbit (Z.land c 4042322160) (8 * Z.of_nat n + 7) = false) by (rewrite H; apply Z.bits_0).
  rewrite Z.land_spec in Hb.
  rewrite Z.land_spec, Z.shiftr_spec by lia.
  assert (Hm: Z.testbit 4042322160 (8 * Z.of_nat n + 7) = true).
  { destruct n as [|[|[|[|n]]]]; try (vm_compute; reflexivity). exfalso. lia. }
  rewrite Hm in Hb. rewrite Bool.andb_true_r in Hb.
  replace (7 + 8 * Z.of_nat n) with (8 * Z.of_nat n + 7) by lia. rewrite Hb.
  reflexivity.
Qed.

Lemma byte_bit7 (st: sstate) (cs: PrivRegs) (j: nat) : (j < 4)%nat -> csr_rel csr_tblP st cs ->
  Z.testbit (uint (vec_access_dec (st pmpcfg_n) (Z.of_nat j))) 7 = false.
Proof.
  intros Hj H.
  assert (Hleg: Z.land (r_pmpcfg0 cs) 4042322160 = 0) by exact (eq_sym (H e_plegal ltac:(repeat (first [left; reflexivity | right])))).
  assert (Hbyte: uint (vec_access_dec (st pmpcfg_n) (Z.of_nat j)) = PmpSpec.pmp_cfg (r_pmpcfg0 cs) j).
  { destruct j as [|[|[|[|j]]]]; try (exfalso; lia).
    - exact (H (e_pcfg 0) (or_introl eq_refl)).
    - exact (H (e_pcfg 1) (or_intror (or_introl eq_refl))).
    - exact (H (e_pcfg 2) (or_intror (or_intror (or_introl eq_refl)))).
    - exact (H (e_pcfg 3) (or_intror (or_intror (or_intror (or_introl eq_refl))))). }
  rewrite Hbyte. exact (legal_bit7 _ _ Hleg Hj).
Qed.

Lemma byte4_bit7 (st: sstate) (cs: PrivRegs) : csr_rel csr_tblP st cs ->
  Z.testbit (uint (vec_access_dec (st pmpcfg_n) 4)) 7 = false.
Proof.
  intros H.
  assert (E: Z.shiftr (uint (vec_access_dec (st pmpcfg_n) 4)) 7 = 0)
    by exact (H e_pl4 ltac:(repeat (first [left; reflexivity | right]))).
  assert (Hb: Z.testbit (uint (vec_access_dec (st pmpcfg_n) 4)) 7 = Z.testbit (Z.shiftr (uint (vec_access_dec (st pmpcfg_n) 4)) 7) 0)
    by (rewrite Z.shiftr_spec by lia; reflexivity).
  rewrite Hb, E. apply Z.bits_0.
Qed.

Lemma lockfree_of_rel (k: nat) (st: sstate) (cs: PrivRegs) : (k < 4)%nat -> csr_rel csr_tblP st cs -> lockfree (Z.of_nat k) st.
Proof.
  intros Hk H. split.
  - exact (proj1 (byte_L_false _ (byte_bit7 st cs k Hk H))).
  - replace (Z.of_nat k + 1) with (Z.of_nat (S k)) by lia.
    destruct (Nat.eq_dec (S k) 4) as [E|E].
    + rewrite E. change (Z.of_nat 4) with 4. exact (proj2 (byte_L_false _ (byte4_bit7 st cs H))).
    + exact (proj2 (byte_L_false _ (byte_bit7 st cs (S k) ltac:(lia) H))).
Qed.
