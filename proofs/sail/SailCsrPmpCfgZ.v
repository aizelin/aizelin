(** * CSR : [pmp_legal] sur des octets à bits 7 à 4 nuls

    [pmp_legal_nibs] : si les quatre octets de [v] valent moins de 16 (bits 7 à 4 nuls), l'octet [j] de
    [pmp_legal v] est [legal_nib] de l'octet [j] de [v] (l'octet que calcule [pmpWriteCfg]) et [pmp_legal v] a ses
    bits 7 à 4 nuls.  La preuve vérifie par calcul les 65 536 combinaisons de quatre demi-octets.

    Axiomes : aucun. *)

Set Default Timeout 600.
From Stdlib Require Import ZArith Lia List.
Require processor.PmpSpec.
Require Import Aizelin.Sail.SailCsrPmpCfg.
Local Open Scope Z_scope.

Definition cbytes (c0 c1 c2 c3: Z) : Z := c0 + 256 * c1 + 65536 * c2 + 16777216 * c3.

Definition chk_one (c0 c1 c2 c3: Z) : bool :=
  let v := cbytes c0 c1 c2 c3 in
  (PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 0 =? legal_nib c0) && (PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 1 =? legal_nib c1)
  && (PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 2 =? legal_nib c2) && (PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 3 =? legal_nib c3)
  && (Z.land (PmpSpec.pmp_legal v) 4042322160 =? 0).

Definition chk_all : bool :=
  forallb (fun c0 => forallb (fun c1 => forallb (fun c2 => forallb (fun c3 => chk_one c0 c1 c2 c3) nibs) nibs) nibs) nibs.

Lemma chk_all_true : chk_all = true.
Proof. vm_compute. reflexivity. Qed.

Lemma chk_one_true (c0 c1 c2 c3: Z) : 0 <= c0 < 16 -> 0 <= c1 < 16 -> 0 <= c2 < 16 -> 0 <= c3 < 16 -> chk_one c0 c1 c2 c3 = true.
Proof.
  intros H0 H1 H2 H3. pose proof chk_all_true as C. unfold chk_all in C.
  rewrite forallb_forall in C. specialize (C c0 (in_nibs c0 H0)).
  rewrite forallb_forall in C. specialize (C c1 (in_nibs c1 H1)).
  rewrite forallb_forall in C. specialize (C c2 (in_nibs c2 H2)).
  rewrite forallb_forall in C. exact (C c3 (in_nibs c3 H3)).
Qed.

Lemma pmp_legal_cbytes (c0 c1 c2 c3: Z) : 0 <= c0 < 16 -> 0 <= c1 < 16 -> 0 <= c2 < 16 -> 0 <= c3 < 16 ->
  let v := cbytes c0 c1 c2 c3 in
  PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 0 = legal_nib c0 /\ PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 1 = legal_nib c1
  /\ PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 2 = legal_nib c2 /\ PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 3 = legal_nib c3
  /\ Z.land (PmpSpec.pmp_legal v) 4042322160 = 0.
Proof.
  intros H0 H1 H2 H3 v. pose proof (chk_one_true c0 c1 c2 c3 H0 H1 H2 H3) as C. unfold chk_one in C. fold v in C.
  repeat rewrite Bool.andb_true_iff in C. destruct C as [[[[C0 C1] C2] C3] C4].
  repeat split; apply Z.eqb_eq; assumption.
Qed.

Lemma pmp_legal_nibs (v: Z) : 0 <= v < 4294967296 ->
  v mod 256 < 16 -> (v / 256) mod 256 < 16 -> (v / 65536) mod 256 < 16 -> (v / 16777216) mod 256 < 16 ->
  PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 0 = legal_nib (v mod 256)
  /\ PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 1 = legal_nib ((v / 256) mod 256)
  /\ PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 2 = legal_nib ((v / 65536) mod 256)
  /\ PmpSpec.pmp_cfg (PmpSpec.pmp_legal v) 3 = legal_nib ((v / 16777216) mod 256)
  /\ Z.land (PmpSpec.pmp_legal v) 4042322160 = 0.
Proof.
  intros Hv H0 H1 H2 H3.
  assert (Hdec: v = cbytes (v mod 256) ((v / 256) mod 256) ((v / 65536) mod 256) ((v / 16777216) mod 256))
    by (unfold cbytes; lia).
  pose proof (pmp_legal_cbytes (v mod 256) ((v / 256) mod 256) ((v / 65536) mod 256) ((v / 16777216) mod 256)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as P.
  cbv zeta in P. rewrite <- Hdec in P. exact P.
Qed.
