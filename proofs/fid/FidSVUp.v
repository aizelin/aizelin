(** T3, étape 3 (§5.10), palier 3e : mise à jour d'une tranche d'une somme empaquetée par masque. *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVU.
Local Open Scope Z_scope.

Lemma packN_split w cnt (f: nat -> Z) j0 : (j0 < cnt)%nat ->
  packN w cnt f = packN w j0 f + 2 ^ Z.of_nat (j0 * w) *
    (f j0 + 2 ^ Z.of_nat w * packN w (cnt - j0 - 1) (fun j => f (j0 + 1 + j)%nat)).
Proof.
  revert cnt f. induction j0 as [|j' IH]; intros cnt f Hj.
  - destruct cnt as [|c]; [lia|]. cbn [packN]. cbn [Nat.mul Z.of_nat]. rewrite Z.pow_0_r.
    replace (S c - 0 - 1)%nat with c by lia. cbn [Nat.add]. ring.
  - destruct cnt as [|c]; [lia|]. cbn [packN].
    replace (S c - S j' - 1)%nat with (c - j' - 1)%nat by lia.
    rewrite (IH c (fun j => f (S j)) ltac:(lia)).
    replace (S j' * w)%nat with (w + j' * w)%nat by lia. rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
    cbn [Nat.add]. ring_simplify. reflexivity.
Qed.

Lemma packN_update w cnt (f: nat -> Z) j0 x : (j0 < cnt)%nat ->
  (forall j, (j < cnt)%nat -> 0 <= f j < 2 ^ Z.of_nat w) -> 0 <= x < 2 ^ Z.of_nat w ->
  packN w cnt (fun j => if Nat.eqb j j0 then x else f j) =
  Z.lor (Z.ldiff (packN w cnt f) (Z.shiftl (Z.ones (Z.of_nat w)) (Z.of_nat j0 * Z.of_nat w)))
        (Z.shiftl x (Z.of_nat j0 * Z.of_nat w)).
Proof.
  intros Hj Hf Hx.
  rewrite (packN_split w cnt f j0 Hj).
  rewrite (packN_split w cnt (fun j => if Nat.eqb j j0 then x else f j) j0 Hj).
  rewrite (packN_ext w j0 (fun j => if Nat.eqb j j0 then x else f j) f).
  2:{ intros j Hjj. destruct (Nat.eqb j j0) eqn:E; [apply Nat.eqb_eq in E; lia|reflexivity]. }
  rewrite (packN_ext w (cnt - j0 - 1) (fun j => (fun j1 => if Nat.eqb j1 j0 then x else f j1) (j0 + 1 + j)%nat) (fun j => f (j0 + 1 + j)%nat)).
  2:{ intros j Hjj. cbn beta. destruct (Nat.eqb (j0 + 1 + j) j0) eqn:E; [apply Nat.eqb_eq in E; lia|reflexivity]. }
  cbn beta. rewrite Nat.eqb_refl.
  destruct (packN_range w j0 f ltac:(intros j Hjj; apply Hf; lia)) as [HA1 HA2].
  destruct (packN_range w (cnt - j0 - 1) (fun j => f (j0 + 1 + j)%nat) ltac:(intros j Hjj; apply Hf; lia)) as [HB1 HB2].
  rewrite Nat2Z.inj_mul. rewrite Nat2Z.inj_mul in HA2.
  assert (Hw: 0 <= Z.of_nat w) by lia. assert (Hs: 0 <= Z.of_nat j0 * Z.of_nat w) by nia.
  symmetry. exact (upd_slot _ _ _ _ _ _ (conj HA1 HA2) (Hf j0 Hj) Hx HB1 Hs Hw).
Qed.

Definition sv_updv (w: nat) (y z x: Z) : Z :=
  Z.lor (Z.ldiff y (Z.shiftl (Z.ones (Z.of_nat w)) (z * Z.of_nat w))) (Z.shiftl x (z * Z.of_nat w)).

Lemma vec_update_ok k i (f: word i -> type k) (z: word i) (x: type k) :
  encK (Vector k i) (fun w => if weq w z then x else f w) =
  sv_updv (kw k) (encK (Vector k i) f) (Zmod.unsigned z) (encK k x).
Proof.
  cbn [encK]. unfold sv_updv.
  assert (Hj: (wordToNat z < Nat.pow 2 i)%nat).
  { apply Nat2Z.inj_lt. rewrite Z_of_nat_wordToNat, Nat2Z.inj_pow. change (Z.of_nat 2) with 2.
    exact (proj2 (Word.unsigned_range z)). }
  rewrite (packN_ext (kw k) (Nat.pow 2 i) _ (fun j => if Nat.eqb j (wordToNat z) then encK k x else encK k (f (natToWord i j)))).
  - rewrite (packN_update (kw k) (Nat.pow 2 i) (fun j => encK k (f (natToWord i j))) (wordToNat z) (encK k x) Hj
      (fun j _ => encK_range k (f (natToWord i j))) (encK_range k x)).
    rewrite Z_of_nat_wordToNat. reflexivity.
  - intros j Hjj. cbn beta. destruct (Nat.eqb j (wordToNat z)) eqn:E.
    + apply Nat.eqb_eq in E. subst j. rewrite natToWord_wordToNat. destruct (weq z z) as [_|N]; [reflexivity|exfalso; apply N; reflexivity].
    + apply Nat.eqb_neq in E. destruct (weq (natToWord i j) z) as [Hw|Hn]; [|reflexivity].
      exfalso. apply E. rewrite <- Hw. rewrite wordToNat_natToWord_2; [reflexivity|]. exact Hjj.
Qed.
