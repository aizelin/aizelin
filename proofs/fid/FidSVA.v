(** T3, étape 3 (§5.10), palier 3g : lecture et mise à jour d'un élément de tableau (indice dans les bornes). *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVU fid.FidSVUp.

Lemma natToFin_of_nat_lt j : forall n (H: (j < S n)%nat), natToFin n j = Fin.of_nat_lt H.
Proof.
  induction j as [|j' IH]; intros n H.
  - cbn [natToFin Fin.of_nat_lt]. destruct n; reflexivity.
  - destruct n as [|n']; [lia|]. cbn [natToFin Fin.of_nat_lt]. f_equal. apply IH.
Qed.

Lemma of_nat_lt_inj p1 : forall p2 n (H1: (p1 < n)%nat) (H2: (p2 < n)%nat),
  Fin.of_nat_lt H1 = Fin.of_nat_lt H2 -> p1 = p2.
Proof.
  induction p1 as [|p1 IH]; intros p2 n H1 H2 E.
  - destruct p2 as [|p2]; [reflexivity|]. destruct n as [|n]; [lia|]. cbn [Fin.of_nat_lt] in E. discriminate E.
  - destruct p2 as [|p2]; [|].
    + destruct n as [|n]; [lia|]. cbn [Fin.of_nat_lt] in E. discriminate E.
    + destruct n as [|n]; [lia|]. cbn [Fin.of_nat_lt] in E. apply Fin.FS_inj in E. f_equal. eapply IH. exact E.
Qed.

Lemma of_nat_lt_pi p : forall n (H1 H2: (p < n)%nat), Fin.of_nat_lt H1 = Fin.of_nat_lt H2.
Proof.
  induction p as [|p IH]; intros n H1 H2; destruct n as [|n]; [lia|reflexivity|lia|].
  cbn [Fin.of_nat_lt]. f_equal. apply IH.
Qed.

Lemma natToFin_min n : forall j, natToFin n j = natToFin n (Nat.min j n).
Proof.
  induction n as [|n IH]; intro j.
  - destruct j; reflexivity.
  - destruct j as [|j']; [reflexivity|]. cbn [natToFin Nat.min]. f_equal. apply IH.
Qed.

Open Scope Z_scope.

Lemma arr_index_ok k sz (f: Fin.t (S sz) -> type k) j (H: (j < S sz)%nat) :
  encK k (f (natToFin sz j)) =
  (encK (Array k (S sz)) f / 2 ^ (Z.of_nat j * Z.of_nat (kw k))) mod 2 ^ Z.of_nat (kw k).
Proof.
  cbn [encK].
  pose proof (packN_slice (kw k) (S sz)
    (fun j0 => match Compare_dec.lt_dec j0 (S sz) with left H0 => encK k (f (Fin.of_nat_lt H0)) | right _ => 0 end) j H
    ltac:(intros j0 Hj0; cbn beta; destruct (Compare_dec.lt_dec j0 (S sz)) as [H0|H0]; [apply encK_range|lia])) as E.
  cbn beta in E. destruct (Compare_dec.lt_dec j (S sz)) as [H0|H0] eqn:Ed; [|lia].
  rewrite (natToFin_of_nat_lt j sz H0). rewrite Nat2Z.inj_mul in E. rewrite E. reflexivity.
Qed.

Lemma arr_update_ok k sz (f: Fin.t (S sz) -> type k) j (H: (j < S sz)%nat) (x: type k) :
  encK (Array k (S sz)) (fun fini => if Fin.eq_dec fini (natToFin sz j) then x else f fini) =
  sv_updv (kw k) (encK (Array k (S sz)) f) (Z.of_nat j) (encK k x).
Proof.
  cbn [encK]. unfold sv_updv.
  set (F := fun j0 => match Compare_dec.lt_dec j0 (S sz) with left H0 => encK k (f (Fin.of_nat_lt H0)) | right _ => 0 end).
  assert (Hr: forall j0, (j0 < S sz)%nat -> 0 <= F j0 < 2 ^ Z.of_nat (kw k)).
  { intros j0 Hj0. unfold F. destruct (Compare_dec.lt_dec j0 (S sz)) as [H0|H0]; [apply encK_range|lia]. }
  rewrite (packN_ext (kw k) (S sz) _ (fun j0 => if Nat.eqb j0 j then encK k x else F j0)).
  - rewrite (packN_update (kw k) (S sz) F j (encK k x) H Hr (encK_range k x)). reflexivity.
  - intros j0 Hj0. cbn beta. destruct (Compare_dec.lt_dec j0 (S sz)) as [H0|H0]; [|lia].
    rewrite (natToFin_of_nat_lt j sz H).
    destruct (Fin.eq_dec (Fin.of_nat_lt H0) (Fin.of_nat_lt H)) as [E|N].
    + apply of_nat_lt_inj in E. subst j0. rewrite Nat.eqb_refl. reflexivity.
    + destruct (Nat.eqb j0 j) eqn:Eb.
      * apply Nat.eqb_eq in Eb. subst j0. exfalso. apply N. apply of_nat_lt_pi.
      * unfold F. destruct (Compare_dec.lt_dec j0 (S sz)) as [H1|H1]; [|lia].
        f_equal. f_equal. apply of_nat_lt_pi.
Qed.
