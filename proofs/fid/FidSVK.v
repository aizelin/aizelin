(** T3, étape 3 (§5.10), palier 3 : encodage à plat des valeurs de tous les genres de Kami (structures, vecteurs,
    tableaux), tel que l'imprimeur les place dans un fil : premier champ à poids fort, éléments d'un vecteur ou d'un
    tableau d'indice croissant à poids croissant. *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics Kami.Lib.Struct Kami.Lib.VectorFacts.
Require Import fid.FidSym fid.FidSound fid.FidSV.
Local Open Scope Z_scope.

(** [packN w cnt f] : somme des [f j * 2^(j*w)] pour [j < cnt]. *)
Fixpoint packN (w cnt: nat) (f: nat -> Z) : Z :=
  match cnt with
  | O => 0
  | S c => f O + 2 ^ Z.of_nat w * packN w c (fun j => f (S j))
  end.

Fixpoint encK (k: Kind) : type k -> Z :=
  match k return type k -> Z with
  | Bool => Z.b2z
  | Bit n => @Zmod.unsigned (2 ^ Z.of_nat n)
  | Vector k' n => fun v => packN (kw k') (Nat.pow 2 n) (fun j => encK k' (v (natToWord n j)))
  | @Struct n ls =>
    (fix es m (ats: Vector.t (Attribute Kind) m) :
       (forall i : Fin.t m, Vector.nth (Vector.map (fun p => type (attrType p)) ats) i) -> Z :=
       match ats in Vector.t _ m' return (forall i : Fin.t m', Vector.nth (Vector.map (fun p => type (attrType p)) ats) i) -> Z with
       | Vector.nil _ => fun _ => 0
       | Vector.cons _ a m' ats' => fun s =>
           encK (attrType a) (s Fin.F1) * 2 ^ Z.of_nat (fields_w ats') + es m' ats' (fun i => s (Fin.FS i))
       end) n ls
  | Array k' n => fun v => packN (kw k') n (fun j => match Compare_dec.lt_dec j n with
                                                      | left H => encK k' (v (Fin.of_nat_lt H))
                                                      | right _ => 0 end)
  end.

Lemma packN_range w cnt (f: nat -> Z) :
  (forall j, (j < cnt)%nat -> 0 <= f j < 2 ^ Z.of_nat w) -> 0 <= packN w cnt f < 2 ^ Z.of_nat (cnt * w).
Proof.
  revert f. induction cnt as [|c IH]; intros f H; cbn [packN].
  - cbn. lia.
  - assert (H0: 0 <= f O < 2 ^ Z.of_nat w) by (apply H; lia).
    destruct (IH (fun j => f (S j)) (fun j Hj => H (S j) ltac:(lia))) as [Hl Hu].
    assert (Hp: 0 < 2 ^ Z.of_nat w) by (apply Z.pow_pos_nonneg; lia).
    replace (S c * w)%nat with (w + c * w)%nat by lia. rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
    split; [nia|]. nia.
Qed.

Lemma kw_struct n (ats: Vector.t (Attribute Kind) n) : kw (Struct ats) = fields_w ats.
Proof. induction ats as [|a m ats' IH]; cbn [kw fields_w]; [reflexivity|]. rewrite <- IH. reflexivity. Qed.

Fixpoint encK_range (k: Kind) {struct k} : forall v : type k, 0 <= encK k v < 2 ^ Z.of_nat (kw k).
Proof.
  destruct k as [|n|k' n|n ls|k' n].
  - intro v. cbn [encK kw]. destruct v; cbn; lia.
  - intro v. cbn [encK kw]. apply Zmod.unsigned_pos_bound. apply Z.pow_pos_nonneg; lia.
  - intro v. cbn [encK kw].
    apply (packN_range (kw k') (Nat.pow 2 n) (fun j => encK k' (v (natToWord n j)))).
    intros j _. apply encK_range.
  - rewrite kw_struct. revert ls.
    refine ((fix go m (ats: Vector.t (Attribute Kind) m) {struct ats} :
               forall s : (forall i : Fin.t m, Vector.nth (Vector.map (fun p => type (attrType p)) ats) i),
                 0 <= encK (Struct ats) s < 2 ^ Z.of_nat (fields_w ats) := _) n).
    destruct ats as [|a m' ats']; intro s.
    + cbn. lia.
    + pose proof (go m' ats' (fun i => s (Fin.FS i))) as IH. pose proof (encK_range (attrType a) (s Fin.F1)) as IHa.
      change (0 <= encK (attrType a) (s Fin.F1) * 2 ^ Z.of_nat (fields_w ats') + encK (Struct ats') (fun i => s (Fin.FS i))
              < 2 ^ Z.of_nat (fields_w (Vector.cons _ a m' ats'))).
      cbn [fields_w]. rewrite Nat2Z.inj_add, Z.pow_add_r by lia.
      assert (Hp: 0 < 2 ^ Z.of_nat (fields_w ats')) by (apply Z.pow_pos_nonneg; lia).
      assert (Hq: 0 < 2 ^ Z.of_nat (kw (attrType a))) by (apply Z.pow_pos_nonneg; lia). nia.
  - intro v. cbn [encK kw].
    apply (packN_range (kw k') n _).
    intros j Hj. destruct (Compare_dec.lt_dec j n) as [H|H]; [apply encK_range|lia].
Qed.

Lemma field_bound n (ats: Vector.t (Attribute Kind) n) (i: Fin.t n) :
  (field_off ats i + kw (FieldKind ats i) <= fields_w ats)%nat.
Proof.
  induction i as [m|m i IH]; revert ats; intro ats; apply (Vector.caseS' ats); clear ats; intros a ats'.
  - unfold FieldKind. cbn [field_off fields_w Vector.nth Vector.map]. rewrite Nat.add_comm. apply Nat.le_refl.
  - specialize (IH ats'). unfold FieldKind in IH |- *. simpl in IH |- *. lia.
Qed.

Lemma slice_hi X R (off w d: nat) :
  ((X * 2 ^ Z.of_nat (off + w + d) + R) / 2 ^ Z.of_nat off) mod 2 ^ Z.of_nat w = (R / 2 ^ Z.of_nat off) mod 2 ^ Z.of_nat w.
Proof.
  assert (Hb: 0 < 2 ^ Z.of_nat off) by (apply Z.pow_pos_nonneg; lia).
  assert (Hc: 0 < 2 ^ Z.of_nat w) by (apply Z.pow_pos_nonneg; lia).
  assert (E: X * 2 ^ Z.of_nat (off + w + d) = (X * 2 ^ Z.of_nat d * 2 ^ Z.of_nat w) * 2 ^ Z.of_nat off).
  { rewrite !Nat2Z.inj_add, !Z.pow_add_r by lia. ring. }
  rewrite E. rewrite Z.div_add_l by lia.
  rewrite Z.add_comm. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma field_ok n (i: Fin.t n) : forall (ats: Vector.t (Attribute Kind) n)
  (s : forall j : Fin.t n, Vector.nth (Vector.map (fun p => type (attrType p)) ats) j),
  encK (FieldKind ats i) (Vector_nth_map (@attrType _) type ats s i) =
  (encK (Struct ats) s / 2 ^ Z.of_nat (field_off ats i)) mod 2 ^ Z.of_nat (kw (FieldKind ats i)).
Proof.
  induction i as [m|m i IH]; intro ats; apply (Vector.caseS' ats); clear ats; intros a ats' s.
  - change (encK (attrType a) (s Fin.F1) = (encK (Struct (Vector.cons _ a m ats')) s / 2 ^ Z.of_nat (fields_w ats')) mod 2 ^ Z.of_nat (kw (attrType a))).
    change (encK (Struct (Vector.cons _ a m ats')) s) with
      (encK (attrType a) (s Fin.F1) * 2 ^ Z.of_nat (fields_w ats') + encK (Struct ats') (fun j => s (Fin.FS j))).
    pose proof (encK_range (attrType a) (s Fin.F1)) as HX.
    pose proof (encK_range (Struct ats') (fun j => s (Fin.FS j))) as HR. rewrite kw_struct in HR.
    assert (Hp: 0 < 2 ^ Z.of_nat (fields_w ats')) by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.div_add_l by lia. rewrite (Z.div_small _ _ HR). rewrite Z.add_0_r.
    symmetry. apply Z.mod_small. exact HX.
  - specialize (IH ats' (fun j => s (Fin.FS j))).
    change (encK (FieldKind ats' i) (Vector_nth_map (@attrType _) type ats' (fun j => s (Fin.FS j)) i) =
            (encK (Struct (Vector.cons _ a m ats')) s / 2 ^ Z.of_nat (field_off ats' i)) mod 2 ^ Z.of_nat (kw (FieldKind ats' i))).
    rewrite IH.
    change (encK (Struct (Vector.cons _ a m ats')) s) with
      (encK (attrType a) (s Fin.F1) * 2 ^ Z.of_nat (fields_w ats') + encK (Struct ats') (fun j => s (Fin.FS j))).
    pose proof (field_bound _ ats' i) as Hb.
    remember (field_off ats' i) as off. remember (kw (FieldKind ats' i)) as w.
    assert (Hd: fields_w ats' = (off + w + (fields_w ats' - (off + w)))%nat) by lia.
    rewrite Hd at 1. rewrite slice_hi. reflexivity.
Qed.

Lemma packN_slice w cnt (f: nat -> Z) j :
  (j < cnt)%nat -> (forall j, (j < cnt)%nat -> 0 <= f j < 2 ^ Z.of_nat w) ->
  (packN w cnt f / 2 ^ Z.of_nat (j * w)) mod 2 ^ Z.of_nat w = f j.
Proof.
  revert f j. induction cnt as [|c IH]; intros f j Hj H; [lia|]. cbn [packN].
  assert (Hc: 0 < 2 ^ Z.of_nat w) by (apply Z.pow_pos_nonneg; lia).
  assert (H0: 0 <= f O < 2 ^ Z.of_nat w) by (apply H; lia).
  destruct j as [|j'].
  - cbn [Nat.mul Z.of_nat]. rewrite Z.pow_0_r, Z.div_1_r.
    rewrite (Z.mul_comm (2 ^ Z.of_nat w)), Z.mod_add by lia. apply Z.mod_small. lia.
  - assert (E: Z.of_nat (S j' * w) = Z.of_nat w + Z.of_nat (j' * w)) by (rewrite <- Nat2Z.inj_add; f_equal; lia).
    rewrite E, Z.pow_add_r by lia.
    assert (Hq: 0 < 2 ^ Z.of_nat (j' * w)) by (apply Z.pow_pos_nonneg; lia).
    rewrite <- Z.div_div by lia.
    rewrite (Z.mul_comm (2 ^ Z.of_nat w)), Z.add_comm, Z.div_add_l by lia. rewrite (Z.div_small (f O)) by lia. rewrite Z.add_0_r.
    apply (IH (fun j => f (S j)) j'); [lia|]. intros j0 Hj0. apply H. lia.
Qed.

Lemma vec_index_ok k i (v: word i -> type k) (x: word i) :
  encK k (v x) = (encK (Vector k i) v / 2 ^ (Zmod.unsigned x * Z.of_nat (kw k))) mod 2 ^ Z.of_nat (kw k).
Proof.
  assert (Hj: (wordToNat x < Nat.pow 2 i)%nat).
  { apply Nat2Z.inj_lt. rewrite Z_of_nat_wordToNat, Nat2Z.inj_pow. change (Z.of_nat 2) with 2.
    exact (proj2 (Word.unsigned_range x)). }
  pose proof (packN_slice (kw k) (Nat.pow 2 i) (fun j => encK k (v (natToWord i j))) (wordToNat x) Hj
                (fun j _ => encK_range k (v (natToWord i j)))) as E.
  cbn beta in E. rewrite natToWord_wordToNat in E. rewrite Nat2Z.inj_mul, Z_of_nat_wordToNat in E.
  cbn [encK]. exact (eq_sym E).
Qed.

Lemma packN_ext w cnt (f g: nat -> Z) :
  (forall j, (j < cnt)%nat -> f j = g j) -> packN w cnt f = packN w cnt g.
Proof.
  revert f g. induction cnt as [|c IH]; intros f g H; cbn [packN]; [reflexivity|].
  rewrite (H O ltac:(lia)). f_equal. f_equal. apply IH. intros j Hj. apply H. lia.
Qed.
