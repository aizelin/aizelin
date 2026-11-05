(** T3, étape 3 (§5.10), palier 3e : lemmes sur les bits d'une somme [a + 2^k * b], pour la mise à jour d'une tranche
    d'un vecteur par masque (imprimeur : [(y & ~(masque << z*w)) | (x << z*w)]). *)

From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.

Lemma b2z_inj (a b: bool) : Z.b2z a = Z.b2z b -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.

Lemma tb_add a b k p : 0 <= a < 2 ^ k -> 0 <= b -> 0 <= k -> 0 <= p ->
  Z.testbit (a + 2 ^ k * b) p = if Z.ltb p k then Z.testbit a p else Z.testbit b (p - k).
Proof.
  intros Ha Hb Hk Hp.
  assert (Hk2: 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp2: 0 < 2 ^ p) by (apply Z.pow_pos_nonneg; lia).
  apply b2z_inj. rewrite Z.testbit_spec' by lia.
  destruct (Z.ltb p k) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E].
  - rewrite Z.testbit_spec' by lia.
    assert (Hkp: 2 ^ k = 2 ^ p * 2 ^ (k - p)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (Hev: 2 ^ (k - p) = 2 * 2 ^ (k - p - 1)) by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
    replace (a + 2 ^ k * b) with (2 ^ (k - p) * b * 2 ^ p + a) by (rewrite Hkp; ring).
    rewrite Z.div_add_l by lia. rewrite Hev.
    replace (2 * 2 ^ (k - p - 1) * b + a / 2 ^ p) with (a / 2 ^ p + 2 ^ (k - p - 1) * b * 2) by ring.
    rewrite Z.mod_add by lia. reflexivity.
  - rewrite Z.testbit_spec' by lia.
    assert (Hpk: 2 ^ p = 2 ^ k * 2 ^ (p - k)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
    assert (Hq: 0 < 2 ^ (p - k)) by (apply Z.pow_pos_nonneg; lia).
    rewrite Hpk, <- Z.div_div by lia.
    replace (a + 2 ^ k * b) with (b * 2 ^ k + a) by ring.
    rewrite Z.div_add_l by lia. rewrite (Z.div_small a) by lia. rewrite Z.add_0_r. reflexivity.
Qed.

Lemma tb_small a w p : 0 <= a < 2 ^ w -> 0 <= w -> 0 <= p -> w <= p -> Z.testbit a p = false.
Proof.
  intros Ha Hw Hp Hwp. pose proof (tb_add a 0 w p Ha ltac:(lia) Hw Hp) as H.
  rewrite Z.mul_0_r, Z.add_0_r in H. rewrite H. apply Z.ltb_ge in Hwp. rewrite Hwp. apply Z.bits_0.
Qed.

Lemma upd_slot A f x B s w : 0 <= A < 2 ^ s -> 0 <= f < 2 ^ w -> 0 <= x < 2 ^ w -> 0 <= B -> 0 <= s -> 0 <= w ->
  Z.lor (Z.ldiff (A + 2 ^ s * (f + 2 ^ w * B)) (Z.shiftl (Z.ones w) s)) (Z.shiftl x s) = A + 2 ^ s * (x + 2 ^ w * B).
Proof.
  intros HA Hf Hx HB Hs Hw.
  assert (HC: 0 <= f + 2 ^ w * B) by (pose proof (Z.pow_nonneg 2 w ltac:(lia)); nia).
  assert (HD: 0 <= x + 2 ^ w * B) by (pose proof (Z.pow_nonneg 2 w ltac:(lia)); nia).
  apply Z.bits_inj_iff. intro p.
  destruct (Z.ltb p 0) eqn:Hneg; [apply Z.ltb_lt in Hneg|apply Z.ltb_ge in Hneg].
  - rewrite !Z.testbit_neg_r by lia. reflexivity.
  - rewrite Z.lor_spec, Z.ldiff_spec, !Z.shiftl_spec by lia.
    rewrite (tb_add A (f + 2 ^ w * B) s p HA HC Hs Hneg).
    rewrite (tb_add A (x + 2 ^ w * B) s p HA HD Hs Hneg).
    destruct (Z.ltb p s) eqn:Hps; [apply Z.ltb_lt in Hps|apply Z.ltb_ge in Hps].
    + rewrite (Z.testbit_neg_r (Z.ones w) (p - s)) by lia. rewrite (Z.testbit_neg_r x (p - s)) by lia.
      cbn. rewrite Bool.andb_true_r, Bool.orb_false_r. reflexivity.
    + rewrite (tb_add f B w (p - s) Hf HB Hw ltac:(lia)). rewrite (tb_add x B w (p - s) Hx HB Hw ltac:(lia)).
      rewrite (Z.testbit_ones_nonneg w (p - s) Hw ltac:(lia)).
      destruct (Z.ltb (p - s) w) eqn:Hw2.
      * cbn. rewrite Bool.andb_false_r. reflexivity.
      * apply Z.ltb_ge in Hw2. rewrite (tb_small x w (p - s) Hx Hw ltac:(lia) Hw2). cbn.
        rewrite Bool.andb_true_r, Bool.orb_false_r. reflexivity.
Qed.
