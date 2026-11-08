(** T3, palier 19, partie 2 : validation du texte relu contre le programme de fils, et sa correction.

    [validate] prend le module RELU par la spécification de FidSVText.v ([read_mod] du texte imprimé) et le programme de
    fils [(rs, ws)] de [FidMod.mk_mod] ; il ne regarde jamais le code de l'afficheur.  Pour chaque fil du texte nommé
    [t<k>] avec [k] un nœud de [ws], l'expression relue doit être, à des noms d'opérande près, l'expression SystemVerilog
    [expect n] attendue pour le nœud (écrite ici d'après la sémantique de [evs], pas d'après l'afficheur), et chaque nom
    d'opérande doit désigner l'opérande du nœud ; tout autre fil doit être un littéral ; chaque sortie doit être affectée
    du nom qui désigne sa référence.  [validate_sound] : si [validate] vaut vrai, l'évaluation du module selon la
    spécification ([mod_eval]) réussit et chaque sortie de largeur non nulle vaut la valeur de sa référence, celle-là
    même ([evs (env_total env (evprog env ws))]) que les théorèmes de fidélité des paliers 12 à 16 relient à Kami. *)

From Coq Require Import String Ascii List ZArith Arith Bool Lia.
Require Import Kami.Lib.Word Kami.Syntax.
Require Import fid.FidSym fid.FidSV fid.FidSVK fid.FidSVUp fid.FidSVTree fid.FidFlat fid.FidPrint fid.FidSVText.
Import ListNotations.
Local Open Scope Z_scope.

(** * Ce que le texte doit dire pour chaque nœud *)

Definition opnds (n: sv) : list sv :=
  match n with
  | VVar _ _ | VLit _ _ => nil
  | VNotB a | VInv _ a | VNeg _ a | VSlice _ _ a | VZext _ a | VSext _ _ a => [a]
  | VAndB a b | VOrB a b | VAdd _ a b | VSub _ a b | VAnd a b | VOr a b | VXor a b | VSll _ a b | VSrl a b | VSra _ a b
  | VConcat _ a b | VIndex _ a b | VIndexC _ _ a b | VEq a b | VLt a b | VSlt _ a b
  | VMul _ a b | VUdiv _ a b | VUmod a b | VSquot _ a b | VSrem _ a b => [a; b]
  | VUpdV _ a b c | VUpdC _ _ a b c | VMux a b c => [a; b; c]
  end.

Definition mulw (z: sv) (w: nat) : gexpr sv := GBin BMul (GId z) (GDec (Z.of_nat w)).

(** Mise à jour d'un élément de [w] bits d'un vecteur de [W] bits : [(y & ~(masque << i*w)) | ({0, x} << i*w)]. *)
Definition updx (W w: nat) (y z x: sv) : gexpr sv :=
  GBin BOr (GBin BAnd (GId y) (GUn UNot (GBin BShl (GCat (GSized (W - w) 0) (GRep 1 (GRep w (GRep 1 (GSized 1 1)))))
                                                    (mulw z w))))
           (GBin BShl (GCat (GSized (W - w) 0) (GRep 1 (GId x))) (mulw z w)).

Definition expect (n: sv) : option (gexpr sv) :=
  match n with
  | VNotB a => Some (GUn ULNot (GId a))
  | VAndB a b => Some (GBin BLAnd (GId a) (GId b))
  | VOrB a b => Some (GBin BLOr (GId a) (GId b))
  | VInv _ a => Some (GUn UNot (GId a))
  | VNeg _ a => Some (GUn UNeg (GId a))
  | VAdd _ a b => Some (GBin BAdd (GId a) (GId b))
  | VSub _ a b => Some (GBin BSub (GId a) (GId b))
  | VAnd a b => Some (GBin BAnd (GId a) (GId b))
  | VOr a b => Some (GBin BOr (GId a) (GId b))
  | VXor a b => Some (GBin BXor (GId a) (GId b))
  | VSll _ a b => Some (GBin BShl (GId a) (GId b))
  | VSrl a b => Some (GBin BShr (GId a) (GId b))
  | VSra _ a b => Some (GBin BAshr (GSigned (GId a)) (GId b))
  | VConcat w2 a b =>
    if Nat.eqb (svw a) 0 then (if Nat.eqb w2 0 then None else Some (GRep 1 (GId b)))
    else if Nat.eqb w2 0 then Some (GRep 1 (GId a)) else Some (GCat (GId a) (GRep 1 (GId b)))
  | VSlice w lo a => Some (GSel a (lo + w - 1) lo)
  | VZext m2 a =>
    if Nat.leb m2 (svw a) then Some (GSel a (m2 - 1) 0) else Some (GCat (GSized (m2 - svw a) 0) (GRep 1 (GId a)))
  | VSext m1 m2 a =>
    if Nat.leb m2 m1 then Some (GSel a (m2 - 1) 0)
    else Some (GCat (GRep (m2 - m1) (GRep 1 (GSel a (m1 - 1) (m1 - 1)))) (GRep 1 (GId a)))
  | VIndex w a x => Some (GPart a (mulw x w) w)
  | VIndexC w _ a x => Some (GPart a (mulw x w) w)
  | VUpdV w a b c => Some (updx (svw a) w a b c)
  | VUpdC w _ a b c => Some (updx (svw a) w a b c)
  | VMux c a b => Some (GCond (GId c) (GId a) (GId b))
  | VEq a b => if Nat.eqb (svw a) 0 then Some (GSized 1 1) else Some (GBin BEq (GId a) (GId b))
  | VLt a b => Some (GBin BLt (GId a) (GId b))
  | VSlt _ a b => Some (GBin BLt (GSigned (GId a)) (GSigned (GId b)))
  | _ => None
  end.

(** Conditions de largeur d'un nœud (calcul booléen, contrôlé sur le code extrait). *)
Definition big (n: nat) : bool := Z.ltb (Z.of_nat n) 2147483648.

Definition wt_node (n: sv) : bool :=
  match n with
  | VNotB a => Nat.eqb (svw a) 1
  | VAndB a b | VOrB a b => Nat.eqb (svw a) 1 && Nat.eqb (svw b) 1
  | VInv w a | VNeg w a => Nat.eqb (svw a) w
  | VAdd w a b | VSub w a b => Nat.eqb (svw a) w && Nat.eqb (svw b) w
  | VAnd a b | VOr a b | VXor a b => Nat.eqb (svw b) (svw a)
  | VSll w a _ | VSra w a _ => Nat.eqb (svw a) w
  | VSrl _ _ => true
  | VConcat w2 _ b => Nat.eqb (svw b) w2
  | VSlice w lo a => Nat.leb (lo + w) (svw a)
  | VZext _ _ => true
  | VSext m1 _ a => Nat.eqb (svw a) m1 && Nat.ltb 0 m1
  | VIndex w a x => Nat.ltb 0 w && Z.eqb (Z.of_nat (svw a)) (2 ^ Z.of_nat (svw x) * Z.of_nat w) && big (svw a)
  | VIndexC w sz a x =>
    Nat.ltb 0 w && Nat.eqb (svw a) (S sz * w) && Z.leb (2 ^ Z.of_nat (svw x)) (Z.of_nat (S sz)) && big (svw a)
  | VUpdV w a b c =>
    Nat.ltb 0 w && Z.eqb (Z.of_nat (svw a)) (2 ^ Z.of_nat (svw b) * Z.of_nat w) && Nat.eqb (svw c) w
    && Nat.ltb w (svw a) && big (svw a)
  | VUpdC w sz a b c =>
    Nat.ltb 0 w && Nat.eqb (svw a) (S sz * w) && Z.leb (2 ^ Z.of_nat (svw b)) (Z.of_nat (S sz)) && Nat.eqb (svw c) w
    && Nat.ltb w (svw a) && big (svw a)
  | VMux c a b => Nat.eqb (svw a) (svw b) && Nat.ltb 0 (svw c)
  | VEq a b | VLt a b => Nat.eqb (svw a) (svw b)
  | VSlt w a b => Nat.eqb (svw a) w && Nat.eqb (svw b) w
  | VMul _ _ _ | VUdiv _ _ _ | VUmod _ _ | VSquot _ _ _ | VSrem _ _ _ => true
  | VVar _ _ | VLit _ _ => false
  end.

(** * Lemmes de valeurs *)

Lemma p2_pos w : 0 < p2 w.
Proof. unfold p2. apply Z.pow_pos_nonneg; lia. Qed.

Lemma p2_mono a b : (a <= b)%nat -> p2 a <= p2 b.
Proof. intro H. unfold p2. apply Z.pow_le_mono_r; lia. Qed.

Lemma p2_add a b : p2 (a + b) = p2 a * p2 b.
Proof. unfold p2. rewrite Nat2Z.inj_add. apply Z.pow_add_r; lia. Qed.

Lemma p2_S a : p2 (S a) = 2 * p2 a.
Proof. unfold p2. rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia. reflexivity. Qed.

Lemma md_range w v : 0 <= md w v < p2 w.
Proof. unfold md. apply Z.mod_pos_bound. apply p2_pos. Qed.

Lemma md_small w v : 0 <= v < p2 w -> md w v = v.
Proof. intro H. unfold md. apply Z.mod_small. exact H. Qed.

Lemma md_md w v : md w (md w v) = md w v.
Proof. apply md_small. apply md_range. Qed.

Lemma ext_u v lv W : 0 <= v < p2 lv -> (lv <= W)%nat -> ext v lv W false = v.
Proof. intros H HW. unfold ext. apply md_small. pose proof (p2_mono _ _ HW). lia. Qed.

Lemma md_sgn w v : 0 <= v < p2 w -> md w (sgn w v) = v.
Proof.
  intro H. unfold sgn. destruct (Z.ltb (2 * v) (p2 w)); [apply md_small; exact H|].
  unfold md. rewrite <- (Z.mod_add (v - p2 w) 1 (p2 w)) by (pose proof (p2_pos w); lia).
  replace (v - p2 w + 1 * p2 w) with v by ring. apply Z.mod_small. exact H.
Qed.

Lemma ext_s v w : 0 <= v < p2 w -> ext v w w true = v.
Proof. intro H. unfold ext. apply md_sgn. exact H. Qed.

Lemma tz_md w z : tz w z = md w z. Proof. reflexivity. Qed.
Lemma signed_sgn w a : sv_signed w a = sgn w a. Proof. reflexivity. Qed.
Lemma pw2_p2 w : pw2 w = p2 w. Proof. reflexivity. Qed.

Lemma bits_above a w : 0 <= a < p2 w -> forall n, Z.of_nat w <= n -> Z.testbit a n = false.
Proof.
  intros H n Hn. rewrite <- (md_small w a H). unfold md, p2. apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma md_bits w x : 0 <= x -> (forall n, Z.of_nat w <= n -> Z.testbit x n = false) -> md w x = x.
Proof.
  intros H0 H. unfold md, p2. apply Z.bits_inj'. intros n Hn.
  rewrite Z.testbit_mod_pow2 by lia. destruct (Z.ltb_spec n (Z.of_nat w)); cbn [andb].
  - reflexivity.
  - symmetry. apply H. lia.
Qed.

Lemma range_bits w x : 0 <= x -> (forall n, Z.of_nat w <= n -> Z.testbit x n = false) -> 0 <= x < p2 w.
Proof. intros H0 H. rewrite <- (md_bits w x H0 H). apply md_range. Qed.

Lemma b01 v : 0 <= v < p2 1 -> v = 0 \/ v = 1.
Proof. unfold p2. cbn. lia. Qed.

Lemma p2_0_zero v : 0 <= v < p2 0 -> v = 0.
Proof. unfold p2. cbn. lia. Qed.

Lemma land_range w a b : 0 <= a < p2 w -> 0 <= b < p2 w -> 0 <= Z.land a b < p2 w.
Proof.
  intros Ha Hb. apply range_bits; [apply Z.land_nonneg; lia|].
  intros n Hn. rewrite Z.land_spec, (bits_above a w Ha n Hn). reflexivity.
Qed.
Lemma lor_range w a b : 0 <= a < p2 w -> 0 <= b < p2 w -> 0 <= Z.lor a b < p2 w.
Proof.
  intros Ha Hb. apply range_bits; [apply Z.lor_nonneg; lia|].
  intros n Hn. rewrite Z.lor_spec, (bits_above a w Ha n Hn), (bits_above b w Hb n Hn). reflexivity.
Qed.
Lemma lxor_range w a b : 0 <= a < p2 w -> 0 <= b < p2 w -> 0 <= Z.lxor a b < p2 w.
Proof.
  intros Ha Hb. apply range_bits; [apply Z.lxor_nonneg; lia|].
  intros n Hn. rewrite Z.lxor_spec, (bits_above a w Ha n Hn), (bits_above b w Hb n Hn). reflexivity.
Qed.
Lemma shiftr_range w a n : 0 <= a < p2 w -> 0 <= n -> 0 <= Z.shiftr a n < p2 w.
Proof.
  intros Ha Hn. apply range_bits; [apply Z.shiftr_nonneg; lia|].
  intros m Hm. rewrite Z.shiftr_spec by lia. apply (bits_above a w Ha). lia.
Qed.

Lemma ones_p2 w : Z.ones (Z.of_nat w) = p2 w - 1.
Proof. unfold p2. rewrite Z.ones_equiv. lia. Qed.

Lemma md_lnot w v : 0 <= v < p2 w -> md w (Z.lnot v) = Z.ones (Z.of_nat w) - v.
Proof.
  intro H. rewrite ones_p2. unfold md. pose proof (p2_pos w).
  symmetry. apply (Z.mod_unique _ _ (-1)); [left; lia|]. unfold Z.lnot. lia.
Qed.

Lemma concat_range wa wb a b : 0 <= a < p2 wa -> 0 <= b < p2 wb -> 0 <= a * p2 wb + b < p2 (wa + wb).
Proof.
  intros Ha Hb. rewrite p2_add. pose proof (p2_pos wb). split; [nia|].
  assert (a * p2 wb + b < (a + 1) * p2 wb) by lia. assert (a + 1 <= p2 wa) by lia. nia.
Qed.

Lemma zrep_ones n : zrep n 1 1 = p2 n - 1.
Proof.
  induction n as [|n IH]; [reflexivity|]. change (zrep (S n) 1 1) with (zrep n 1 1 * p2 1 + 1).
  rewrite IH, (p2_S n). change (p2 1) with 2. ring.
Qed.

Lemma zrep_zero n la : zrep n la 0 = 0.
Proof. induction n as [|n IH]; cbn [zrep]; [reflexivity|]. rewrite IH. ring. Qed.

Lemma zrep_1 la x : zrep 1 la x = x.
Proof. cbn. ring. Qed.

Lemma zrep_range n la x : 0 <= x < p2 la -> 0 <= zrep n la x < p2 (n * la).
Proof.
  intro H. induction n as [|n IH]; cbn [zrep].
  - unfold p2. cbn. lia.
  - replace (S n * la)%nat with (n * la + la)%nat by lia. apply concat_range; assumption.
Qed.

(** Le bit de signe d'un vecteur de [m] bits, [m >= 1]. *)
Lemma sign_bit m v : (1 <= m)%nat -> 0 <= v < p2 m ->
  md 1 (Z.shiftr v (Z.of_nat (m - 1))) = if Z.ltb (2 * v) (p2 m) then 0 else 1.
Proof.
  intros Hm Hv. assert (E: p2 m = 2 * p2 (m - 1)) by (rewrite <- p2_S; f_equal; lia).
  pose proof (p2_pos (m - 1)) as P.
  rewrite Z.shiftr_div_pow2 by lia. fold (p2 (m - 1)).
  destruct (Z.ltb_spec (2 * v) (p2 m)).
  - rewrite Z.div_small by lia. reflexivity.
  - rewrite <- (Z.div_unique_pos v (p2 (m - 1)) 1 (v - p2 (m - 1))) by lia. reflexivity.
Qed.

(** * Valeur d'un nœud : bornes *)

Definition rng (E: string -> Z) (r: sv) : Prop := 0 <= evs E r < p2 (svw r).

Ltac b2z_cases := change (p2 1) with 2; match goal with |- context [Z.b2z ?b] => destruct b end; cbn [Z.b2z]; lia.

Ltac wt_split H :=
  repeat match type of H with
         | andb _ _ = true => apply andb_true_iff in H; destruct H as [H ?]
         end.

Ltac wt_facts :=
  repeat match goal with
         | H: andb _ _ = true |- _ => apply andb_true_iff in H; destruct H
         | H: Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
         | H: Nat.ltb _ _ = true |- _ => apply Nat.ltb_lt in H
         | H: Nat.leb _ _ = true |- _ => apply Nat.leb_le in H
         | H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
         | H: Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H
         | H: Z.leb _ _ = true |- _ => apply Z.leb_le in H
         | H: big _ = true |- _ => unfold big in H; apply Z.ltb_lt in H
         end.

Lemma updv_range W w y z x : (1 <= w)%nat -> 0 <= y < p2 W -> 0 <= x < p2 w -> 0 <= z ->
  z * Z.of_nat w + Z.of_nat w <= Z.of_nat W -> 0 <= sv_updv w y z x < p2 W.
Proof.
  intros Hw Hy Hx Hz Hb. unfold sv_updv. assert (0 <= z * Z.of_nat w) by lia.
  apply range_bits.
  - apply Z.lor_nonneg. split.
    + apply Z.ldiff_nonneg. left. lia.
    + apply Z.shiftl_nonneg. lia.
  - intros n Hn. rewrite Z.lor_spec, Z.ldiff_spec, (bits_above y W Hy n Hn). cbn [andb orb].
    rewrite Z.shiftl_spec by lia. apply (bits_above x w Hx). lia.
Qed.

Ltac rw_w := repeat match goal with H: svw ?r = ?w, R: context [p2 (svw ?r)] |- _ => rewrite H in R end.
Ltac getr Hop r := let H := fresh "R" in pose proof (Hop r ltac:(cbn [opnds In]; tauto)) as H; unfold rng in H.

Ltac unf_sv := unfold sv_add, sv_sub, sv_neg, sv_sll, sv_sra, sv_slice, sv_zext, sv_sext, sv_index, sv_mul, sv_udiv,
  sv_squot, sv_srem, sv_notb, sv_andb, sv_orb, sv_inv, sv_and, sv_or, sv_xor, sv_srl, sv_concat, sv_umod in *;
  rewrite ?tz_md, ?pw2_p2 in *.

Theorem evs_node_range E n : wt_node n = true -> (forall r, In r (opnds n) -> rng E r) -> rng E n.
Proof.
  intros Hwt Hop. unfold rng.
  destruct n as [x w|w z|a|a b|a b|w a|w a|w a b|w a b|a b|a b|a b|w a b|a b|w a b|w2 a b|w lo a|w a|w1 w2 a
                |w a x|w y z x|w sz y z|w sz y z x|c a b|a b|a b|w a b|w a b|w a b|a b|w a b|w a b];
    cbn [wt_node] in Hwt; try discriminate Hwt; wt_facts; cbn [evs svw]; unf_sv; try apply md_range;
    try (destruct (Z.eqb (evs E b) 0); apply md_range).
  - getr Hop a. rw_w. destruct (b01 _ R) as [E0|E0]; rewrite E0; unfold p2; cbn; lia.
  - getr Hop a. getr Hop b. rw_w.
    destruct (b01 _ R) as [E0|E0], (b01 _ R0) as [E1|E1]; rewrite E0, E1; unfold p2; cbn; lia.
  - getr Hop a. getr Hop b. rw_w.
    destruct (b01 _ R) as [E0|E0], (b01 _ R0) as [E1|E1]; rewrite E0, E1; unfold p2; cbn; lia.
  - getr Hop a. rewrite ones_p2. rw_w. lia.
  - getr Hop a. getr Hop b. rw_w. apply land_range; assumption.
  - getr Hop a. getr Hop b. rw_w. apply lor_range; assumption.
  - getr Hop a. getr Hop b. rw_w. apply lxor_range; assumption.
  - getr Hop a. getr Hop b. apply shiftr_range; [assumption|lia].
  - getr Hop a. getr Hop b. rw_w. apply concat_range; assumption.
  - (* VUpdV *) getr Hop y. getr Hop z. getr Hop x. rw_w. apply updv_range; try assumption; try lia.
    assert (evs E z + 1 <= 2 ^ Z.of_nat (svw z)) by (unfold p2 in R0; lia). nia.
  - (* VUpdC *) getr Hop y. getr Hop z. getr Hop x.
    match goal with H: svw x = w |- _ => rewrite H in R1 end.
    apply updv_range; try assumption; try lia.
    assert (evs E z + 1 <= 2 ^ Z.of_nat (svw z)) by (unfold p2 in R0; lia).
    match goal with H: svw y = (S sz * w)%nat |- _ => rewrite H end. rewrite Nat2Z.inj_mul. nia.
  - (* VMux *) getr Hop a. getr Hop b. match goal with H: svw a = svw b |- _ => rewrite H in * end.
    destruct (Z.eqb (evs E c) 0); assumption.
  - b2z_cases.
  - b2z_cases.
  - b2z_cases.
  - (* VUmod *) getr Hop a. getr Hop b. destruct (Z.eq_dec (evs E b) 0) as [Z0|Z0].
    + rewrite Z0, Zmod_0_r. pose proof (p2_pos (svw a)). lia.
    + pose proof (Z.mod_pos_bound (evs E a) (evs E b) ltac:(lia)).
      pose proof (Z.mod_le (evs E a) (evs E b) ltac:(lia) ltac:(lia)). lia.
Qed.

(** * Le texte attendu d'un nœud vaut le nœud *)

Definition lkE (E: string -> Z) : sv -> option (nat * Z) := fun r => Some (svw r, evs E r).

Ltac dec_cmp := repeat match goal with
  | |- context [Nat.leb ?x ?y] => let H := fresh in
      first [assert (H: Nat.leb x y = true) by (apply Nat.leb_le; lia)
            |assert (H: Nat.leb x y = false) by (apply Nat.leb_gt; lia)]; rewrite H; clear H
  | |- context [Nat.ltb ?x ?y] => let H := fresh in
      first [assert (H: Nat.ltb x y = true) by (apply Nat.ltb_lt; lia)
            |assert (H: Nat.ltb x y = false) by (apply Nat.ltb_ge; lia)]; rewrite H; clear H
  | |- context [Nat.eqb ?x ?y] => let H := fresh in
      first [assert (H: Nat.eqb x y = true) by (apply Nat.eqb_eq; lia)
            |assert (H: Nat.eqb x y = false) by (apply Nat.eqb_neq; lia)]; rewrite H; clear H
  | |- context [Z.leb ?x ?y] => let H := fresh in
      first [assert (H: Z.leb x y = true) by (apply Z.leb_le; lia)
            |assert (H: Z.leb x y = false) by (apply Z.leb_gt; lia)]; rewrite H; clear H
  | |- context [Z.ltb ?x ?y] => let H := fresh in
      first [assert (H: Z.ltb x y = true) by (apply Z.ltb_lt; lia)
            |assert (H: Z.ltb x y = false) by (apply Z.ltb_ge; lia)]; rewrite H; clear H
  end; cbn [andb orb negb].

Ltac ev_go := unfold asg_val; cbn [gw gs ev lkE notdec andb orb negb]; dec_cmp; cbn [gw gs ev lkE notdec andb orb negb].
Ltac ext_go := repeat match goal with |- context [ext ?v ?lv ?W false] => rewrite (ext_u v lv W) by (first [apply md_range | lia | (unfold p2; cbn; lia)]) end.

Lemma md_0 w : md w 0 = 0.
Proof. unfold md. apply Z.mod_0_l. pose proof (p2_pos w). lia. Qed.

Lemma upd_bits W w y x s : 0 <= y < p2 W -> 0 <= x < p2 w -> 0 <= s -> s + Z.of_nat w <= Z.of_nat W ->
  md W (Z.lor (md W (Z.land y (md W (Z.lnot (md W (Z.shiftl (p2 w - 1) s)))))) (md W (Z.shiftl x s)))
  = Z.lor (Z.ldiff y (Z.shiftl (Z.ones (Z.of_nat w)) s)) (Z.shiftl x s).
Proof.
  intros Hy Hx Hs Hb. rewrite <- ones_p2. unfold md at 1 2 3 4 5. unfold p2 at 1 2 3 4 5.
  apply Z.bits_inj'. intros n Hn.
  repeat (rewrite ?Z.testbit_mod_pow2, ?Z.lor_spec, ?Z.land_spec, ?Z.ldiff_spec, ?Z.lnot_spec, ?Z.shiftl_spec by lia).
  destruct (Z.ltb_spec n (Z.of_nat W)); cbn [andb orb negb].
  - reflexivity.
  - rewrite (bits_above y W Hy n ltac:(lia)). rewrite (bits_above x w Hx (n - s) ltac:(lia)). reflexivity.
Qed.

Theorem expect_sound E n p : wt_node n = true -> expect n = Some p -> (1 <= svw n)%nat ->
  (forall r, In r (opnds n) -> rng E r) -> asg_val (lkE E) (svw n) p = Some (evs E n).
Proof.
  intros Hwt Hp Hn Hop.
  destruct n as [x w|w z|a|a b|a b|w a|w a|w a b|w a b|a b|a b|a b|w a b|a b|w a b|w2 a b|w lo a|w a|w1 w2 a
                |w a x|w y z x|w sz y z|w sz y z x|c a b|a b|a b|w a b|w a b|w a b|a b|w a b|w a b];
    cbn [wt_node] in Hwt; try discriminate Hwt; wt_facts; cbn [expect] in Hp; cbn [svw] in Hn |- *;
    cbn [evs]; unf_sv; try discriminate Hp.
  - injection Hp as <-. getr Hop a. rw_w. destruct (b01 _ R) as [E0|E0];
      ev_go; rewrite Hwt, E0; reflexivity.
  - injection Hp as <-. getr Hop a. getr Hop b. rw_w.
    destruct (b01 _ R) as [E0|E0], (b01 _ R0) as [E1|E1]; ev_go;
      match goal with H1: svw a = 1%nat, H2: svw b = 1%nat |- _ => rewrite H1, H2 end; rewrite E0, E1; reflexivity.
  - injection Hp as <-. getr Hop a. getr Hop b. rw_w.
    destruct (b01 _ R) as [E0|E0], (b01 _ R0) as [E1|E1]; ev_go;
      match goal with H1: svw a = 1%nat, H2: svw b = 1%nat |- _ => rewrite H1, H2 end; rewrite E0, E1; reflexivity.
  - injection Hp as <-. getr Hop a. subst w. ev_go. rewrite Nat.max_id. ext_go.
    f_equal. rewrite md_lnot by assumption. rewrite md_small; [reflexivity|]. rewrite ones_p2. lia.
  - injection Hp as <-. getr Hop a. subst w. ev_go. rewrite Nat.max_id. ext_go. rewrite md_md. reflexivity.
  - injection Hp as <-. getr Hop a. getr Hop b. subst w.
    ev_go. match goal with H: svw b = svw a |- _ => rewrite H in * end. rewrite !Nat.max_id. ext_go. rewrite md_md. reflexivity.
  - injection Hp as <-. getr Hop a. getr Hop b. subst w.
    ev_go. match goal with H: svw b = svw a |- _ => rewrite H in * end. rewrite !Nat.max_id. ext_go. rewrite md_md. reflexivity.
  - injection Hp as <-. getr Hop a. getr Hop b. ev_go. rewrite Hwt in *. rewrite !Nat.max_id. ext_go. f_equal. rewrite md_md, md_small; [reflexivity|apply land_range; assumption].
  - injection Hp as <-. getr Hop a. getr Hop b. ev_go. rewrite Hwt in *. rewrite !Nat.max_id. ext_go. f_equal. rewrite md_md, md_small; [reflexivity|apply lor_range; assumption].
  - injection Hp as <-. getr Hop a. getr Hop b. ev_go. rewrite Hwt in *. rewrite !Nat.max_id. ext_go. f_equal. rewrite md_md, md_small; [reflexivity|apply lxor_range; assumption].
  - injection Hp as <-. getr Hop a. getr Hop b. subst w.
    ev_go. rewrite !Nat.max_id. ext_go. rewrite md_md. reflexivity.
  - injection Hp as <-. getr Hop a. getr Hop b.
    ev_go. rewrite !Nat.max_id. ext_go. f_equal. rewrite md_md, md_small; [reflexivity|apply shiftr_range; [assumption|lia]].
  - injection Hp as <-. getr Hop a. getr Hop b. subst w.
    ev_go. rewrite !Nat.max_id. ext_go. rewrite (ext_s (evs E a) (svw a)) by assumption.
    rewrite md_md. reflexivity.
  - getr Hop a. getr Hop b. subst w2.
    destruct (Nat.eqb_spec (svw a) 0) as [Z1|Z1]; destruct (Nat.eqb_spec (svw b) 0) as [Z2|Z2]; try discriminate Hp;
      injection Hp as <-.
    + rewrite Z1 in R. pose proof (p2_0_zero _ R) as E0. ev_go. rewrite Z1, E0. cbn [Nat.add].
      rewrite Nat.mul_1_l, Nat.max_id. ext_go. rewrite zrep_1. ext_go. f_equal. rewrite md_small by lia. ring.
    + rewrite Z2 in R0. pose proof (p2_0_zero _ R0) as E0. ev_go. rewrite Z2, E0, Nat.add_0_r.
      rewrite Nat.mul_1_l, Nat.max_id. ext_go. rewrite zrep_1. ext_go. f_equal. rewrite md_small by lia.
      change (p2 0) with 1. ring.
    + ev_go. rewrite Nat.mul_1_l, Nat.max_id. ext_go. rewrite zrep_1. ext_go.
      pose proof (concat_range _ _ _ _ R R0). ext_go. rewrite md_small by assumption. reflexivity.
  - injection Hp as <-. getr Hop a.
    ev_go. replace (lo + w - 1 - lo + 1)%nat with w by lia. rewrite Nat.max_id. ext_go. rewrite md_md. reflexivity.
  - getr Hop a. destruct (Nat.leb_spec w (svw a)) as [L1|L1]; injection Hp as <-.
    + ev_go. replace (w - 1 - 0 + 1)%nat with w by lia. rewrite Nat.max_id. ext_go. rewrite Z.shiftr_0_r, md_md.
      reflexivity.
    + ev_go. rewrite Nat.mul_1_l. replace (w - svw a + svw a)%nat with w by lia. rewrite Nat.max_id.
      ext_go. rewrite zrep_1. ext_go. f_equal. unfold md at 2. rewrite Z.mod_0_l by (pose proof (p2_pos (w - svw a)); lia).
      rewrite Z.mul_0_l, Z.add_0_l. pose proof (p2_mono (svw a) w ltac:(lia)).
      rewrite (ext_u (evs E a) w w) by lia. reflexivity.
  - getr Hop a. subst w1. destruct (Nat.leb_spec w2 (svw a)) as [L1|L1]; injection Hp as <-.
    + ev_go. replace (w2 - 1 - 0 + 1)%nat with w2 by lia. rewrite Nat.max_id. ext_go. rewrite Z.shiftr_0_r, md_md.
      f_equal. rewrite signed_sgn. unfold sgn. destruct (Z.ltb (2 * evs E a) (p2 (svw a))); [reflexivity|].
      unfold md. replace (p2 (svw a)) with (p2 (svw a - w2) * p2 w2) by (rewrite <- p2_add; f_equal; lia).
      replace (evs E a - p2 (svw a - w2) * p2 w2) with (evs E a + (- p2 (svw a - w2)) * p2 w2) by ring.
      rewrite Z.mod_add by (pose proof (p2_pos w2); lia). reflexivity.
    + ev_go. replace (svw a - 1 - (svw a - 1) + 1)%nat with 1%nat by lia. rewrite !Nat.mul_1_l, !Nat.mul_1_r.
      replace (w2 - svw a + svw a)%nat with w2 by lia. rewrite Nat.max_id. rewrite !zrep_1. ext_go.
      rewrite (sign_bit (svw a) (evs E a)) by (try assumption; lia).
      pose proof (p2_pos (w2 - svw a)). pose proof (p2_pos (svw a)).
      assert (EP: p2 w2 = p2 (w2 - svw a) * p2 (svw a)) by (rewrite <- p2_add; f_equal; lia).
      rewrite signed_sgn. unfold sgn. destruct (Z.ltb_spec (2 * evs E a) (p2 (svw a))).
      * rewrite zrep_zero. ext_go. pose proof (p2_mono (svw a) w2 ltac:(lia)).
        try rewrite (ext_u (0 * p2 (svw a) + evs E a) w2 w2) by lia. rewrite Z.mul_0_l, Z.add_0_l. reflexivity.
      * rewrite zrep_ones. ext_go.
        try rewrite (ext_u ((p2 (w2 - svw a) - 1) * p2 (svw a) + evs E a) w2 w2) by nia.
        f_equal. unfold md.
        replace ((p2 (w2 - svw a) - 1) * p2 (svw a) + evs E a) with ((evs E a - p2 (svw a)) + 1 * p2 w2) by (rewrite EP; ring).
        rewrite Z.mod_add by lia. reflexivity.
  - injection Hp as <-. getr Hop a. getr Hop x. unfold mulw. ev_go. ext_go.
    pose proof (p2_mono 32 (Nat.max (svw x) 32) ltac:(lia)) as P32. change (p2 32) with 4294967296 in P32.
    assert (Hx1: evs E x + 1 <= 2 ^ Z.of_nat (svw x)) by (unfold p2 in R0; lia).
    assert (HB: evs E x * Z.of_nat w + Z.of_nat w <= Z.of_nat (svw a)) by nia.
    assert (HB0: 0 <= evs E x * Z.of_nat w) by nia.
    rewrite (md_small 32 (Z.of_nat w)) by (change (p2 32) with 4294967296; lia).
    rewrite (md_small (Nat.max (svw x) 32) (evs E x * Z.of_nat w)) by nia.
    dec_cmp. rewrite ?Nat.max_id. ext_go. rewrite md_md. reflexivity.
  - injection Hp as <-. getr Hop y. getr Hop z. getr Hop x. unfold updx, mulw. ev_go.
    match goal with H: svw x = w |- _ => rewrite H in * end.
    rewrite ?Nat.mul_1_l, ?Nat.mul_1_r. try replace (svw y - w + w)%nat with (svw y) by lia. rewrite ?Nat.max_id.
    pose proof (p2_pos w). pose proof (p2_pos (svw y - w)). pose proof (p2_mono w (svw y) ltac:(lia)).
    change (md 1 1) with 1. rewrite ?zrep_1. ext_go. rewrite zrep_ones, md_0. ext_go.
    rewrite ?Z.mul_0_l, ?Z.add_0_l. ext_go.
    pose proof (p2_mono 32 (Nat.max (svw z) 32) ltac:(lia)) as P32. change (p2 32) with 4294967296 in P32.
    assert (Hx1: evs E z + 1 <= 2 ^ Z.of_nat (svw z)) by (unfold p2 in R0; lia).
    assert (HB: evs E z * Z.of_nat w + Z.of_nat w <= Z.of_nat (svw y)) by nia.
    assert (HB0: 0 <= evs E z * Z.of_nat w) by nia.
    rewrite (md_small 32 (Z.of_nat w)) by (change (p2 32) with 4294967296; lia).
    rewrite (md_small (Nat.max (svw z) 32) (evs E z * Z.of_nat w)) by nia.
    rewrite md_md. f_equal. apply upd_bits; (assumption || lia).
  - injection Hp as <-. getr Hop y. getr Hop z. unfold mulw. ev_go. ext_go.
    pose proof (p2_mono 32 (Nat.max (svw z) 32) ltac:(lia)) as P32. change (p2 32) with 4294967296 in P32.
    assert (Hx1: evs E z + 1 <= 2 ^ Z.of_nat (svw z)) by (unfold p2 in R0; lia).
    assert (HA: Z.of_nat (svw y) = Z.of_nat (S sz) * Z.of_nat w)
      by (rewrite <- Nat2Z.inj_mul; f_equal; assumption).
    assert (HB: evs E z * Z.of_nat w + Z.of_nat w <= Z.of_nat (svw y)) by nia.
    assert (HB0: 0 <= evs E z * Z.of_nat w) by nia.
    rewrite (md_small 32 (Z.of_nat w)) by (change (p2 32) with 4294967296; lia).
    rewrite (md_small (Nat.max (svw z) 32) (evs E z * Z.of_nat w)) by nia.
    dec_cmp. rewrite ?Nat.max_id. ext_go. rewrite md_md. rewrite Z.min_l by lia. reflexivity.
  - injection Hp as <-. getr Hop y. getr Hop z. getr Hop x. unfold updx, mulw. ev_go.
    match goal with H: svw x = w |- _ => rewrite H in * end.
    rewrite ?Nat.mul_1_l, ?Nat.mul_1_r. try replace (svw y - w + w)%nat with (svw y) by lia. rewrite ?Nat.max_id.
    pose proof (p2_pos w). pose proof (p2_pos (svw y - w)). pose proof (p2_mono w (svw y) ltac:(lia)).
    change (md 1 1) with 1. rewrite ?zrep_1. ext_go. rewrite zrep_ones, md_0. ext_go.
    rewrite ?Z.mul_0_l, ?Z.add_0_l. ext_go.
    pose proof (p2_mono 32 (Nat.max (svw z) 32) ltac:(lia)) as P32. change (p2 32) with 4294967296 in P32.
    assert (Hx1: evs E z + 1 <= 2 ^ Z.of_nat (svw z)) by (unfold p2 in R0; lia).
    assert (HA: Z.of_nat (svw y) = Z.of_nat (S sz) * Z.of_nat w)
      by (rewrite <- Nat2Z.inj_mul; f_equal; assumption).
    assert (HB: evs E z * Z.of_nat w + Z.of_nat w <= Z.of_nat (svw y)) by nia.
    assert (HB0: 0 <= evs E z * Z.of_nat w) by nia.
    rewrite (md_small 32 (Z.of_nat w)) by (change (p2 32) with 4294967296; lia).
    rewrite (md_small (Nat.max (svw z) 32) (evs E z * Z.of_nat w)) by nia.
    rewrite Z.min_l by lia. rewrite md_md. f_equal. apply upd_bits; (assumption || lia).
  - injection Hp as <-. getr Hop c. getr Hop a. getr Hop b.
    ev_go. match goal with H: svw a = svw b |- _ => rewrite <- H in * end. rewrite !Nat.max_id. ext_go. destruct (Z.eqb (evs E c) 0); ext_go; rewrite md_small by assumption; reflexivity.
  - getr Hop a. getr Hop b. destruct (Nat.eqb_spec (svw a) 0) as [Z1|Z1]; injection Hp as <-.
    + rewrite Z1 in R. rewrite <- Hwt, Z1 in R0. rewrite (p2_0_zero _ R), (p2_0_zero _ R0). reflexivity.
    + ev_go. rewrite <- Hwt in *. rewrite !Nat.max_id. ext_go. unfold b2. destruct (evs E a =? evs E b); ext_go; reflexivity.
  - injection Hp as <-. getr Hop a. getr Hop b. ev_go. rewrite <- Hwt in *. rewrite !Nat.max_id. ext_go. unfold b2, sv_lt. destruct (evs E a <? evs E b); ext_go; reflexivity.
  - injection Hp as <-. getr Hop a. getr Hop b. subst w.
    ev_go. match goal with H: svw b = svw a |- _ => rewrite H in * end. rewrite !Nat.max_id. ext_go. rewrite !(ext_s _ (svw a)) by assumption.
    unfold b2, sv_slt. rewrite <- (signed_sgn (svw a) (evs E a)), <- (signed_sgn (svw a) (evs E b)).
    destruct (sv_signed (svw a) (evs E a) <? sv_signed (svw a) (evs E b)); ext_go; reflexivity.
Qed.

Print Assumptions expect_sound.

(** * Transfert : un texte qui a la forme attendue, à des feuilles reliées près, a la même valeur *)

Definition uop_eqb (a b: uop) : bool :=
  match a, b with UNot, UNot | UNeg, UNeg | ULNot, ULNot => true | _, _ => false end.
Definition bop_eqb (a b: bop) : bool :=
  match a, b with
  | BAdd, BAdd | BSub, BSub | BMul, BMul | BAnd, BAnd | BOr, BOr | BXor, BXor | BShl, BShl | BShr, BShr
  | BAshr, BAshr | BEq, BEq | BLt, BLt | BLAnd, BLAnd | BLOr, BLOr => true
  | _, _ => false
  end.
Lemma uop_eqb_eq a b : uop_eqb a b = true -> a = b. Proof. destruct a, b; cbn; congruence. Qed.
Lemma bop_eqb_eq a b : bop_eqb a b = true -> a = b. Proof. destruct a, b; cbn; congruence. Qed.

Fixpoint gmatch {A B} (R: A -> B -> bool) (e: gexpr A) (p: gexpr B) : bool :=
  match e, p with
  | GId a, GId b => R a b
  | GDec n, GDec m => Z.eqb n m
  | GSized w v, GSized w' v' => Nat.eqb w w' && Z.eqb v v'
  | GUn o a, GUn o' a' => uop_eqb o o' && gmatch R a a'
  | GBin o a b, GBin o' a' b' => bop_eqb o o' && gmatch R a a' && gmatch R b b'
  | GCond c a b, GCond c' a' b' => gmatch R c c' && gmatch R a a' && gmatch R b b'
  | GCat a b, GCat a' b' => gmatch R a a' && gmatch R b b'
  | GRep n a, GRep n' a' => Nat.eqb n n' && gmatch R a a'
  | GSel a hi lo, GSel b hi' lo' => R a b && Nat.eqb hi hi' && Nat.eqb lo lo'
  | GPart a x k, GPart b y k' => R a b && gmatch R x y && Nat.eqb k k'
  | GSigned a, GSigned b => gmatch R a b
  | _, _ => false
  end.

Lemma gmatch_notdec {A B} (R: A -> B -> bool) (e: gexpr A) (p: gexpr B) : gmatch R e p = true -> notdec e = notdec p.
Proof. destruct e, p; cbn [gmatch notdec]; try discriminate; reflexivity. Qed.

Lemma nth_error_split {T} (l: list T) : forall k x, nth_error l k = Some x -> l = firstn k l ++ x :: skipn (S k) l.
Proof.
  induction l as [|y l IH]; intros k x H; [destruct k; discriminate|].
  destruct k as [|k]; cbn in H |- *; [injection H as ->; reflexivity|]. f_equal. apply IH. exact H.
Qed.

Section Transfer.
  Context {A B: Type} (lka: A -> option (nat * Z)) (lkb: B -> option (nat * Z)) (R: A -> B -> bool).
  Hypothesis HR : forall a b, R a b = true -> lka a = lkb b.

  Ltac tr_go :=
    repeat match goal with
           | H: lka ?a = lkb ?b |- context [lka ?a] => rewrite H
           | H: gw lka ?x = gw lkb ?y |- context [gw lka ?x] => rewrite H
           | H: gs ?x = gs ?y |- context [gs ?x] => rewrite H
           | H: notdec ?x = notdec ?y |- context [notdec ?x] => rewrite H
           | H: forall W s, ev lka ?x W s = ev lkb ?y W s |- context [ev lka ?x ?W' ?s'] => rewrite (H W' s')
           | |- context [match gw lkb ?y with _ => _ end] => destruct (gw lkb y)
           | |- context [match lkb ?y with _ => _ end] => destruct (lkb y) as [[? ?]|]
           end; try reflexivity.

  Lemma gmatch_sound : forall e p, gmatch R e p = true ->
    gw lka e = gw lkb p /\ gs e = gs p /\ (forall W s, ev lka e W s = ev lkb p W s).
  Proof.
    induction e as [a|n|w v|o e IH|o e1 IH1 e2 IH2|c IHc a IHa b IHb|a IHa b IHb|n a IHa|a hi lo|a b IHb k|e IH];
      intros p Hm; destruct p; cbn [gmatch] in Hm; try discriminate Hm;
      repeat match goal with
             | H: andb _ _ = true |- _ => apply andb_true_iff in H; destruct H
             | H: uop_eqb _ _ = true |- _ => apply uop_eqb_eq in H; subst
             | H: bop_eqb _ _ = true |- _ => apply bop_eqb_eq in H; subst
             | H: Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
             | H: Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst
             | H: R _ _ = true |- _ => apply HR in H
             | IH: forall p, gmatch R ?e p = true -> _, H: gmatch R ?e ?q = true |- _ =>
               destruct (IH q H) as (? & ? & ?); pose proof (gmatch_notdec R _ _ H); clear H
             end;
      (split; [|split]; [cbn [gw]; tr_go|cbn [gs]; tr_go|intros W s; cbn [ev]; tr_go]).
  Qed.
End Transfer.

(** * Les valeurs du programme de fils *)

Definition dflt : nat * sv := (0%nat, VLit 0 0).

(** Une référence d'opérande au nœud [k] : un fil antérieur de même largeur, une entrée libre dont la table de genres
    donne la largeur, ou un littéral dans les bornes. *)
Definition ref_chk (kd: string -> option Kind) (ws: list (nat * sv)) (k: nat) (r: sv) : bool :=
  match r with
  | VVar x w =>
    match unwn x with
    | Some j => Nat.ltb j k && Nat.eqb w (fst (nth j ws dflt))
    | None => match kd x with Some kk => Nat.eqb (kw kk) w | None => false end
    end
  | VLit w z => Z.leb 0 z && Z.ltb z (p2 w)
  | _ => false
  end.

Fixpoint ws_ok_go (kd: string -> option Kind) (ws: list (nat * sv)) (k: nat) (l: list (nat * sv)) : bool :=
  match l with
  | nil => true
  | (w, n) :: r =>
    Nat.eqb w (svw n) && wt_node n && forallb (ref_chk kd ws k) (opnds n) && ws_ok_go kd ws (S k) r
  end.
Definition ws_ok (kd: string -> option Kind) (ws: list (nat * sv)) : bool := ws_ok_go kd ws 0 ws.

Lemma ws_ok_go_nth kd ws : forall l k0, ws_ok_go kd ws k0 l = true -> forall k w n, nth_error l k = Some (w, n) ->
  w = svw n /\ wt_node n = true /\ forall r, In r (opnds n) -> ref_chk kd ws (k0 + k) r = true.
Proof.
  induction l as [|[w0 n0] l IH]; intros k0 H k w n Hk; [destruct k; discriminate|].
  cbn [ws_ok_go] in H. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H H2].
  apply andb_true_iff in H as [H1 H1'].
  destruct k as [|k]; cbn [nth_error] in Hk.
  - injection Hk as <- <-. apply Nat.eqb_eq in H1. split; [exact H1|]. split; [exact H1'|].
    intros r Hr. rewrite forallb_forall in H2. rewrite Nat.add_0_r. apply H2. exact Hr.
  - destruct (IH (S k0) H3 k w n Hk) as (A1 & A2 & A3). split; [exact A1|]. split; [exact A2|].
    intros r Hr. replace (k0 + S k)%nat with (S k0 + k)%nat by lia. apply A3. exact Hr.
Qed.

Lemma ws_ok_nth kd ws : ws_ok kd ws = true -> forall k w n, nth_error ws k = Some (w, n) ->
  w = svw n /\ wt_node n = true /\ forall r, In r (opnds n) -> ref_chk kd ws k r = true.
Proof. intros H k w n Hk. exact (ws_ok_go_nth kd ws ws 0 H k w n Hk). Qed.

Lemma wt_opnds n : wt_node n = true -> opnds n <> nil.
Proof. destruct n; cbn; try discriminate; intros _ H; discriminate H. Qed.

Lemma evs_ops E1 E2 n : wt_node n = true -> (forall r, In r (opnds n) -> evs E1 r = evs E2 r) -> evs E1 n = evs E2 n.
Proof.
  intros Hw H. destruct n; cbn [wt_node] in Hw; try discriminate Hw; cbn [evs];
    repeat match goal with
           | |- context [evs E1 ?r] => rewrite (H r) by (cbn [opnds In]; tauto)
           end; reflexivity.
Qed.

Lemma ref_ok_of kd ws k r : ref_chk kd ws k r = true -> ref_ok k r.
Proof.
  destruct r; cbn [ref_chk ref_ok]; try discriminate; [|intros; exact I].
  destruct (unwn x) as [j|]; [|intros; exact I]. intro H. apply andb_true_iff in H as [H _]. apply Nat.ltb_lt. exact H.
Qed.

Lemma evprog_split env pre w n post :
  exists more, evprog env (pre ++ (w, n) :: post) = evprog env pre ++ evs (env_total env (evprog env pre)) n :: more.
Proof.
  rewrite evprog_app. cbn [fold_left snd].
  destruct (fold_prefix env post (evprog env pre ++ [evs (env_total env (evprog env pre)) n])) as [more E].
  rewrite E. exists more. rewrite <- app_assoc. reflexivity.
Qed.

Section Vals.
  Variables (kd: string -> option Kind) (rho: forall k, string -> type k) (env: string -> Z).
  Hypothesis Henv : forall x k0, kd x = Some k0 -> env x = encK k0 (rho k0 x).
  Variable ws : list (nat * sv).
  Hypothesis Hws : ws_ok kd ws = true.

  Definition vals := evprog env ws.
  Definition EE := env_total env vals.

  Lemma ref_rng k r : ref_chk kd ws k r = true -> (k <= length ws)%nat ->
    (forall j w n, (j < k)%nat -> nth_error ws j = Some (w, n) -> 0 <= nth j vals 0 < p2 w) -> rng EE r.
  Proof.
    intros Hc Hk IH. unfold rng. destruct r;
      cbn [ref_chk] in Hc; try discriminate Hc.
    - cbn [evs svw]. unfold EE, env_total. destruct (unwn x) as [j|] eqn:Ex.
      + apply andb_true_iff in Hc as [H1 H2]. apply Nat.ltb_lt in H1. apply Nat.eqb_eq in H2.
        destruct (nth_error ws j) as [[w0 n0]|] eqn:Ej; [|apply nth_error_None in Ej; lia].
        rewrite (nth_error_nth ws j dflt Ej) in H2. cbn [fst] in H2. subst w0. exact (IH j w n0 H1 Ej).
      + destruct (kd x) as [kk|] eqn:Ek; [|discriminate]. apply Nat.eqb_eq in Hc. subst w.
        rewrite (Henv x kk Ek). pose proof (encK_range kk (rho kk x)) as Hr. unfold p2. exact Hr.
    - apply andb_true_iff in Hc as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. cbn [evs svw]. lia.
  Qed.

  Theorem ws_vals : forall k, (k <= length ws)%nat -> forall j w n, (j < k)%nat -> nth_error ws j = Some (w, n) ->
    nth j vals 0 = evs EE n /\ 0 <= nth j vals 0 < p2 w.
  Proof.
    induction k as [|k IH]; intros Hk j w n Hj Hn; [lia|].
    destruct (Nat.lt_ge_cases j k) as [Hlt|Hge]; [apply IH; [lia|exact Hlt|exact Hn]|].
    assert (Ej: j = k) by lia. subst j.
    destruct (ws_ok_nth kd ws Hws k w n Hn) as (Wn & Wt & Rf).
    assert (Hsplit: ws = firstn k ws ++ (w, n) :: skipn (S k) ws).
    { exact (nth_error_split ws k (w, n) Hn). }
    assert (Hlen: length (firstn k ws) = k) by (apply firstn_length_le; lia).
    destruct (evprog_split env (firstn k ws) w n (skipn (S k) ws)) as [more Hm].
    rewrite <- Hsplit in Hm.
    assert (Hv: nth k vals 0 = evs (env_total env (evprog env (firstn k ws))) n).
    { unfold vals. rewrite Hm. rewrite app_nth2 by (rewrite evprog_length; lia).
      rewrite evprog_length, Hlen, Nat.sub_diag. reflexivity. }
    assert (Hst: evs (env_total env (evprog env (firstn k ws))) n = evs EE n).
    { apply evs_ops; [exact Wt|]. intros r Hr. unfold EE, vals. rewrite Hm. symmetry.
      apply (ref_stable env r k); [apply (ref_ok_of kd ws k r (Rf r Hr))|rewrite evprog_length; exact Hlen]. }
    rewrite Hst in Hv. split; [exact Hv|]. rewrite Hv. rewrite Wn.
    apply evs_node_range; [exact Wt|]. intros r Hr. apply (ref_rng k r (Rf r Hr)); [lia|].
    intros j0 w0 n0 Hj0 Hn0. exact (proj2 (IH ltac:(lia) j0 w0 n0 Hj0 Hn0)).
  Qed.

  Lemma vals_all j w n : nth_error ws j = Some (w, n) -> nth j vals 0 = evs EE n /\ 0 <= nth j vals 0 < p2 w.
  Proof. intro Hn. apply (ws_vals (length ws) (le_n _)); [|exact Hn]. apply nth_error_Some. rewrite Hn. discriminate. Qed.

  Lemma ref_final r : ref_chk kd ws (length ws) r = true -> rng EE r.
  Proof.
    intro Hc. apply (ref_rng (length ws) r Hc (le_n _)). intros j w n _ Hn. exact (proj2 (vals_all j w n Hn)).
  Qed.

  Lemma ref_at k r : ref_chk kd ws k r = true -> (k < length ws)%nat -> rng EE r.
  Proof.
    intros Hc Hk. apply (ref_rng k r Hc ltac:(lia)). intros j w n _ Hn. exact (proj2 (vals_all j w n Hn)).
  Qed.
End Vals.

(** * Le validateur *)

Fixpoint slk (x: string) (l: list (string * sv)) : option sv :=
  match l with nil => None | (y, r) :: l' => if String.eqb x y then Some r else slk x l' end.

Definition ref_eqb (r1 r2: sv) : bool :=
  match r1, r2 with
  | VVar x w, VVar y v => String.eqb x y && Nat.eqb w v
  | VLit w z, VLit v y => Nat.eqb w v && Z.eqb z y
  | _, _ => false
  end.

Lemma ref_eqb_eq r1 r2 : ref_eqb r1 r2 = true -> r1 = r2.
Proof.
  destruct r1, r2; cbn [ref_eqb]; try discriminate; intro H; apply andb_true_iff in H as [H1 H2].
  - apply String.eqb_eq in H1. apply Nat.eqb_eq in H2. subst. reflexivity.
  - apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2. subst. reflexivity.
Qed.

(** Un nom du texte désigne une référence d'opérande. *)
Definition Rm (mp: list (string * sv)) (x: string) (r: sv) : bool :=
  match slk x mp with Some r' => ref_eqb r' r | None => false end.

Definition is_cutn (n: sv) : bool :=
  match n with VMul _ _ _ | VUdiv _ _ _ | VSquot _ _ _ | VUmod _ _ | VSrem _ _ _ => true | _ => false end.
Definition cut_opn (n: sv) : string :=
  match n with VMul _ _ _ => "mul" | VUdiv _ _ _ | VSquot _ _ _ => "div" | VUmod _ _ | VSrem _ _ _ => "rem" | _ => "" end.
Definition cut_nm (n: sv) (k: nat) : string := "cut" ++ nstr k ++ "_" ++ cut_opn n.

(** Les noms d'entrée proposés : [cut<k>_<op>] pour la valeur d'un opérateur M coupé, [sanit x] pour une entrée libre.  Ce
    ne sont que des propositions : une entrée n'est reliée à une référence que si sa largeur concorde, et un nom qui
    désignerait deux références n'en désigne qu'une (la première), ce qui fait échouer la validation de l'autre. *)
Definition free_bind (r: sv) : list (string * sv) :=
  match r with VVar x _ => match unwn x with None => [(sanit x, r)] | Some _ => nil end | _ => nil end.
Fixpoint binds_go (k: nat) (l: list (nat * sv)) : list (string * sv) :=
  match l with
  | nil => nil
  | (w, n) :: r =>
    (if is_cutn n then [(cut_nm n k, VVar (wn k) w)] else flat_map free_bind (opnds n)) ++ binds_go (S k) r
  end.
Definition binds (ws: list (nat * sv)) (rs: list sv) : list (string * sv) := binds_go 0 ws ++ flat_map free_bind rs.

Definition tnum (s: string) : option nat :=
  match s with
  | String c r => if Ascii.eqb c "t"%char then match digits_val 10 r with Some v => Some (Z.to_nat v) | None => None end
                  else None
  | EmptyString => None
  end.

Definition const_ref (wd: nat) (e: expr) : option sv :=
  match e with
  | GSized wl v => if Nat.eqb wl wd && Z.leb 0 v && Z.ltb v (p2 wd) then Some (VLit wd v) else None
  | _ => None
  end.

Definition node_ref (ws: list (nat * sv)) (mp: list (string * sv)) (wd k: nat) (e: expr) : option sv :=
  match nth_error ws k with
  | Some (w, n) =>
    if Nat.eqb wd w
       && (if is_cutn n then match e with GId c => Rm mp c (VVar (wn k) w) | _ => false end
           else match expect n with Some p => gmatch (Rm mp) e p | None => false end)
    then Some (VVar (wn k) w) else None
  | None => None
  end.

Definition wire_ref (ws: list (nat * sv)) (mp: list (string * sv)) (wd: nat) (nm: string) (e: expr) : option sv :=
  match match tnum nm with Some k => node_ref ws mp wd k e | None => None end with
  | Some r => Some r
  | None => const_ref wd e
  end.

Fixpoint vports (kd: string -> option Kind) (ws: list (nat * sv)) (bd: list (string * sv))
  (ps: list (bool * nat * string)) (decl outs: list (string * nat)) (mp: list (string * sv))
  : option (list (string * nat) * list (string * nat) * list (string * sv)) :=
  match ps with
  | nil => Some (decl, outs, mp)
  | (isin, w, nm) :: r =>
    if Nat.eqb w 0 || is_some (nlk nm decl) || is_some (nlk nm outs) then None
    else if isin then
      let mp' := match slk nm bd with
                 | Some rr => if Nat.eqb (svw rr) w && ref_chk kd ws (length ws) rr then (nm, rr) :: mp else mp
                 | None => mp
                 end in
      vports kd ws bd r ((nm, w) :: decl) outs mp'
    else vports kd ws bd r decl ((nm, w) :: outs) mp
  end.

Fixpoint vwires (ws: list (nat * sv)) (its: list item) (decl outs: list (string * nat)) (mp: list (string * sv))
  : option (list item * list (string * sv)) :=
  match its with
  | IWire wd nm e :: r =>
    if Nat.eqb wd 0 || is_some (nlk nm decl) || is_some (nlk nm outs) then None
    else match wire_ref ws mp wd nm e with
         | Some rr => vwires ws r ((nm, wd) :: decl) outs ((nm, rr) :: mp)
         | None => None
         end
  | _ => Some (its, mp)
  end.

Fixpoint vassigns (mp: list (string * sv)) (exp: list (string * nat * sv)) (its: list item) : bool :=
  match exp, its with
  | nil, nil => true
  | (nm, w, r) :: exp', IAssign nm' e :: its' =>
    String.eqb nm nm' && (match e with GId x => Rm mp x r | _ => false end) && Nat.eqb (svw r) w
    && vassigns mp exp' its'
  | _, _ => false
  end.

(** Les sorties attendues : nom, largeur et référence, sauf largeur nulle (aucun port). *)
Fixpoint expl (os: list (string * nat)) (rs: list sv) : list (string * nat * sv) :=
  match os, rs with
  | (nm, w) :: os', r :: rs' => if Nat.eqb w 0 then expl os' rs' else (nm, w, r) :: expl os' rs'
  | _, _ => nil
  end.

Fixpoint peqb (a b: list (string * nat)) : bool :=
  match a, b with
  | nil, nil => true
  | (x, v) :: a', (y, u) :: b' => String.eqb x y && Nat.eqb v u && peqb a' b'
  | _, _ => false
  end.

Lemma peqb_eq a : forall b, peqb a b = true -> a = b.
Proof.
  induction a as [|[x v] a IH]; intros [|[y u] b] H; cbn [peqb] in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply String.eqb_eq in H1. apply Nat.eqb_eq in H2. subst. f_equal. apply IH. exact H3.
Qed.

Definition ename (t: string * nat * sv) : string := fst (fst t).
Definition ewidth (t: string * nat * sv) : nat := snd (fst t).
Definition eref (t: string * nat * sv) : sv := snd t.

Definition validate (kd: string -> option Kind) (os: list (string * nat)) (rs: list sv) (ws: list (nat * sv)) (m: smod)
  : bool :=
  ws_ok kd ws && forallb (ref_chk kd ws (length ws)) rs && Nat.eqb (length os) (length rs) &&
  match vports kd ws (binds ws rs) (m_ports m) nil nil nil with
  | Some (decl, outs, mp) =>
    let exp := expl os rs in
    peqb (rev outs) (map (fun t => (ename t, ewidth t)) exp) &&
    match vwires ws (m_items m) decl outs mp with
    | Some (rest, mp') => vassigns mp' exp rest
    | None => false
    end
  | None => false
  end.

(** Valeurs des entrées : la valeur de la référence proposée pour le nom (0 sinon). *)
Definition iota (bd: list (string * sv)) (E: string -> Z) : string -> Z :=
  fun nm => match slk nm bd with Some r => evs E r | None => 0 end.

(** * Correction du validateur *)

Lemma nlk_none_notin x (l: list (string * nat)) : nlk x l = None -> ~ In x (map fst l).
Proof.
  induction l as [|[y w] l IH]; cbn [nlk map In]; [tauto|].
  destruct (String.eqb_spec x y) as [->|Hne]; [discriminate|]. intros H [E|E]; [cbn [fst] in E; congruence|exact (IH H E)].
Qed.

Lemma nlk_in x w (l: list (string * nat)) : NoDup (map fst l) -> In (x, w) l -> nlk x l = Some w.
Proof.
  induction l as [|[y v] l IH]; cbn [nlk map In]; [tauto|]. intros Hnd [E|E].
  - injection E as -> ->. rewrite String.eqb_refl. reflexivity.
  - inversion Hnd as [|? ? Hni Hnd']; subst. destruct (String.eqb_spec x y) as [->|Hne].
    + exfalso. apply Hni. apply (in_map fst _ _ E).
    + exact (IH Hnd' E).
Qed.

Lemma expl_spec os : forall rs, length os = length rs ->
  Forall2 (fun (o: string * nat) r => snd o <> 0%nat -> In (fst o, snd o, r) (expl os rs)) os rs.
Proof.
  induction os as [|[nm w] os IH]; intros [|r rs] Hl; cbn [length] in Hl; try discriminate; [constructor|].
  constructor.
  - cbn [fst snd expl]. intro Hw. destruct (Nat.eqb_spec w 0) as [E|E]; [contradiction|]. left. reflexivity.
  - specialize (IH rs ltac:(lia)). revert IH. apply Forall2_impl. intros o r0 H Hw.
    cbn [expl]. destruct (Nat.eqb w 0); [exact (H Hw)|right; exact (H Hw)].
Qed.

Section Walk.
  Variables (kd: string -> option Kind) (rho: forall k, string -> type k) (env: string -> Z).
  Hypothesis Henv : forall x k0, kd x = Some k0 -> env x = encK k0 (rho k0 x).
  Variable ws : list (nat * sv).
  Hypothesis Hws : ws_ok kd ws = true.
  Local Notation E := (EE env ws).

  Definition INV (ev0: venv) (decl: list (string * nat)) (mp: list (string * sv)) : Prop :=
    (forall x, nlk x decl = option_map fst (vlk x ev0)) /\
    (forall x r, slk x mp = Some r -> vlk x ev0 = Some (svw r, evs E r) /\ rng E r).

  Lemma is_some_decl ev0 decl mp nm : INV ev0 decl mp -> is_some (nlk nm decl) = is_some (vlk nm ev0).
  Proof. intros [I1 _]. rewrite I1. destruct (vlk nm ev0); reflexivity. Qed.

  Lemma fresh_none ev0 decl mp nm : INV ev0 decl mp -> is_some (nlk nm decl) = false -> vlk nm ev0 = None.
  Proof. intros Hi H. rewrite (is_some_decl ev0 decl mp nm Hi) in H. destruct (vlk nm ev0); [discriminate|reflexivity]. Qed.

  Lemma INV_add ev0 decl mp nm w v : INV ev0 decl mp -> vlk nm ev0 = None ->
    INV ((nm, (w, v)) :: ev0) ((nm, w) :: decl) mp.
  Proof.
    intros [I1 I2] Hf. split.
    - intro x. cbn [nlk vlk]. destruct (String.eqb x nm); [reflexivity|apply I1].
    - intros x r Hs. cbn [vlk]. destruct (String.eqb_spec x nm) as [->|Hne].
      + destruct (I2 nm r Hs) as [Hv _]. rewrite Hf in Hv. discriminate.
      + apply I2. exact Hs.
  Qed.

  Lemma INV_add_map ev0 decl mp nm r : INV ev0 decl mp -> vlk nm ev0 = None -> rng E r ->
    INV ((nm, (svw r, evs E r)) :: ev0) ((nm, svw r) :: decl) ((nm, r) :: mp).
  Proof.
    intros [I1 I2] Hf Hr. split.
    - intro x. cbn [nlk vlk]. destruct (String.eqb x nm); [reflexivity|apply I1].
    - intros x r' Hs. cbn [slk vlk] in Hs |- *. destruct (String.eqb_spec x nm) as [->|Hne].
      + injection Hs as <-. split; [reflexivity|exact Hr].
      + apply I2. exact Hs.
  Qed.

  Lemma Rm_lk ev0 decl mp x r : INV ev0 decl mp -> Rm mp x r = true -> vlk x ev0 = Some (svw r, evs E r) /\ rng E r.
  Proof.
    intros [_ I2] H. unfold Rm in H. destruct (slk x mp) as [r'|] eqn:Es; [|discriminate].
    apply ref_eqb_eq in H. subst r'. exact (I2 x r Es).
  Qed.

  Lemma asg_id ev0 x r w : vlk x ev0 = Some (svw r, evs E r) -> rng E r -> svw r = w ->
    asg_val (fun y => vlk y ev0) w (GId x) = Some (evs E r).
  Proof.
    intros Hv Hr Hw. unfold asg_val. cbn [gw ev gs]. rewrite Hv. subst w. rewrite Nat.max_id.
    rewrite ext_u by (try exact Hr; lia). rewrite md_small by exact Hr. reflexivity.
  Qed.

  Lemma evs_wire k w : evs E (VVar (wn k) w) = nth k (vals env ws) 0.
  Proof. cbn [evs]. unfold EE, env_total. rewrite unwn_wn. reflexivity. Qed.

  Lemma node_ref_sound mp ev0 decl wd k e rr : INV ev0 decl mp -> (wd <> 0)%nat ->
    node_ref ws mp wd k e = Some rr -> svw rr = wd /\ rng E rr /\ asg_val (fun x => vlk x ev0) wd e = Some (evs E rr).
  Proof.
    intros Hi Hwd H. unfold node_ref in H. destruct (nth_error ws k) as [[w n]|] eqn:Ek; [|discriminate].
    destruct (Nat.eqb wd w && _) eqn:Ec; [|discriminate]. injection H as <-.
    apply andb_true_iff in Ec as [Ew Ec]. apply Nat.eqb_eq in Ew. subst wd.
    destruct (ws_ok_nth kd ws Hws k w n Ek) as (Wn & Wt & Rf).
    destruct (vals_all kd rho env Henv ws Hws k w n Ek) as [Vk Rk].
    assert (Hrr: rng E (VVar (wn k) w)) by (unfold rng; rewrite evs_wire; exact Rk).
    split; [reflexivity|]. split; [exact Hrr|]. rewrite evs_wire, Vk.
    destruct (is_cutn n).
    - destruct e; try discriminate Ec. destruct (Rm_lk ev0 decl mp a _ Hi Ec) as [Hv Hr].
      rewrite (asg_id ev0 a (VVar (wn k) w) w Hv Hr eq_refl). rewrite evs_wire, Vk. reflexivity.
    - destruct (expect n) as [p|] eqn:Hp; [|discriminate].
      assert (HR: forall x r, Rm mp x r = true -> vlk x ev0 = lkE E r).
      { intros x r Hx. destruct (Rm_lk ev0 decl mp x r Hi Hx) as [Hv _]. rewrite Hv. reflexivity. }
      destruct (gmatch_sound (fun x => vlk x ev0) (lkE E) (Rm mp) HR e p Ec) as (G1 & G2 & G3).
      assert (Ha: asg_val (fun x => vlk x ev0) w e = asg_val (lkE E) w p).
      { unfold asg_val. rewrite G1, G2. destruct (gw (lkE E) p); [rewrite G3; reflexivity|reflexivity]. }
      rewrite Ha, Wn. apply expect_sound; [exact Wt|exact Hp|lia|].
      intros r Hr. apply (ref_at kd rho env Henv ws Hws k r (Rf r Hr)). apply nth_error_Some. rewrite Ek. discriminate.
  Qed.

  Lemma const_ref_sound ev0 wd e rr : (wd <> 0)%nat -> const_ref wd e = Some rr ->
    svw rr = wd /\ rng E rr /\ asg_val (fun x => vlk x ev0) wd e = Some (evs E rr).
  Proof.
    intros Hwd H. destruct e; try discriminate H. cbn [const_ref] in H.
    destruct (Nat.eqb w wd && Z.leb 0 v && Z.ltb v (p2 wd)) eqn:Ec; [|discriminate]. injection H as <-.
    apply andb_true_iff in Ec as [Ec E3]. apply andb_true_iff in Ec as [E1 E2].
    apply Nat.eqb_eq in E1. apply Z.leb_le in E2. apply Z.ltb_lt in E3. subst w.
    split; [reflexivity|]. split; [unfold rng; cbn [evs svw]; lia|].
    unfold asg_val. cbn [gw ev gs evs]. destruct (Nat.eqb_spec wd 0) as [Z0|_]; [contradiction|].
    rewrite Nat.max_id. rewrite (md_small wd v) by lia. rewrite ext_u by lia. rewrite md_small by lia. reflexivity.
  Qed.

  Lemma wire_ref_sound mp ev0 decl wd nm e rr : INV ev0 decl mp -> (wd <> 0)%nat ->
    wire_ref ws mp wd nm e = Some rr -> svw rr = wd /\ rng E rr /\ asg_val (fun x => vlk x ev0) wd e = Some (evs E rr).
  Proof.
    intros Hi Hwd H. unfold wire_ref in H.
    destruct (match tnum nm with Some k => node_ref ws mp wd k e | None => None end) as [r|] eqn:Et.
    - injection H as <-. destruct (tnum nm) as [k|]; [|discriminate]. exact (node_ref_sound mp ev0 decl wd k e r Hi Hwd Et).
    - exact (const_ref_sound ev0 wd e rr Hwd H).
  Qed.

  Lemma vports_sound bd ps : forall decl outs mp decl' outs' mp' ev0,
    vports kd ws bd ps decl outs mp = Some (decl', outs', mp') -> INV ev0 decl mp -> NoDup (map fst outs) ->
    exists ev', run_ports ps (iota bd E) ev0 outs = Some (ev', outs') /\ INV ev' decl' mp' /\ NoDup (map fst outs').
  Proof.
    induction ps as [|[[isin w] nm] ps IH]; intros decl outs mp decl' outs' mp' ev0 Hv Hi Hnd; cbn [vports] in Hv.
    - injection Hv as <- <- <-. exists ev0. split; [reflexivity|]. split; assumption.
    - cbn [run_ports]. rewrite <- (is_some_decl ev0 decl mp nm Hi).
      destruct (Nat.eqb w 0 || is_some (nlk nm decl) || is_some (nlk nm outs)) eqn:Ef; [discriminate|].
      apply orb_false_iff in Ef as [Ef Eo]. apply orb_false_iff in Ef as [Ew Ed].
      assert (Hf: vlk nm ev0 = None) by exact (fresh_none ev0 decl mp nm Hi Ed).
      destruct isin.
      + destruct (slk nm bd) as [rr|] eqn:Eb.
        * destruct (Nat.eqb (svw rr) w && ref_chk kd ws (length ws) rr) eqn:Ec.
          -- apply andb_true_iff in Ec as [Ec Er]. apply Nat.eqb_eq in Ec.
             pose proof (ref_final kd rho env Henv ws Hws rr Er) as Hr.
             assert (Hio: md w (iota bd E nm) = evs E rr).
             { unfold iota. rewrite Eb. apply md_small. rewrite <- Ec. exact Hr. }
             rewrite Hio, <- Ec. rewrite <- Ec in Hv.
             apply (IH _ _ _ _ _ _ _ Hv); [apply INV_add_map; assumption|exact Hnd].
          -- apply (IH _ _ _ _ _ _ _ Hv); [apply INV_add; assumption|exact Hnd].
        * apply (IH _ _ _ _ _ _ _ Hv); [apply INV_add; assumption|exact Hnd].
      + apply (IH _ _ _ _ _ _ _ Hv); [exact Hi|]. cbn [map]. constructor; [|exact Hnd].
        apply nlk_none_notin. cbn [fst]. destruct (nlk nm outs); [discriminate Eo|reflexivity].
  Qed.

  Lemma vwires_sound its : forall decl outs mp rest mp' ev0 done,
    vwires ws its decl outs mp = Some (rest, mp') -> INV ev0 decl mp ->
    exists ev' decl', run_items its ev0 outs done = run_items rest ev' outs done /\ INV ev' decl' mp'.
  Proof.
    induction its as [|it its IH]; intros decl outs mp rest mp' ev0 done Hv Hi.
    - cbn in Hv. injection Hv as <- <-. exists ev0, decl. split; [reflexivity|exact Hi].
    - destruct it as [wd nm e|nm e].
      + cbn [vwires] in Hv. cbn [run_items]. rewrite <- (is_some_decl ev0 decl mp nm Hi).
        destruct (Nat.eqb wd 0 || is_some (nlk nm decl) || is_some (nlk nm outs)) eqn:Ef; [discriminate|].
        apply orb_false_iff in Ef as [Ef Eo]. apply orb_false_iff in Ef as [Ew Ed]. apply Nat.eqb_neq in Ew.
        assert (Hf: vlk nm ev0 = None) by exact (fresh_none ev0 decl mp nm Hi Ed).
        destruct (wire_ref ws mp wd nm e) as [rr|] eqn:Er; [|discriminate].
        destruct (wire_ref_sound mp ev0 decl wd nm e rr Hi Ew Er) as (Hw & Hr & Ha).
        rewrite Ha. rewrite <- Hw in Hv |- *.
        exact (IH _ _ _ _ _ _ done Hv (INV_add_map ev0 decl mp nm rr Hi Hf Hr)).
      + cbn [vwires] in Hv. injection Hv as <- <-. exists ev0, decl. split; [reflexivity|exact Hi].
  Qed.

  Lemma vassigns_sound mp ev0 decl outs : INV ev0 decl mp ->
    forall exp its done, vassigns mp exp its = true ->
    (forall t, In t exp -> nlk (ename t) outs = Some (ewidth t)) ->
    NoDup (map ename exp) ->
    (forall t, In t exp -> zlk (ename t) done = None) ->
    (forall o, In o outs -> is_some (zlk (fst o) done) = true \/ In (fst o) (map ename exp)) ->
    exists done', run_items its ev0 outs done = Some done' /\
      (forall t, In t exp -> zlk (ename t) done' = Some (evs E (eref t))) /\
      (forall x v, zlk x done = Some v -> zlk x done' = Some v).
  Proof.
    intro Hi. induction exp as [|[[nm w] r] exp IH]; intros its done Hv Hn Hnd Hz Hc.
    - destruct its; [|cbn in Hv; discriminate]. exists done. cbn [run_items].
      assert (Hall: forallb (fun p => is_some (zlk (fst p) done)) outs = true).
      { apply forallb_forall. intros o Ho. destruct (Hc o Ho) as [H|H]; [exact H|destruct H]. }
      rewrite Hall. split; [reflexivity|]. split; [intros t []|auto].
    - destruct its as [|[wd nm0 e0|nm' e] its']; cbn [vassigns] in Hv; try discriminate.
      apply andb_true_iff in Hv as [Hv H4]. apply andb_true_iff in Hv as [Hv H3]. apply andb_true_iff in Hv as [H1 H2].
      apply String.eqb_eq in H1. subst nm'. apply Nat.eqb_eq in H3.
      destruct e; try discriminate H2. destruct (Rm_lk ev0 decl mp a r Hi H2) as [Hlk Hr].
      pose proof (Hn (nm, w, r) (or_introl eq_refl)) as Hn0. pose proof (Hz (nm, w, r) (or_introl eq_refl)) as Hz0.
      cbn [ename ewidth eref fst snd] in Hn0, Hz0.
      cbn [run_items]. rewrite Hn0, Hz0. cbn [is_some].
      rewrite (asg_id ev0 a r w Hlk Hr H3).
      cbn [map] in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst. cbn [ename fst] in Hni.
      destruct (IH its' ((nm, evs E r) :: done) H4) as (done' & D1 & D2 & D3).
      + intros t Ht. apply Hn. right. exact Ht.
      + exact Hnd'.
      + intros t Ht. cbn [zlk]. destruct (String.eqb_spec (ename t) nm) as [Eq|Ne].
        * exfalso. apply Hni. rewrite <- Eq. apply in_map. exact Ht.
        * apply Hz. right. exact Ht.
      + intros o Ho. cbn [zlk]. destruct (String.eqb_spec (fst o) nm) as [Eq|Ne]; [left; reflexivity|].
        destruct (Hc o Ho) as [H|H]; [left; exact H|]. cbn [map In] in H. destruct H as [H|H]; [cbn in H; congruence|].
        right. exact H.
      + exists done'. split; [exact D1|]. split.
        * intros t [Ht|Ht]; [subst t|exact (D2 t Ht)]. apply D3. cbn [zlk ename fst eref snd]. rewrite String.eqb_refl.
          reflexivity.
        * intros x v Hx. apply D3. cbn [zlk]. destruct (String.eqb_spec x nm) as [->|Ne]; [|exact Hx].
          rewrite Hz0 in Hx. discriminate.
  Qed.

  Theorem validate_sound_ws os rs m : validate kd os rs ws m = true ->
    exists done, mod_eval m (iota (binds ws rs) E) = Some done /\
      Forall2 (fun (o: string * nat) r => snd o <> 0%nat -> zlk (fst o) done = Some (evs E r)) os rs.
  Proof.
  unfold validate. intro H.
  apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [_ H2].
  apply Nat.eqb_eq in H3.
  destruct (vports kd ws (binds ws rs) (m_ports m) nil nil nil) as [[[decl outs] mp]|] eqn:Ep; [|discriminate].
  apply andb_true_iff in H4 as [Hpe Hw].
  destruct (vwires ws (m_items m) decl outs mp) as [[rest mp']|] eqn:Ev; [|discriminate].
  assert (I0: INV nil nil nil) by (split; [intro x; reflexivity|intros x r Hs; discriminate]).
  destruct (vports_sound (binds ws rs) (m_ports m) nil nil nil decl outs mp nil Ep I0
              (NoDup_nil _)) as (ev1 & P1 & P2 & P3).
  destruct (vwires_sound (m_items m) decl outs mp rest mp' ev1 nil Ev P2)
    as (ev2 & decl2 & W1 & W2).
  apply peqb_eq in Hpe.
  set (exp := expl os rs) in *.
  assert (Hnd: NoDup (map ename exp)).
  { replace (map ename exp) with (map fst (map (fun t => (ename t, ewidth t)) exp))
      by (rewrite map_map; reflexivity).
    rewrite <- Hpe, map_rev. apply NoDup_rev. exact P3. }
  assert (Hin: forall t, In t exp -> In (ename t, ewidth t) outs).
  { intros t Ht. apply in_rev. rewrite Hpe. apply (in_map (fun t => (ename t, ewidth t)) _ _ Ht). }
  destruct (vassigns_sound mp' ev2 decl2 outs W2 exp rest nil Hw
              ltac:(intros t Ht; apply nlk_in; [exact P3|exact (Hin t Ht)])
              Hnd ltac:(intros; reflexivity)
              ltac:(intros o Ho; right; apply in_rev in Ho; rewrite Hpe in Ho;
                    apply in_map_iff in Ho as (t & <- & Ht); cbn [fst]; apply in_map; exact Ht))
    as (done & D1 & D2 & _).
  exists done. split.
  - unfold mod_eval. rewrite P1. rewrite W1. exact D1.
  - pose proof (expl_spec os rs H3) as F. revert F. apply Forall2_impl. intros o r Hor Hw0.
    exact (D2 (fst o, snd o, r) (Hor Hw0)).
  Qed.
End Walk.

(** Le théorème de ce palier : un module relu qui passe la validation, évalué selon la spécification de FidSVText.v, porte
    sur chaque sortie de largeur non nulle la valeur de sa référence dans le programme de fils. *)
Theorem validate_sound kd rho env (Henv: forall x k0, kd x = Some k0 -> env x = encK k0 (rho k0 x))
  os rs ws m : validate kd os rs ws m = true ->
  exists done, mod_eval m (iota (binds ws rs) (EE env ws)) = Some done /\
    Forall2 (fun (o: string * nat) r => snd o <> 0%nat -> zlk (fst o) done = Some (evs (EE env ws) r)) os rs.
Proof.
  intro H. assert (Hws: ws_ok kd ws = true).
  { unfold validate in H. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
    apply andb_true_iff in H as [H _]. exact H. }
  exact (validate_sound_ws kd rho env Henv ws Hws os rs m H).
Qed.

Print Assumptions validate_sound.
