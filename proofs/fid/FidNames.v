(** T3, étape 3 (§5.10), palier 4d : les noms de fils [t<n>] de l'imprimeur sont deux à deux distincts :
    [nstr] est injective sur [n < 10^20] (les numéros restent très en deçà). *)

From Coq Require Import String Ascii List Arith Lia.
Require Import fid.FidSym.
Local Open Scope string_scope.

Lemma app_last_inj (a b: string) (c d: ascii) :
  a ++ String c "" = b ++ String d "" -> a = b /\ c = d.
Proof.
  revert b. induction a as [|x a IH]; intros b H; destruct b as [|y b]; cbn in H.
  - injection H as H1. split; [reflexivity|exact H1].
  - injection H as H1 H2. destruct b; discriminate H2.
  - injection H as H1 H2. destruct a; discriminate H2.
  - injection H as H1 H2. destruct (IH _ H2) as [E1 E2]. subst. split; reflexivity.
Qed.

Lemma digit_inj a b : a < 10 -> b < 10 -> ascii_of_nat (48 + a) = ascii_of_nat (48 + b) -> a = b.
Proof.
  intros Ha Hb H. apply (f_equal nat_of_ascii) in H. rewrite !nat_ascii_embedding in H by lia. lia.
Qed.

Lemma nat_str_nonempty f n : 0 < f -> exists c s, nat_str f n = s ++ String c "" .
Proof.
  intro Hf. destruct f as [|f]; [lia|]. cbn [nat_str].
  destruct (Nat.ltb n 10).
  - exists (ascii_of_nat (48 + n mod 10)), "". reflexivity.
  - eexists _, _. reflexivity.
Qed.

Lemma len_app (a b: string) : String.length (a ++ b) = String.length a + String.length b.
Proof. induction a as [|x a IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma str_len_ge2 (s: string) (c d: ascii) (e: ascii) (t: string) :
  String c "" = (t ++ String e "") ++ String d "" -> False.
Proof.
  intro H. apply (f_equal String.length) in H. rewrite !len_app in H. cbn in H. lia.
Qed.

Lemma nat_str_inj f : forall n m, n < 10 ^ f -> m < 10 ^ f -> nat_str f n = nat_str f m -> n = m.
Proof.
  induction f as [|f IH]; intros n m Hn Hm H; cbn [Nat.pow] in Hn, Hm; [lia|].
  cbn [nat_str] in H.
  destruct (Nat.ltb n 10) eqn:En, (Nat.ltb m 10) eqn:Em.
  - apply Nat.ltb_lt in En, Em. injection H as H.
    pose proof (digit_inj _ _ (Nat.mod_upper_bound n 10 ltac:(lia)) (Nat.mod_upper_bound m 10 ltac:(lia)) H) as H0.
    rewrite !Nat.mod_small in H0 by assumption. exact H0.
  - apply Nat.ltb_lt in En. apply Nat.ltb_ge in Em.
    assert (Hf: 0 < f) by (destruct f; [cbn in Hm; lia|lia]).
    destruct (nat_str_nonempty f (m / 10) Hf) as (c2 & t & E). rewrite E in H.
    exfalso. exact (str_len_ge2 "" _ _ _ _ H).
  - apply Nat.ltb_ge in En. apply Nat.ltb_lt in Em.
    assert (Hf: 0 < f) by (destruct f; [cbn in Hn; lia|lia]).
    destruct (nat_str_nonempty f (n / 10) Hf) as (c2 & t & E). rewrite E in H.
    exfalso. exact (str_len_ge2 "" _ _ _ _ (eq_sym H)).
  - apply Nat.ltb_ge in En, Em.
    destruct (app_last_inj _ _ _ _ H) as [H1 H2].
    pose proof (digit_inj _ _ (Nat.mod_upper_bound n 10 ltac:(lia)) (Nat.mod_upper_bound m 10 ltac:(lia)) H2) as H2'.
    assert (Hq: n / 10 = m / 10).
    { apply IH; [|  | exact H1]; apply Nat.Div0.div_lt_upper_bound || (apply Nat.div_lt_upper_bound; lia); lia. }
    rewrite (Nat.div_mod_eq n 10), (Nat.div_mod_eq m 10). rewrite Hq, H2'. reflexivity.
Qed.

Theorem nstr_inj n m : n < 10 ^ 20 -> m < 10 ^ 20 -> nstr n = nstr m -> n = m.
Proof. exact (nat_str_inj 20 n m). Qed.

(** Les noms [t<n>] de [emit] sont donc distincts pour des [n] distincts. *)
Corollary twire_inj n m : n < 10 ^ 20 -> m < 10 ^ 20 -> "t" ++ nstr n = "t" ++ nstr m -> n = m.
Proof.
  intros Hn Hm H. injection H as H. apply nstr_inj; assumption.
Qed.
