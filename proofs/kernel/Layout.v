(** * J5.2 : disposition en mémoire et raffinement fonctionnel.

    La mémoire du noyau est vue comme une fonction [nat -> nat] (mots).  Disposition :
    - l'état local du processus [p] est au mot [p] (p < np) ;
    - l'endpoint [e] (e < ne) occupe [cap + 1] mots à partir de [qb e] : le mot [qb e] est le nombre
      de messages, les mots [qb e + 1 .. qb e + count] sont les messages, du plus ancien au plus récent
      (le retrait décale les messages vers le bas : pas d'arithmétique modulaire à prouver).
    [abs] est la fonction d'abstraction vers [AbsKernel.State].  Les opérations de la spécification
    sont réalisées par [impl], une fonction sur la mémoire ; [impl_refines] montre que [abs] commute
    avec les pas, pour toute action valide, et [impl_wf] que l'invariant de bonne formation est
    préservé.  Le code bedrock2 (J5.3) devra réaliser [impl] sur la mémoire réelle. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.
Local Open Scope bool_scope.
Require Import AbsKernel.

Section Layout.
  Variables (dom : nat -> nat) (ep_src ep_dst : nat -> nat) (cap np ne : nat) (qb : nat -> nat).

  Hypothesis Hqb_pt : forall e, e < ne -> np <= qb e.
  Hypothesis Hqb_dis : forall e1 e2, e1 < ne -> e2 < ne -> e1 <> e2 ->
    qb e1 + cap + 1 <= qb e2 \/ qb e2 + cap + 1 <= qb e1.

  Definition CMem := nat -> nat.

  Definition mk_list (f : nat -> nat) (n : nat) : list nat := map f (seq 0 n).

  Lemma mk_list_S_r f n : mk_list f (S n) = mk_list f n ++ [f n].
  Proof. unfold mk_list. rewrite seq_S, map_app. reflexivity. Qed.

  Lemma mk_list_S_l f n : mk_list f (S n) = f 0 :: mk_list (fun i => f (S i)) n.
  Proof. unfold mk_list. cbn [seq map]. rewrite <-seq_shift, map_map. reflexivity. Qed.

  Lemma mk_list_ext f g n : (forall i, i < n -> f i = g i) -> mk_list f n = mk_list g n.
  Proof.
    intros H. unfold mk_list. apply map_ext_in. intros i Hi. apply in_seq in Hi. apply H. lia.
  Qed.

  Definition abs (m : CMem) : @State nat :=
    mkState (fun p => m p) (fun e => mk_list (fun i => m (qb e + 1 + i)) (m (qb e))).

  (** Bonne formation : chaque file contient au plus [cap] messages. *)
  Definition Wf (m : CMem) : Prop := forall e, e < ne -> m (qb e) <= cap.

  (** Action valide : processus et endpoint dans les bornes. *)
  Definition Valid (a : @Action nat) : Prop :=
    match a with
    | Act p (Compute _) => p < np
    | Act p (Send e) => p < np /\ e < ne
    | Act p (Recv e) => p < np /\ e < ne
    end.

  Definition impl (m : CMem) (a : @Action nat) : CMem :=
    match a with
    | Act p (Compute f) => upd m p (f (m p))
    | Act p (Send e) =>
        if Nat.eqb (ep_src e) (dom p)
        then (if Nat.ltb (m (qb e)) cap
              then upd (upd m (qb e + 1 + m (qb e)) (m p)) (qb e) (m (qb e) + 1)
              else m)
        else m
    | Act p (Recv e) =>
        if Nat.eqb (ep_dst e) (dom p)
        then (if Nat.ltb 0 (m (qb e))
              then upd (upd (fun a => if (qb e + 1 <=? a) && (a <? qb e + m (qb e)) then m (a + 1) else m a)
                            p (m (qb e + 1)))
                       (qb e) (m (qb e) - 1)
              else m)
        else m
    end.

  (** Accord de l'état concret et de l'état abstrait, pour les processus et endpoints en bornes. *)
  Definition agree (m : CMem) (s : @State nat) : Prop :=
    (forall p, p < np -> m p = locals s p) /\ (forall e, e < ne -> mk_list (fun i => m (qb e + 1 + i)) (m (qb e)) = mbox s e).

  Lemma upd_same {A} (f : nat -> A) k v : upd f k v k = v.
  Proof. unfold upd. rewrite Nat.eqb_refl. reflexivity. Qed.

  Lemma upd_other {A} (f : nat -> A) k v k' : k' <> k -> upd f k v k' = f k'.
  Proof. intros H. unfold upd. destruct (Nat.eqb_spec k' k); [congruence | reflexivity]. Qed.

  Lemma agree_abs m : agree m (abs m).
  Proof. split; intros; reflexivity. Qed.

  Lemma impl_wf m a : Wf m -> Valid a -> Wf (impl m a).
  Proof.
    intros Hw Hv e He. destruct a as [p [f|x|x]]; cbn [impl].
    - rewrite upd_other; [apply Hw; exact He | pose proof (Hqb_pt e He); cbn in Hv; lia].
    - destruct Hv as [Hp Hx].
      destruct (Nat.eqb_spec (ep_src x) (dom p)); [|apply Hw; exact He].
      destruct (Nat.ltb_spec (m (qb x)) cap); [|apply Hw; exact He].
      destruct (Nat.eq_dec e x) as [->|Hne].
      + rewrite upd_same. lia.
      + rewrite upd_other, upd_other; [apply Hw; exact He | | ].
        * destruct (Hqb_dis e x He Hx Hne); pose proof (Hw x Hx); lia.
        * destruct (Hqb_dis e x He Hx Hne); pose proof (Hw x Hx); lia.
    - destruct Hv as [Hp Hx].
      destruct (Nat.eqb_spec (ep_dst x) (dom p)); [|apply Hw; exact He].
      destruct (Nat.ltb_spec 0 (m (qb x))); [|apply Hw; exact He].
      destruct (Nat.eq_dec e x) as [->|Hne].
      + rewrite upd_same. pose proof (Hw x Hx). lia.
      + rewrite upd_other.
        * rewrite upd_other.
          -- cbv beta. destruct (qb x + 1 <=? qb e) eqn:C1; destruct (qb e <? qb x + m (qb x)) eqn:C2;
               simpl; try (apply Hw; exact He).
             apply Nat.leb_le in C1. apply Nat.ltb_lt in C2.
             destruct (Hqb_dis e x He Hx Hne); pose proof (Hw x Hx); lia.
          -- pose proof (Hqb_pt e He). lia.
        * destruct (Hqb_dis e x He Hx Hne); pose proof (Hw x Hx); lia.
  Qed.

  Lemma length_mbox m x : length (mbox (abs m) x) = m (qb x).
  Proof. cbn [abs mbox]. unfold mk_list. rewrite length_map, length_seq. reflexivity. Qed.

  Lemma impl_refines m a :
    Wf m -> Valid a -> agree (impl m a) (step dom ep_src ep_dst cap (abs m) a).
  Proof.
    intros Hw Hv. destruct a as [p [f|x|x]].
    - (* Compute *)
      cbn [Valid] in Hv. cbn [impl step]. split.
      + intros q Hq. cbn [locals abs]. unfold upd. destruct (Nat.eqb_spec q p); reflexivity.
      + intros e He. cbn [mbox abs]. pose proof (Hqb_pt e He) as Hp.
        rewrite upd_other by lia. apply mk_list_ext. intros i Hi. rewrite upd_other by lia. reflexivity.
    - (* Send *)
      destruct Hv as [Hp Hx]. cbn [impl step].
      destruct (Nat.eqb (ep_src x) (dom p)); [|apply agree_abs].
      rewrite length_mbox.
      destruct (Nat.ltb (m (qb x)) cap) eqn:Hlt; [|apply agree_abs].
      apply Nat.ltb_lt in Hlt. pose proof (Hqb_pt x Hx) as Hpx.
      split.
      + intros q Hq. cbn [locals abs]. rewrite !upd_other by lia. reflexivity.
      + intros e He. cbn [mbox abs].
        destruct (Nat.eqb_spec e x) as [->|Hne].
        * repeat rewrite upd_same. rewrite (Nat.add_1_r (m (qb x))). rewrite mk_list_S_r. cbn [abs mbox locals].
          f_equal.
          -- apply mk_list_ext. intros i Hi. rewrite !upd_other by lia. reflexivity.
          -- rewrite upd_other by lia. rewrite upd_same. reflexivity.
        * pose proof (Hqb_pt e He) as Hpe. pose proof (Hw e He) as Hwe.
          destruct (Hqb_dis e x He Hx Hne) as [D|D];
            (rewrite !upd_other by lia; apply mk_list_ext; intros i Hi; rewrite !upd_other by lia; reflexivity).
    - (* Recv *)
      destruct Hv as [Hp Hx]. cbn [impl step].
      destruct (Nat.eqb (ep_dst x) (dom p)); [|apply agree_abs].
      pose proof (Hqb_pt x Hx) as Hpx. pose proof (Hw x Hx) as Hwx.
      assert (Hlist: mbox (abs m) x = mk_list (fun i => m (qb x + 1 + i)) (m (qb x)))
        by (cbn [abs mbox]; reflexivity).
      rewrite Hlist.
      remember (m (qb x)) as c eqn:Hc.
      destruct c as [|c'].
      + change (0 <? 0) with false. cbv iota. unfold mk_list. cbn [seq map]. apply agree_abs.
      + rewrite mk_list_S_l. change (0 <? S c') with true. cbv iota.
        set (SH := fun a => if (qb x + 1 <=? a) && (a <? qb x + S c') then m (a + 1) else m a).
        assert (Hsh_out: forall a, (a < qb x + 1 \/ qb x + S c' <= a) -> SH a = m a).
        { intros a Ha. subst SH. cbv beta.
          destruct (qb x + 1 <=? a) eqn:A1; destruct (a <? qb x + S c') eqn:A2; simpl; try reflexivity.
          apply Nat.leb_le in A1. apply Nat.ltb_lt in A2. lia. }
        assert (Hsh_in: forall a, qb x + 1 <= a -> a < qb x + S c' -> SH a = m (a + 1)).
        { intros a A1 A2. subst SH. cbv beta.
          assert (B1: (qb x + 1 <=? a) = true) by (apply Nat.leb_le; lia).
          assert (B2: (a <? qb x + S c') = true) by (apply Nat.ltb_lt; lia).
          rewrite B1, B2. reflexivity. }
        split.
        * intros q Hq. cbn [locals abs]. rewrite upd_other by lia.
          unfold upd. destruct (Nat.eqb_spec q p).
          -- subst q. rewrite Nat.add_0_r. reflexivity.
          -- rewrite Hsh_out by lia. reflexivity.
        * intros e He. cbn [mbox abs].
          destruct (Nat.eq_dec e x) as [->|Hne].
          -- rewrite upd_same. rewrite upd_same. rewrite Nat.sub_succ, Nat.sub_0_r.
             apply mk_list_ext. intros i Hi.
             rewrite upd_other by lia. rewrite upd_other by lia.
             rewrite Hsh_in by lia. f_equal. lia.
          -- pose proof (Hqb_pt e He) as Hpe. pose proof (Hw e He) as Hwe.
             assert (Hcnt: upd (upd SH p (m (qb x + 1))) (qb x) (S c' - 1) (qb e) = m (qb e)).
             { destruct (Hqb_dis e x He Hx Hne) as [D|D]; rewrite upd_other by lia; rewrite upd_other by lia; apply Hsh_out; lia. }
             rewrite Hcnt.
             rewrite (upd_other (fun e0 => mk_list (fun i => m (qb e0 + 1 + i)) (m (qb e0))) x _ e) by congruence.
             apply mk_list_ext. intros i Hi.
             destruct (Hqb_dis e x He Hx Hne) as [D|D]; rewrite upd_other by lia; rewrite upd_other by lia; apply Hsh_out; lia.
  Qed.
End Layout.
