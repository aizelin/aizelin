Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** envoi : [q] = adresse de la file (mot compteur puis [cap] mots), [v] = message ; renvoie 1 si le
    message est enfilé, 0 si la file est pleine. *)
Definition send := func! (q, cap, v) ~> ret {
  c = load4(q);
  if c < cap {
    store4(q + $4 + $4 * c, v);
    store4(q, c + $1);
    ret = $1
  } else {
    ret = $0
  }
}.


Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.

Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import KCost.
From Stdlib Require Import Zmod.Bits.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte}.
  Context {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Definition queue (q : word) (used free : list word) : mem -> Prop :=
    sep (scalar32 q (bits.of_Z 32 (Z.of_nat (length used))))
        (sep (array scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 4)) used)
             (array scalar32 (bits.of_Z 32 4)
                    (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length used)))) free)).

  Lemma queue_push q used v rest :
    Lift1Prop.iff1 (queue q (used ++ [v]) rest)
      (sep (scalar32 q (bits.of_Z 32 (Z.of_nat (length used + 1))))
           (sep (array scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 4)) used)
                (sep (scalar32 (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length used)))) v)
                     (array scalar32 (bits.of_Z 32 4)
                            (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length used + 1)))) rest)))).
  Proof.
    unfold queue. rewrite List.length_app. cbn [length].
    rewrite (array_append scalar32 (bits.of_Z 32 4) used [v]).
    rewrite array_cons, array_nil.
    assert (Ea: (q + 4 + Zmod.of_Z (2 ^ 32) (Zmod.unsigned (4 : word) * Z.of_nat (length used)))%Zmod = (q + Zmod.of_Z (2 ^ 32) (4 + 4 * Z.of_nat (length used)))%Zmod)
      by (change (Zmod.unsigned (4 : word)) with 4; ring).
    rewrite Ea. cancel.
  Qed.

  Local Ltac pfx X k :=
    lazymatch X with
    | k => constr:(@nil leakage_event)
    | ?a :: ?r => let p := pfx r k in constr:(a :: p)
    | ?l ++ ?r => let p := pfx r k in constr:(l ++ p)
    end.
  Local Ltac close_trace :=
    eexists; split; [lazymatch goal with
    | |- ?X = ?kp ++ ?k => let p := pfx X k in unify kp p; cbn [app]; rewrite <-?List.app_assoc; cbn [app]; reflexivity
    end | solve_nb].

  Global Instance spec_of_send : spec_of "send" :=
    fnspec! "send" q cap v / (used free : list word) R ~> ret,
    { requires k t m :=
        m =* queue q used free * R /\
        cap = bits.of_Z 32 (Z.of_nat (length used + length free)) /\
        Z.of_nat (length used + length free) < 2 ^ 31;
      ensures K T M :=
        T = t /\ (exists k', K = k' ++ k /\ (nb k' <= 2)%nat) /\
        match free with
        | [] => ret = bits.of_Z 32 0 /\ M =* queue q used [] * R
        | _ :: rest => ret = bits.of_Z 32 1 /\ M =* queue q (used ++ [v]) rest * R
        end }.

  Lemma send_ok : program_logic_goal_for_function! send.
  Proof.
    repeat straightline.
    unfold queue in H. repeat straightline.
    rename v0 into c0w.
    destruct free as [|x rest].
    - hnf. eexists. eexists. split; [repeat straightline|].
      assert (Hc: Zmod.unsigned c0w <? Zmod.unsigned cap = false)
        by (subst c0w cap; cbn [length]; rewrite Nat.add_0_r; apply Z.ltb_irrefl).
      rewrite Hc. split; intros Hv.
      + exfalso. apply Hv. reflexivity.
      + repeat straightline.
        split; [close_trace|].
        split; [reflexivity|]. unfold queue. ecancel_assumption.
    - hnf. eexists. eexists. split; [repeat straightline|].
      assert (Hc: Zmod.unsigned c0w <? Zmod.unsigned cap = true).
      { subst c0w cap. rewrite !Zmod.unsigned_of_Z. cbn [length] in H1 |- *.
        rewrite !Z.mod_small by (try split; lia). apply Z.ltb_lt. lia. }
      rewrite Hc. split; intros Hv; [|exfalso; cbv in Hv; discriminate Hv].
      repeat straightline.
      assert (Haddr: a = Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length used)))).
      { subst a c0w. ring. }
      rewrite Haddr. seprewrite_in (array_cons scalar32 (bits.of_Z 32 4)) H.
      eapply store_four_of_sep; [ecancel_assumption|]. intros m1 Hm1.
      repeat straightline.
      split; [close_trace|].
      split; [reflexivity|].
      assert (Hv0: v0 = Zmod.of_Z (2 ^ 32) (Z.of_nat (length used + 1))) by (subst v0 c0w; rewrite Nat2Z.inj_add; ring).
      apply (proj2 (Proper_sep_iff1 _ _ (queue_push q used v rest) _ _ (RelationClasses.reflexivity R) m0)). rewrite <-Hv0.
      assert (Eb: (q + Zmod.of_Z (2 ^ 32) (4 + 4 * Z.of_nat (length used)) + 4)%Zmod = (q + Zmod.of_Z (2 ^ 32) (4 + 4 * Z.of_nat (length used + 1)))%Zmod)
        by (rewrite Nat2Z.inj_add; ring).
      rewrite Eb in H0. ecancel_assumption.
  Qed.
End WithParameters.
