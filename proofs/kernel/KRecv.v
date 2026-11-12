Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** réception : renvoie (1, message) si la file [q] n'est pas vide (le message de tête est retiré
    et les suivants sont décalés d'un cran), (0, 0) sinon. *)
Definition recv := func! (q) ~> (ok, msg) {
  ok = $0;
  msg = $0;
  c = load4(q);
  if c {
    msg = load4(q + $4);
    i = $0;
    while i + $1 < c {
      store4(q + $4 + $4 * i, load4(q + $8 + $4 * i));
      i = i + $1
    };
    store4(q, c - $1);
    ok = $1
  }
}.

Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require bedrock2.LeakageWeakestPreconditionProperties.
Require Import bedrock2.LeakageLoops bedrock2.LeakageProgramLogic.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
From Stdlib Require Import Zmod.Bits.
Require Import KSend KCost.
Require Import coqutil.Map.Properties.
Import coqutil.Map.Properties.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Global Instance spec_of_recv : spec_of "recv" :=
    fnspec! "recv" q / (used free : list word) R ~> ok msg,
    { requires k t m := m =* queue q used free * R /\ Z.of_nat (length used + length free) < 2 ^ 31;
      ensures K T M :=
        T = t /\ (exists k', K = k' ++ k /\ (nb k' <= 1 + length used)%nat) /\
        match used with
        | [] => ok = bits.of_Z 32 0 /\ msg = bits.of_Z 32 0 /\ M =* queue q [] free * R
        | x :: rest => ok = bits.of_Z 32 1 /\ msg = x /\
                       exists junk, M =* queue q rest (junk :: free) * R
        end }.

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

  Lemma cmp_inc (j n : nat) :
    Z.of_nat n + 1 < 2 ^ 31 -> (j <= n)%nat ->
    (Zmod.unsigned (Zmod.add (Zmod.of_Z (2 ^ 32) (Z.of_nat j)) (Zmod.of_Z (2 ^ 32) 1))
       <? Zmod.unsigned (Zmod.of_Z (2 ^ 32) (Z.of_nat (n + 1)))) = Nat.ltb j n.
  Proof.
    intros Hn Hj.
    rewrite Zmod.unsigned_add, !Zmod.unsigned_of_Z. rewrite Nat2Z.inj_add.
    rewrite (Z.mod_small (Z.of_nat j)) by lia.
    rewrite (Z.mod_small 1) by lia.
    rewrite (Z.mod_small (Z.of_nat j + 1)) by lia.
    rewrite (Z.mod_small (Z.of_nat n + Z.of_nat 1)) by lia.
    destruct (Nat.ltb_spec j n); [apply Z.ltb_lt|apply Z.ltb_ge]; lia.
  Qed.

  Lemma firstn_S_snoc {A} (j : nat) : forall (l : list A) e t,
    List.skipn j l = e :: t -> List.firstn (S j) l = List.firstn j l ++ [e].
  Proof.
    induction j as [|j IH]; intros l e t H.
    - cbn in H. subst l. reflexivity.
    - destruct l as [|a l']; [cbn in H; discriminate|].
      cbn [List.skipn] in H.
      change (List.firstn (S (S j)) (a :: l')) with (a :: List.firstn (S j) l').
      change (List.firstn (S j) (a :: l')) with (a :: List.firstn j l').
      rewrite (IH l' e t H). reflexivity.
  Qed.

  Lemma recv_ok : program_logic_goal_for_function! recv.
  Proof.
    repeat straightline.
    unfold queue in H. repeat straightline.
    destruct used as [|x rest].
    - hnf. eexists. eexists. split; [repeat straightline|].
      split; intros Hv.
      + exfalso. apply Hv. subst v. reflexivity.
      + repeat straightline.
        split; [close_trace|].
        split; [reflexivity|]. split; [reflexivity|].
        unfold queue. ecancel_assumption.
    - hnf. eexists. eexists. split; [repeat straightline|].
      assert (Hnz: Zmod.unsigned v <> 0).
      { subst v. cbn [length]. rewrite Zmod.unsigned_of_Z, Z.mod_small by (cbn [length] in H0; lia). lia. }
      split; intros Hv; [|exfalso; apply Hnz; exact Hv].
      seprewrite_in (array_cons scalar32 (bits.of_Z 32 4)) H.
      repeat straightline.
      refine ((LeakageLoops.tailrec
        (HList.polymorphic_list.cons _ HList.polymorphic_list.nil)
        ["q";"ok";"msg";"c";"i"])
        (fun (v:nat) (j:nat) k t m (q ok msg c i : word) => PrimitivePair.pair.mk (
          (m =* scalar32 q c * array scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 4)) (List.firstn j rest) *
                array scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat j))) (List.skipn j (x :: rest)) *
                array scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length rest + 1)))) free * R)%sep /\
          c = bits.of_Z 32 (Z.of_nat (length rest + 1)) /\ i = bits.of_Z 32 (Z.of_nat j) /\
          (j <= length rest)%nat /\ v = (length rest - j)%nat)
        (fun K T M (Q OK MSG C I : word) =>
          (exists k', K = k' ++ k /\ (nb k' <= v + 1)%nat) /\ T = t /\ Q = q /\ OK = ok /\ MSG = msg /\ C = c /\
          exists junk, (M =* scalar32 q c * array scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 4)) rest *
                array scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length rest)))) [junk] *
                array scalar32 (bits.of_Z 32 4) (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length rest + 1)))) free * R)%sep))
        lt _ (length rest) 0%nat _ _ _);
      cbn [HList.hlist.foralls HList.tuple.foralls HList.hlist.existss HList.tuple.existss
           HList.hlist.apply HList.tuple.apply HList.hlist List.repeat Datatypes.length
           HList.polymorphic_list.repeat HList.polymorphic_list.length
           PrimitivePair.pair._1 PrimitivePair.pair._2] in *.
      { cbv [LeakageLoops.enforce]; cbn.
        subst l l0 l1 l2 l3 l4.
        repeat (rewrite ?map.get_put_dec, ?map.get_remove_dec; cbn); split.
        { exact eq_refl. }
        { eapply map.map_ext; intros kk.
          repeat (rewrite ?map.get_put_dec, ?map.get_remove_dec, ?map.get_empty; cbn -[String.eqb]).
          repeat (destruct String.eqb; trivial). } }
      { eapply Wf_nat.lt_wf. }
      { cbn [PrimitivePair.pair._1 PrimitivePair.pair._2 List.firstn List.skipn].
        split; [|split; [|split; [|split]]].
        { seprewrite (array_nil scalar32 (bits.of_Z 32 4)).
          seprewrite (array_cons scalar32 (bits.of_Z 32 4)).
          assert (A0: Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat 0)) = Zmod.add q (bits.of_Z 32 4)) by reflexivity.
          rewrite A0. rewrite Nat.add_1_r. ecancel_assumption. }
        { subst v. rewrite Nat.add_1_r. reflexivity. }
        { reflexivity. }
        { apply Nat.le_0_l. }
        { lia. } }
      { intros v0 j k0 t0 m0 q' ok' msg' c' i'.
        repeat straightline.
        - (* corps de boucle *)
          unfold br in H2.
          pose proof (cmp_inc j (length rest) ltac:(change (2 ^ 31) with 2147483648 in *; lia) H4) as Hc.
          match type of H2 with context [ if ?e then _ else _ ] =>
            assert (Hif: e = Nat.ltb j (length rest)) by exact Hc; rewrite Hif in H2 end.
          assert (Hjlt: (j < length rest)%nat).
          { destruct (Nat.ltb_spec j (length rest)); [assumption|exfalso; apply H2; reflexivity]. }
          pose proof (List.length_skipn j (x :: rest)) as Hl.
          destruct (List.skipn j (x :: rest)) as [|e0 [|e1 tl]] eqn:Esk; cbn [length] in Hl; try (exfalso; lia).
          seprewrite_in (array_cons scalar32 (bits.of_Z 32 4)) H1.
          seprewrite_in (array_cons scalar32 (bits.of_Z 32 4)) H1.
          assert (Eb: (q' + Zmod.of_Z (2 ^ 32) (4 + 4 * Z.of_nat j) + 4)%Zmod = (q' + 8 + 4 * i')%Zmod)
            by (unfold i'; ring).
          assert (Ea: (q' + Zmod.of_Z (2 ^ 32) (4 + 4 * Z.of_nat j))%Zmod = (q' + 4 + 4 * i')%Zmod)
            by (unfold i'; ring).
          rewrite Eb in H1. rewrite Ea in H1.
          eexists. eexists. split; [repeat straightline|].
          eapply store_four_of_sep; [ecancel_assumption|]. intros m1 Hm1.
          repeat straightline.
          assert (Hsk1: List.skipn (S j) (x :: rest) = e1 :: tl).
          { replace (S j) with (1 + j)%nat by lia. rewrite <-List.skipn_skipn, Esk. reflexivity. }
          assert (Hsk2: List.skipn j rest = e1 :: tl) by exact Hsk1.
          assert (Hfn: List.firstn (S j) rest = List.firstn j rest ++ [e1]) by exact (firstn_S_snoc j rest e1 tl Hsk2).
          assert (Hlen_fn: length (List.firstn j rest) = j) by (rewrite List.length_firstn; lia).
          exists (S j), (length rest - S j)%nat.
          cbv [Markers.split Markers.right Markers.left Markers.unique].
          split.
          { split; [|split; [reflexivity|split; [|split; [lia|reflexivity]]]].
            { rewrite Hsk1, Hfn.
              seprewrite (@array_append _ _ _ mem_ok _ scalar32 (bits.of_Z 32 4) (List.firstn j rest) [e1]).
              seprewrite (array_cons scalar32 (bits.of_Z 32 4) e1 ([]: list word)).
              seprewrite (array_nil scalar32 (bits.of_Z 32 4)).
              seprewrite (array_cons scalar32 (bits.of_Z 32 4) e1 tl).
              rewrite Hlen_fn.
              assert (F1: (q' + Zmod.of_Z (2 ^ 32) (4 + 4 * Z.of_nat (S j)))%Zmod = (q' + 8 + 4 * i')%Zmod)
                by (unfold i'; rewrite Nat2Z.inj_succ, <-Z.add_1_r; ring).
              assert (F2: (q' + 4 + Zmod.of_Z (2 ^ 32) (Zmod.unsigned (4 : word) * Z.of_nat j))%Zmod = (q' + 4 + 4 * i')%Zmod)
                by (unfold i'; change (Zmod.unsigned (4 : word)) with 4; ring).
              rewrite F1, F2. unfold a in Hm1. ecancel_assumption. }
            { subst i. unfold i'. rewrite Nat2Z.inj_succ, <-Z.add_1_r. ring. } }
          split; [lia|].
          intros K T M y0 y1 y2 y3 y4 (Hk & HT & E0 & E1 & E2 & E3 & Hj).
          refine (conj _ (conj HT (conj E0 (conj E1 (conj E2 (conj E3 Hj)))))).
          destruct Hk as [kx [Hkx Hnbx]]. rewrite Hkx. unfold k'. close_trace.
        - (* sortie *)
          assert (Hjeq: j = length rest).
          { pose proof (cmp_inc j (length rest) ltac:(change (2 ^ 31) with 2147483648 in *; lia) H4) as Hc.
            unfold br in H2.
            match type of H2 with context [ if ?e then _ else _ ] =>
              assert (Hif: e = Nat.ltb j (length rest)) by exact Hc; rewrite Hif in H2 end.
            destruct (Nat.ltb_spec j (length rest)); [exfalso; cbv in H2; discriminate H2|lia]. }
          subst j.
          pose proof (List.length_skipn (length rest) (x :: rest)) as Hl.
          destruct (List.skipn (length rest) (x :: rest)) as [|junk [|e2 t2]] eqn:Esk; cbn [length] in Hl; try lia.
          rewrite List.firstn_all in H1.
          refine (conj _ (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _)))))).
          { unfold k'. close_trace. }
          { exists junk. ecancel_assumption. } }
      { intros k0 t0 m0 y0 y1 y2 y3 y4 (Hk & Ht & E0 & E1 & E2 & E3 & junk & Hm).
        cbn [PrimitivePair.pair._1 PrimitivePair.pair._2] in E0, E1, E2, E3.
        subst y0 y1 y2 y3 t0.
        repeat straightline.
        split; [unfold k0; close_trace|].
        split; [reflexivity|]. split; [reflexivity|].
        exists junk.
        assert (Ev0: v0 = Zmod.of_Z (2 ^ 32) (Z.of_nat (length rest)))
          by (subst v0 v; rewrite Nat2Z.inj_succ, <-Z.add_1_r; ring).
        rewrite Ev0 in H1.
        assert (Ef: (q + Zmod.of_Z (2 ^ 32) (4 + 4 * Z.of_nat (length rest)) + 4)%Zmod
                    = (q + Zmod.of_Z (2 ^ 32) (4 + 4 * Z.of_nat (length rest + 1)))%Zmod)
          by (rewrite Nat2Z.inj_add; ring).
        unfold queue.
        seprewrite (array_cons scalar32 (bits.of_Z 32 4) junk free). rewrite Ef.
        seprewrite_in (array_cons scalar32 (bits.of_Z 32 4)) H1.
        seprewrite_in (array_nil scalar32 (bits.of_Z 32 4)) H1.
        ecancel_assumption. }
  Qed.
End WithParameters.
