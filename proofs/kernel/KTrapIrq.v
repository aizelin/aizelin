Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Gestionnaire de trap avec interruptions (docs/irq-noninterference-cadrage.md, § 2) : le corps de
    [kernel_trap], plus une branche sur la cause lue dans le contexte (case 33 : [ctx + 132], rangée par
    [trap_entry]).  Bit 31 levé = interruption : [mepc] sauvé intact (ni avance de 4, ni appel système),
    puis tourniquet.  Sinon : comme [kernel_trap].  Une seule fonction (pas d'appel à [kernel_trap]) : le
    noyau compilé tient sous 0x7C0. *)
Definition kernel_trap_i := func! (cur, cbase, qbase, tdom, tsrc, tdst, ne, cap) ~> nextctx {
  p = load4(cur);
  np = load4(cur + $4);
  c = cbase + $144 * p;
  cause = load4(c + $132);
  if cause < $2147483648 {
    pc = load4(c + $128);
    store4(c + $128, pc + $4);
    syscall(cbase, p, qbase, tdom, tsrc, tdst, ne, cap)
  };
  p = p + $1;
  if p == np {
    p = $0
  };
  store4(cur, p);
  nextctx = cbase + $144 * p
}.

Require Import bedrock2.LeakageWeakestPrecondition.
Require Import bedrock2.Semantics bedrock2.LeakageSemantics bedrock2.FE310CSemantics.
Require Import coqutil.Map.Interface bedrock2.Map.Separation bedrock2.Map.SeparationLogic.
Require bedrock2.LeakageWeakestPreconditionProperties.
From coqutil.Tactics Require Import Tactics letexists eabstract.
Require Import bedrock2.LeakageProgramLogic bedrock2.Scalars bedrock2.Array.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
From Stdlib Require Import Zmod.Bits.
Require Import KSend KRecv KCost KArr AbsKernel Kernel.
From Stdlib Require Import List ZArith Lia.
Import ListNotations.

Section Defs.
  Local Notation word := (bits 32).

  (** Le mot [cause] sauvé est celui d'une interruption (bit 31). *)
  Definition is_irq (w : word) : bool := negb (Zmod.unsigned w <? 2 ^ 31).

  (** Cause sauvée dans le contexte du processus [p]. *)
  Definition irq_of (ctxs : list word) (p : nat) : bool := is_irq (nth (36 * p + 33) ctxs (bits.of_Z 32 0)).

  (** Contextes après le gestionnaire : inchangés sur interruption, [ctxs_trap] sinon. *)
  Definition ctxs_k (p : nat) (ctxs ctxs' : list word) : Prop :=
    if irq_of ctxs p then ctxs' = ctxs else ctxs_trap p ctxs ctxs'.

  (** Action abstraite du passage dans le noyau : [Compute id] sur interruption, [decode] sinon. *)
  Definition decode_k (ctxs : list word) (p : nat) (ne : nat) : @Action word :=
    if irq_of ctxs p then Act p (Compute (fun v => v)) else decode ctxs p ne.

  Lemma ctxs_k_sync p ctxs ctxs' : irq_of ctxs p = false -> ctxs_k p ctxs ctxs' -> ctxs_trap p ctxs ctxs'.
  Proof. unfold ctxs_k. intros -> H. exact H. Qed.

  Lemma decode_k_sync p ctxs ne : irq_of ctxs p = false -> decode_k ctxs p ne = decode ctxs p ne.
  Proof. unfold decode_k. intros ->. reflexivity. Qed.

  Lemma ctxs_k_irq p ctxs ctxs' : irq_of ctxs p = true -> ctxs_k p ctxs ctxs' -> ctxs' = ctxs.
  Proof. unfold ctxs_k. intros -> H. exact H. Qed.

  Lemma decode_k_irq p ctxs ne : irq_of ctxs p = true -> decode_k ctxs p ne = Act p (Compute (fun v => v)).
  Proof. unfold decode_k. intros ->. reflexivity. Qed.

  Lemma ctxs_k_len p ctxs ctxs' : ctxs_k p ctxs ctxs' -> length ctxs' = length ctxs.
  Proof. unfold ctxs_k. destruct (irq_of ctxs p); [intros ->; reflexivity | intros (H & _); exact H]. Qed.

  (** Ce que [ctxs_k] garde de [ctxs_trap] dans les deux cas : longueur, cases hors [a1] et pc inchangées. *)
  Lemma ctxs_k_unch p ctxs ctxs' : ctxs_k p ctxs ctxs' ->
    length ctxs' = length ctxs /\
    (forall i, (i < length ctxs)%nat -> (i mod 36 <> 11)%nat -> i <> (36 * p + 32)%nat ->
      nth i ctxs' (bits.of_Z 32 0) = nth i ctxs (bits.of_Z 32 0)).
  Proof.
    unfold ctxs_k. destruct (irq_of ctxs p).
    - intros ->. split; [reflexivity | intros; reflexivity].
    - intros (H1 & H2 & _). exact (conj H1 H2).
  Qed.

  Lemma decode_k_valid ctxs pn np ne : (pn < np)%nat -> valid_act np ne (decode_k ctxs pn ne).
  Proof. intros H. unfold decode_k. destruct (irq_of ctxs pn); [cbn; exact H | apply decode_valid; exact H]. Qed.

  Lemma is_irq_small (w : word) : Zmod.unsigned w < 2 ^ 31 -> is_irq w = false.
  Proof. intros H. unfold is_irq. apply Bool.negb_false_iff. apply Z.ltb_lt. exact H. Qed.

  Lemma is_irq_large (w : word) : 2 ^ 31 <= Zmod.unsigned w -> is_irq w = true.
  Proof. intros H. unfold is_irq. apply Bool.negb_true_iff. apply Z.ltb_ge. exact H. Qed.
End Defs.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Local Ltac pfx X k :=
    lazymatch X with
    | k => constr:(@nil leakage_event)
    | ?a :: ?r => let p := pfx r k in constr:(a :: p)
    | ?l ++ ?r => let p := pfx r k in constr:(l ++ p)
    end.
  Local Ltac close_trace :=
    eexists; split; [lazymatch goal with
    | |- ?X = ?kp ++ ?k => let p := pfx X k in unify kp p; repeat (first [progress cbn [app] | progress rewrite List.app_nil_r | progress rewrite <-List.app_assoc]); reflexivity
    end | solve_nb].

  Global Instance spec_of_kernel_trap_i : spec_of "kernel_trap_i" :=
    fnspec! "kernel_trap_i" cur cbase qbase tdom tsrc tdst ne cap /
      (curp : word) (ctxs : list word) (qs : list (list word * list word))
      (doms srcs dsts : list word) (npn nen capn : nat) R ~> nextctx,
    { requires k t m :=
        m =* scalar32 cur curp * scalar32 (cur + bits.of_Z 32 4) (N2W npn) *
             KArrs cbase qbase tdom tsrc tdst capn ctxs qs doms srcs dsts * R /\
        ne = N2W nen /\ cap = N2W capn /\
        (0 < npn)%nat /\ length ctxs = (36 * npn)%nat /\ length qs = nen /\
        length doms = npn /\ length srcs = nen /\ length dsts = nen /\
        (W2N curp < npn)%nat /\
        (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) /\
        Z.of_nat (npn + nen + capn)%nat < 2 ^ 20;
      ensures K T M :=
        T = t /\ (exists k', K = k' ++ k /\ (nb k' <= 10 + capn)%nat) /\
        exists ctxs' qs',
          M =* scalar32 cur (N2W ((W2N curp + 1) mod npn)%nat) * scalar32 (cur + bits.of_Z 32 4) (N2W npn) *
               KArrs cbase qbase tdom tsrc tdst capn ctxs' qs' doms srcs dsts * R /\
          nextctx = Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)) /\
          ctxs_k (W2N curp) ctxs ctxs' /\ length qs' = nen /\
          (forall uf, In uf qs' -> (length (fst uf) + length (snd uf) = capn)%nat) /\
          agree_abs npn nen (absOf ctxs' qs')
                    (step (fun p => W2N (nth p doms (bits.of_Z 32 0)))
                          (fun e => W2N (nth e srcs (bits.of_Z 32 0)))
                          (fun e => W2N (nth e dsts (bits.of_Z 32 0))) capn
                          (absOf ctxs qs) (decode_k ctxs (W2N curp) nen)) }.

  Lemma kernel_trap_i_ok : program_logic_goal_for_function! kernel_trap_i.
  Proof.
    repeat straightline.
    unfold KArrs in *.
    assert (Hp32: 2 ^ 32 = 4294967296) by reflexivity.
    assert (Hp31: 2 ^ 31 = 2147483648) by reflexivity.
    assert (Hp20: 2 ^ 20 = 1048576) by reflexivity.
    assert (Hcp: curp = N2W (W2N curp)) by (symmetry; apply N2W_W2N).
    assert (Hi3: (36 * W2N curp + 33 < length ctxs)%nat) by lia.
    eassert (Hm3: (sep (array scalar32 (bits.of_Z 32 4) cbase ctxs) _) m) by ecancel_assumption.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * W2N curp + 33) ctxs _ m Hi3 Hm3)
      as (Rest3 & Hc3 & Hb3).
    assert (E3: addr_at (bits.of_Z 32 4) cbase (36 * W2N curp + 33) = (c + 132)%Zmod).
    { subst c. rewrite (ctx_addr cbase (W2N curp) 33 132 eq_refl). rewrite N2W_W2N. reflexivity. }
    rewrite E3 in Hc3.
    repeat straightline.
    hnf. eexists. eexists. split; [repeat straightline|].
    split; intros Hv.
    - (* trap synchrone : corps de [kernel_trap] *)
      apply cond_ltu in Hv.
      rewrite Zmod.unsigned_of_Z, Z.mod_small in Hv by (cbn; lia).
      assert (Hnirq: irq_of ctxs (W2N curp) = false).
      { unfold irq_of. apply is_irq_small. rewrite Hp31. exact Hv. }
      assert (Hi: (36 * W2N curp + 32 < length ctxs)%nat) by lia.
      destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * W2N curp + 32) ctxs _ m Hi Hm3)
        as (Rest1 & Hc1 & Hb1).
      assert (E1: addr_at (bits.of_Z 32 4) cbase (36 * W2N curp + 32) = (c + 128)%Zmod).
      { subst c. rewrite (ctx_addr cbase (W2N curp) 32 128 eq_refl). rewrite N2W_W2N. reflexivity. }
      rewrite E1 in Hc1.
      repeat straightline.
      rewrite E1 in Hb1.
      match goal with Hh: (sep (scalar32 _ _) Rest1 ?mm) |- _ => assert_fails (constr_eq mm m); pose proof (Hb1 _ _ Hh) as HmA end.
      lazymatch type of HmA with
      | context [setn (36 * W2N curp + 32) ?w ctxs] =>
          assert (Hv0 : w = Zmod.add (nth (36 * W2N curp + 32) ctxs (bits.of_Z 32 0)) (bits.of_Z 32 4))
            by first [reflexivity | (subst; reflexivity)];
          set (ctxs1 := setn (36 * W2N curp + 32) w ctxs) in *
      end.
      assert (Hl1: length ctxs1 = (36 * npn)%nat) by (subst ctxs1; rewrite length_setn; lia).
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj Hcp (conj eq_refl (conj eq_refl (conj H9 (conj Hl1 (conj H5 (conj H6 (conj H7 (conj H8 (conj H10 H11))))))))))).
        unfold KArrs. ecancel_assumption. }
      intros (Hr0 & Ht & (k' & Hk & Hnbk) & ctxs2 & qs2 & Hm2 & Hlen2 & Hqlen2 & Hinv2 & Hagree).
      match type of Hk with ?x = _ => is_var x; subst x end.
      try (match type of Ht with ?x = _ => is_var x; subst x end).
      repeat straightline.
      hnf. eexists. eexists. split; [repeat straightline|].
      split; intros Hv2.
      + repeat straightline.
        apply cond_eqw in Hv2.
        assert (Hpn32 : Z.of_nat npn < 2^32) by lia.
        pose proof (next_wrap curp npn H9 Hpn32 Hv2) as Hw.
        rewrite <- nextctx_eq, Hw.
        split.
        { close_trace. }
        exists ctxs2, qs2.
        refine (conj _ (conj _ (conj _ (conj Hqlen2 (conj Hinv2 _))))).
        { unfold KArrs in *. ecancel_assumption. }
        { reflexivity. }
        { unfold ctxs_k. rewrite Hnirq. exact (ctxs_trap_of _ _ _ _ Hlen2 Hi Hv0). }
        { rewrite decode_k_sync by exact Hnirq.
          eapply agree_final; [exact H9 | exact H4 | exact Hi | exact Hagree]. }
      + repeat straightline.
        assert (Hne : (curp + Zmod.of_Z (2^32) 1)%Zmod <> N2W npn) by (intro E; exact (proj2 (cond_eqw _ _) E Hv2)).
        assert (Hpn32 : Z.of_nat npn < 2^32) by lia.
        pose proof (next_nowrap curp npn H9 Hpn32 Hne) as Hw.
        rewrite <- nextctx_eq, Hw.
        split.
        { close_trace. }
        exists ctxs2, qs2.
        refine (conj _ (conj _ (conj _ (conj Hqlen2 (conj Hinv2 _))))).
        { unfold KArrs in *. ecancel_assumption. }
        { reflexivity. }
        { unfold ctxs_k. rewrite Hnirq. exact (ctxs_trap_of _ _ _ _ Hlen2 Hi Hv0). }
        { rewrite decode_k_sync by exact Hnirq.
          eapply agree_final; [exact H9 | exact H4 | exact Hi | exact Hagree]. }
    - (* interruption : contextes et files inchangés *)
      repeat straightline.
      assert (Hn: ~ Zmod.unsigned v < 2147483648).
      { intro Hlt. pose proof (proj2 (cond_ltu v (Zmod.of_Z (2^32) 2147483648))) as Hc.
        rewrite Zmod.unsigned_of_Z, Z.mod_small in Hc by (cbn; lia).
        apply Hc in Hlt. apply Hlt. exact Hv. }
      assert (Hirq : irq_of ctxs (W2N curp) = true).
      { unfold irq_of. apply is_irq_large. rewrite Hp31. apply Z.nlt_ge. exact Hn. }
      hnf. eexists. eexists. split; [repeat straightline|].
      split; intros Hv2.
      + repeat straightline.
        apply cond_eqw in Hv2.
        assert (Hpn32 : Z.of_nat npn < 2^32) by lia.
        pose proof (next_wrap curp npn H9 Hpn32 Hv2) as Hw.
        rewrite <- nextctx_eq, Hw.
        split.
        { close_trace. }
        exists ctxs, qs.
        refine (conj _ (conj eq_refl (conj _ (conj H5 (conj H10 _))))).
        { unfold KArrs. ecancel_assumption. }
        { unfold ctxs_k. rewrite Hirq. reflexivity. }
        { rewrite decode_k_irq by exact Hirq. apply agree_compute_id. }
      + repeat straightline.
        assert (Hne : (curp + Zmod.of_Z (2^32) 1)%Zmod <> N2W npn) by (intro E; exact (proj2 (cond_eqw _ _) E Hv2)).
        assert (Hpn32 : Z.of_nat npn < 2^32) by lia.
        pose proof (next_nowrap curp npn H9 Hpn32 Hne) as Hw.
        rewrite <- nextctx_eq, Hw.
        split.
        { close_trace. }
        exists ctxs, qs.
        refine (conj _ (conj eq_refl (conj _ (conj H5 (conj H10 _))))).
        { unfold KArrs. ecancel_assumption. }
        { unfold ctxs_k. rewrite Hirq. reflexivity. }
        { rewrite decode_k_irq by exact Hirq. apply agree_compute_id. }
  Qed.
End WithParameters.
