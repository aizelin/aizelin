Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Gestionnaire de trap avec interruptions (docs/irq-noninterference-cadrage.md, § 2) : la cause se lit dans le
    contexte (case 33 : [ctx + 132], rangée par [trap_entry]).  Bit 31 levé = interruption : [mepc] sauvé intact
    (ni avance de 4, ni appel système), puis tourniquet.  Sinon : [kernel_trap] inchangé. *)
Definition kernel_trap_i := func! (cur, cbase, qbase, tdom, tsrc, tdst, ne, cap) ~> nextctx {
  p = load4(cur);
  c = cbase + $144 * p;
  cause = load4(c + $132);
  if cause < $2147483648 {
    unpack! nextctx = kernel_trap(cur, cbase, qbase, tdom, tsrc, tdst, ne, cap)
  } else {
    np = load4(cur + $4);
    p = p + $1;
    if p == np {
      p = $0
    };
    store4(cur, p);
    nextctx = cbase + $144 * p
  }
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

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  (** Le mot [cause] sauvé est celui d'une interruption (bit 31). *)
  Definition is_irq (w : word) : bool := negb (Zmod.unsigned w <? 2 ^ 31).

  (** Contextes après le traitement d'une interruption : inchangés. *)
  Definition ctxs_irq (ctxs ctxs' : list word) : Prop := ctxs' = ctxs.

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
        T = t /\ (exists k', K = k' ++ k /\ (nb k' <= 20 + capn)%nat) /\
        exists ctxs' qs',
          M =* scalar32 cur (N2W ((W2N curp + 1) mod npn)%nat) * scalar32 (cur + bits.of_Z 32 4) (N2W npn) *
               KArrs cbase qbase tdom tsrc tdst capn ctxs' qs' doms srcs dsts * R /\
          nextctx = Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)) /\
          length qs' = nen /\
          (forall uf, In uf qs' -> (length (fst uf) + length (snd uf) = capn)%nat) /\
          (if is_irq (nth (36 * W2N curp + 33) ctxs (bits.of_Z 32 0))
           then ctxs_irq ctxs ctxs' /\ qs' = qs
           else ctxs_trap (W2N curp) ctxs ctxs' /\
                agree_abs npn nen (absOf ctxs' qs')
                    (step (fun p => W2N (nth p doms (bits.of_Z 32 0)))
                          (fun e => W2N (nth e srcs (bits.of_Z 32 0)))
                          (fun e => W2N (nth e dsts (bits.of_Z 32 0))) capn
                          (absOf ctxs qs) (decode ctxs (W2N curp) nen))) }.

  Lemma kernel_trap_i_ok : program_logic_goal_for_function! kernel_trap_i.
  Proof.
    repeat straightline.
    unfold KArrs in *.
    assert (Hp32: 2 ^ 32 = 4294967296) by reflexivity.
    assert (Hp31: 2 ^ 31 = 2147483648) by reflexivity.
    assert (Hp20: 2 ^ 20 = 1048576) by reflexivity.
    assert (Hcp: curp = N2W (W2N curp)) by (symmetry; apply N2W_W2N).
    assert (Hi: (36 * W2N curp + 33 < length ctxs)%nat) by lia.
    eassert (Hm0: (sep (array scalar32 (bits.of_Z 32 4) cbase ctxs) _) m) by ecancel_assumption.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * W2N curp + 33) ctxs _ m Hi Hm0)
      as (Rest1 & Hc1 & Hb1).
    assert (E1: addr_at (bits.of_Z 32 4) cbase (36 * W2N curp + 33) = (c + 132)%Zmod).
    { subst c. rewrite (ctx_addr cbase (W2N curp) 33 132 eq_refl). rewrite N2W_W2N. reflexivity. }
    rewrite E1 in Hc1.
    repeat straightline.
    hnf. eexists. eexists. split; [repeat straightline|].
    split; intros Hv.
    - apply cond_ltu in Hv.
      rewrite Zmod.unsigned_of_Z, Z.mod_small in Hv by (cbn; lia).
      assert (Hnirq: is_irq v = false) by (unfold is_irq; apply Bool.negb_false_iff; apply Z.ltb_lt; lia).
      repeat straightline.
      straightline_call.
      { refine (conj _ (conj eq_refl (conj eq_refl (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 H11))))))))))).
        unfold KArrs. ecancel_assumption. }
      intros (ret & Hret & Ht & (k' & Hk & Hnbk) & ctxs2 & qs2 & Hm2 & Hnx & Hct & Hl2 & Hinv2 & Hag).
      subst a2. repeat straightline.
      refine (conj _ _).
      { subst a. close_trace. }
      { exists ctxs2, qs2.
        refine (conj _ (conj eq_refl (conj Hl2 (conj Hinv2 _)))).
        { unfold KArrs in Hm2. ecancel_assumption. }
        { assert (E: is_irq (nth (36 * W2N curp + 33) ctxs (bits.of_Z 32 0)) = false) by exact Hnirq.
          rewrite E. exact (conj Hct Hag). } }
    - repeat straightline.
      assert (Hn: ~ Zmod.unsigned v < 2147483648).
      { intro Hlt. pose proof (proj2 (cond_ltu v (Zmod.of_Z (2^32) 2147483648))) as Hc.
        rewrite Zmod.unsigned_of_Z, Z.mod_small in Hc by (cbn; lia).
        apply Hc in Hlt. apply Hlt. exact Hv. }
      assert (Hirq : is_irq v = true).
      { unfold is_irq. apply Bool.negb_true_iff. apply Z.ltb_ge. lia. }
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
        refine (conj _ (conj eq_refl (conj H5 (conj H10 _)))).
        { unfold KArrs. ecancel_assumption. }
        { assert (E: is_irq (nth (36 * W2N curp + 33) ctxs (bits.of_Z 32 0)) = true) by exact Hirq.
          rewrite E. exact (conj eq_refl eq_refl). }
      + repeat straightline.
        assert (Hne : (curp + Zmod.of_Z (2^32) 1)%Zmod <> N2W npn) by (intro E; exact (proj2 (cond_eqw _ _) E Hv2)).
        assert (Hpn32 : Z.of_nat npn < 2^32) by lia.
        pose proof (next_nowrap curp npn H9 Hpn32 Hne) as Hw.
        rewrite <- nextctx_eq, Hw.
        split.
        { close_trace. }
        exists ctxs, qs.
        refine (conj _ (conj eq_refl (conj H5 (conj H10 _)))).
        { unfold KArrs. ecancel_assumption. }
        { assert (E: is_irq (nth (36 * W2N curp + 33) ctxs (bits.of_Z 32 0)) = true) by exact Hirq.
          rewrite E. exact (conj eq_refl eq_refl). }
  Qed.
End WithParameters.
