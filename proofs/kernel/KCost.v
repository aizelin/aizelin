(** T14, lot 3a : borne de coût (instructions) au niveau SOURCE bedrock2, par induction sur la dérivation
    [MetricLeakageSemantics.exec].

    Une fonction de bornes [cbnd] donne, pour une commande [c], un couple [(S, P)] tel que toute exécution
    de [c] coûte au plus [S + P * (croissance de nb)] instructions, où [nb k] est le nombre d'événements
    [leak_bool _] de la trace de fuite [k].  Chaque tour de boucle ajoute au moins un tel événement
    ([leak_bool true]) : le nombre de tours est donc borné par la croissance de [nb], quantité que les
    spécifications de [Kernel.v] bornent (la boucle de [recv] fait au plus [length used - 1] tours).

    Le coût compté est celui des règles de [MetricLeakageSemantics] (phase [PreSpill], [cost_*] de
    [MetricCosts]) ; [compiler_correct_wp] le relie aux instructions de la machine. *)

Require Import Coq.Lists.List Coq.ZArith.ZArith Coq.micromega.Lia Coq.Strings.String.
Require Import coqutil.sanity coqutil.Byte coqutil.Tactics.fwd coqutil.Tactics.Tactics.
Require Import bedrock2.Syntax coqutil.Map.Interface coqutil.Word.Bitwidth.
Require Import bedrock2.MetricLogging bedrock2.MetricCosts bedrock2.Semantics bedrock2.LeakageSemantics.
Require Import bedrock2.MetricLeakageSemantics.
Import ListNotations.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope list_scope.

Section WithParams.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {mem: map.map word byte}.
  Context {locals: map.map String.string word}.
  Context {ext_spec: ExtSpec}.

  (** Nombre d'événements booléens de la trace. *)
  Fixpoint nb (k : @leakage width BW) : nat :=
    match k with
    | nil => 0%nat
    | leak_bool _ :: r => S (nb r)
    | _ :: r => nb r
    end.

  Lemma nb_app (a b : @leakage width BW) : nb (a ++ b) = (nb a + nb b)%nat.
  Proof. induction a as [|x a IH]; cbn [app]; [reflexivity|]. destruct x; cbn [nb]; lia. Qed.

  Lemma nb_cons_bool b (k : @leakage width BW) : nb (leak_bool b :: k) = S (nb k).
  Proof. reflexivity. Qed.
  Lemma nb_cons_word w (k : @leakage width BW) : nb (leak_word w :: k) = nb k.
  Proof. reflexivity. Qed.
  Lemma nb_cons_unit (k : @leakage width BW) : nb (leak_unit :: k) = nb k.
  Proof. reflexivity. Qed.
  Lemma nb_cons_list l (k : @leakage width BW) : nb (leak_list l :: k) = nb k.
  Proof. reflexivity. Qed.
  Lemma nb_nil : nb (@nil (@leakage_event width BW)) = 0%nat.
  Proof. reflexivity. Qed.

  (** Les opérateurs de [Semantics] ne fuient jamais d'événement booléen. *)
  Lemma nb_leak_binop op (a b : word) : nb (leak_binop op a b) = 0%nat.
  Proof. destruct op; reflexivity. Qed.
  Lemma nb_leak_op1 op (a : word) : nb (leak_op1 op a) = 0%nat.
  Proof. destruct op; reflexivity. Qed.

  (** Coût (en instructions) d'une expression : majorant syntaxique. *)
  Fixpoint ecost (e : expr) : Z :=
    match e with
    | expr.literal _ => 9
    | expr.var _ => 3
    | expr.inlinetable _ _ i => ecost i + 5
    | expr.load _ a => ecost a + 3
    | expr.op1 _ e1 => ecost e1 + 5
    | expr.op _ e1 e2 => ecost e1 + ecost e2 + 5
    | expr.ite c e1 e2 => ecost c + 4 + Z.max (ecost e1) (ecost e2)
    end.

  Fixpoint acost (l : list expr) : Z :=
    match l with nil => 0 | e :: tl => ecost e + acost tl end.

  Lemma ecost_nonneg e : 0 <= ecost e.
  Proof.
    induction e; cbn [ecost]; try lia.
  Qed.
  Lemma acost_nonneg l : 0 <= acost l.
  Proof. induction l; cbn [acost]; [lia|]. pose proof (ecost_nonneg a). lia. Qed.

  Local Ltac cost_le_tac :=
    cbv [cost_interact cost_call cost_load cost_store cost_inlinetable cost_stackalloc cost_lit cost_op
         cost_op1 cost_set cost_if cost_loop_true cost_loop_false];
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
    unfold_MetricLog; simpl_MetricLog; lia.

  Lemma cost_lit_le {V} (isReg : V -> bool) (x : V) mc : instructions (cost_lit isReg x mc) <= instructions mc + 9.
  Proof. cost_le_tac. Qed.
  Lemma cost_set_le {V} (isReg : V -> bool) (x y : V) mc : instructions (cost_set isReg x y mc) <= instructions mc + 3.
  Proof. cost_le_tac. Qed.
  Lemma cost_inlinetable_le {V} (isReg : V -> bool) (x y : V) mc : instructions (cost_inlinetable isReg x y mc) <= instructions mc + 5.
  Proof. cost_le_tac. Qed.
  Lemma cost_load_le {V} (isReg : V -> bool) (x y : V) mc : instructions (cost_load isReg x y mc) <= instructions mc + 3.
  Proof. cost_le_tac. Qed.
  Lemma cost_store_le {V} (isReg : V -> bool) (x y : V) mc : instructions (cost_store isReg x y mc) <= instructions mc + 3.
  Proof. cost_le_tac. Qed.
  Lemma cost_op1_le {V} (isReg : V -> bool) (x y : V) mc : instructions (cost_op1 isReg x y mc) <= instructions mc + 5.
  Proof. cost_le_tac. Qed.
  Lemma cost_op_le {V} (isReg : V -> bool) (x y z : V) mc : instructions (cost_op isReg x y z mc) <= instructions mc + 5.
  Proof. cost_le_tac. Qed.
  Lemma cost_if_le {V} (isReg : V -> bool) (x : V) (y : option V) mc : instructions (cost_if isReg x y mc) <= instructions mc + 4.
  Proof. cost_le_tac. Qed.
  Lemma cost_loop_true_le {V} (isReg : V -> bool) (x : V) (y : option V) mc : instructions (cost_loop_true isReg x y mc) <= instructions mc + 4.
  Proof. cost_le_tac. Qed.
  Lemma cost_loop_false_le {V} (isReg : V -> bool) (x : V) (y : option V) mc : instructions (cost_loop_false isReg x y mc) <= instructions mc + 3.
  Proof. cost_le_tac. Qed.
  Lemma cost_call_le ph mc : instructions (cost_call ph mc) <= instructions mc + 200.
  Proof. cost_le_tac. Qed.

  Lemma cost_set_ge {V} (isReg : V -> bool) (x y : V) mc : instructions mc <= instructions (cost_set isReg x y mc).
  Proof. cost_le_tac. Qed.

  Section WithMemAndLocals.
    Context (m : mem) (l : locals).

    Lemma eval_expr_cost : forall ex k mc v k' mc',
        MetricLeakageSemantics.eval_expr m l ex k mc = Some (v, k', mc') ->
        instructions mc' <= instructions mc + ecost ex.
    Proof.
      induction ex; cbn [MetricLeakageSemantics.eval_expr ecost]; intros k mc vres k' mc' H.
      - inversion H; subst. pose proof (cost_lit_le isRegStr "" mc). lia.
      - destruct (map.get l x) as [v0|]; [|discriminate]. inversion H; subst.
        pose proof (cost_set_le isRegStr "" x mc). lia.
      - destruct (MetricLeakageSemantics.eval_expr m l ex k mc) as [[[av k1] mc1]|] eqn:E1; [|discriminate].
        destruct (load _ _ _) as [v0|]; [|discriminate]. inversion H; subst.
        specialize (IHex _ _ _ _ _ E1). pose proof (cost_load_le isRegStr "" "" mc1). lia.
      - destruct (MetricLeakageSemantics.eval_expr m l ex k mc) as [[[av k1] mc1]|] eqn:E1; [|discriminate].
        destruct (load _ _ _) as [v0|]; [|discriminate]. inversion H; subst.
        specialize (IHex _ _ _ _ _ E1). pose proof (cost_inlinetable_le isRegStr "" "" mc1). lia.
      - destruct (MetricLeakageSemantics.eval_expr m l ex k mc) as [[[av k1] mc1]|] eqn:E1; [|discriminate].
        inversion H; subst.
        specialize (IHex _ _ _ _ _ E1). pose proof (cost_op1_le isRegStr "" "" mc1). lia.
      - destruct (MetricLeakageSemantics.eval_expr m l ex1 k mc) as [[[av k1] mc1]|] eqn:E1; [|discriminate].
        destruct (MetricLeakageSemantics.eval_expr m l ex2 k1 mc1) as [[[bv k2] mc2]|] eqn:E2; [|discriminate].
        inversion H; subst.
        specialize (IHex1 _ _ _ _ _ E1). specialize (IHex2 _ _ _ _ _ E2).
        pose proof (cost_op_le isRegStr "" "" "" mc2). lia.
      - destruct (MetricLeakageSemantics.eval_expr m l ex1 k mc) as [[[av k1] mc1]|] eqn:E1; [|discriminate].
        specialize (IHex1 _ _ _ _ _ E1).
        pose proof (cost_if_le isRegStr "" (Some "") mc1).
        pose proof (Z.le_max_l (ecost ex2) (ecost ex3)). pose proof (Z.le_max_r (ecost ex2) (ecost ex3)).
        destruct (Zmod.eqb av (bits.of_Z width 0)).
        + specialize (IHex3 _ _ _ _ _ H). lia.
        + specialize (IHex2 _ _ _ _ _ H). lia.
    Qed.

    Lemma eval_call_args_cost : forall arges k mc args k' mc',
        MetricLeakageSemantics.eval_call_args m l arges k mc = Some (args, k', mc') ->
        instructions mc' <= instructions mc + acost arges.
    Proof.
      induction arges; cbn [MetricLeakageSemantics.eval_call_args acost]; intros k mc args k' mc' H.
      - inversion H; subst. lia.
      - destruct (MetricLeakageSemantics.eval_expr m l a k mc) as [[[v k1] mc1]|] eqn:E1; [|discriminate].
        destruct (MetricLeakageSemantics.eval_call_args m l arges k1 mc1) as [[[vs k2] mc2]|] eqn:E2; [|discriminate].
        inversion H; subst.
        pose proof (eval_expr_cost _ _ _ _ _ _ E1). specialize (IHarges _ _ _ _ _ E2). lia.
    Qed.
  End WithMemAndLocals.

  (** Bornes d'une commande : [(S, P)] ; les appels sont suivis dans l'environnement [e] avec un
      carburant (profondeur d'appel) : [rec] borne le corps d'une fonction appelée. *)
  Fixpoint cbndC (rec : cmd -> option (Z * Z)) (e : env) (c : cmd) : option (Z * Z) :=
    match c with
    | cmd.skip => Some (0, 0)
    | cmd.set _ ex => Some (ecost ex + 3, 0)
    | cmd.unset _ => Some (0, 0)
    | cmd.store _ ea ev => Some (ecost ea + ecost ev + 3, 0)
    | cmd.stackalloc _ _ _ => None
    | cmd.cond ex c1 c2 =>
        match cbndC rec e c1, cbndC rec e c2 with
        | Some (s1, p1), Some (s2, p2) => Some (ecost ex + 4 + Z.max s1 s2, Z.max p1 p2)
        | _, _ => None
        end
    | cmd.seq c1 c2 =>
        match cbndC rec e c1, cbndC rec e c2 with
        | Some (s1, p1), Some (s2, p2) => Some (s1 + s2, p1 + p2)
        | _, _ => None
        end
    | cmd.while ex cb =>
        match cbndC rec e cb with
        | Some (s1, p1) => Some (ecost ex + 3, ecost ex + 4 + s1 + p1)
        | None => None
        end
    | cmd.call _ f args =>
        match map.get e f with
        | Some (_, _, body) =>
            match rec body with
            | Some (s, p) => Some (acost args + 200 + s, p)
            | None => None
            end
        | None => None
        end
    | cmd.interact _ _ _ => None
    end.

  Fixpoint cbnd (e : env) (fuel : nat) : cmd -> option (Z * Z) :=
    match fuel with
    | O => cbndC (fun _ => None) e
    | S fu => cbndC (cbnd e fu) e
    end.

  Lemma cbnd_nonneg e : forall fuel c S P, cbnd e fuel c = Some (S, P) -> 0 <= S /\ 0 <= P.
  Proof.
    induction fuel as [|fu IHf]; induction c; intros S P H; cbn [cbnd cbndC] in H;
      try discriminate.
    all: try solve [inversion H; subst; lia].
    all: try solve [inversion H; subst; pose proof (ecost_nonneg rhs); lia].
    all: try solve [inversion H; subst; pose proof (ecost_nonneg address); pose proof (ecost_nonneg value); lia].
    all: try solve
      [ destruct (cbndC _ e c1) as [[s1 p1]|] eqn:E1; [|discriminate];
        destruct (cbndC _ e c2) as [[s2 p2]|] eqn:E2; [|discriminate]; inversion H; subst;
        specialize (IHc1 _ _ E1); specialize (IHc2 _ _ E2);
        first [pose proof (ecost_nonneg condition); pose proof (Z.le_max_l s1 s2); pose proof (Z.le_max_l p1 p2) | idtac]; lia ].
    all: try solve
      [ destruct (cbndC _ e c) as [[s1 p1]|] eqn:E1; [|discriminate]; inversion H; subst;
        specialize (IHc _ _ E1); pose proof (ecost_nonneg test); lia ].
    all: try solve
      [ destruct (map.get e function) as [[[ps rs] body]|]; [|discriminate];
        destruct (cbnd e fu body) as [[s p]|] eqn:E1; [|discriminate]; inversion H; subst;
        specialize (IHf _ _ _ E1); pose proof (acost_nonneg args); lia ].
    all: try solve [destruct (map.get e function) as [[[? ?] ?]|]; discriminate].
  Qed.

  Lemma arith_seq (i0 i1 i2 s1 s2 p1 p2 a b c : Z) :
    0 <= p1 -> 0 <= p2 -> a <= b -> b <= c ->
    i1 <= i0 + s1 + p1 * (b - a) -> i2 <= i1 + s2 + p2 * (c - b) ->
    i2 <= i0 + (s1 + s2) + (p1 + p2) * (c - a).
  Proof.
    intros. pose proof (Z.mul_nonneg_nonneg p1 (c - b) ltac:(lia) ltac:(lia)).
    pose proof (Z.mul_nonneg_nonneg p2 (b - a) ltac:(lia) ltac:(lia)). nia.
  Qed.

  Lemma arith_mono (p q d d' : Z) : 0 <= p -> p <= q -> d' <= d -> 0 <= d' -> p * d' <= q * d.
  Proof. intros. nia. Qed.

  Lemma cbnd_skip e fuel : cbnd e fuel cmd.skip = Some (0, 0).
  Proof. destruct fuel; reflexivity. Qed.
  Lemma cbnd_set e fuel x ex : cbnd e fuel (cmd.set x ex) = Some (ecost ex + 3, 0).
  Proof. destruct fuel; reflexivity. Qed.
  Lemma cbnd_unset e fuel x : cbnd e fuel (cmd.unset x) = Some (0, 0).
  Proof. destruct fuel; reflexivity. Qed.
  Lemma cbnd_store e fuel sz ea ev : cbnd e fuel (cmd.store sz ea ev) = Some (ecost ea + ecost ev + 3, 0).
  Proof. destruct fuel; reflexivity. Qed.
  Lemma cbnd_stackalloc e fuel x n b : cbnd e fuel (cmd.stackalloc x n b) = None.
  Proof. destruct fuel; reflexivity. Qed.
  Lemma cbnd_interact e fuel b a ar : cbnd e fuel (cmd.interact b a ar) = None.
  Proof. destruct fuel; reflexivity. Qed.

  Lemma cbnd_cond e fuel ex c1 c2 :
    cbnd e fuel (cmd.cond ex c1 c2) =
    match cbnd e fuel c1, cbnd e fuel c2 with
    | Some (s1, p1), Some (s2, p2) => Some (ecost ex + 4 + Z.max s1 s2, Z.max p1 p2)
    | _, _ => None
    end.
  Proof. destruct fuel; reflexivity. Qed.

  Lemma cbnd_seq e fuel c1 c2 :
    cbnd e fuel (cmd.seq c1 c2) =
    match cbnd e fuel c1, cbnd e fuel c2 with
    | Some (s1, p1), Some (s2, p2) => Some (s1 + s2, p1 + p2)
    | _, _ => None
    end.
  Proof. destruct fuel; reflexivity. Qed.

  Lemma cbnd_while e fuel ex cb :
    cbnd e fuel (cmd.while ex cb) =
    match cbnd e fuel cb with
    | Some (s1, p1) => Some (ecost ex + 3, ecost ex + 4 + s1 + p1)
    | None => None
    end.
  Proof. destruct fuel; reflexivity. Qed.

  Lemma cbnd_call e fuel binds f args :
    cbnd e fuel (cmd.call binds f args) =
    match fuel with
    | O => None
    | S fu =>
        match map.get e f with
        | Some (_, _, body) =>
            match cbnd e fu body with
            | Some (s, p) => Some (acost args + 200 + s, p)
            | None => None
            end
        | None => None
        end
    end.
  Proof.
    destruct fuel as [|fu]; cbn [cbnd cbndC]; [|reflexivity].
    destruct (map.get e f) as [[[? ?] ?]|]; reflexivity.
  Qed.

  Lemma arith_while (E s1 p1 i0 i1 i2 i3 i4 a a' b cf : Z) :
    0 <= E -> 0 <= s1 -> 0 <= p1 -> a <= a' -> a' + 1 <= b -> b <= cf ->
    i1 <= i0 + E -> i2 <= i1 + s1 + p1 * (b - (a' + 1)) -> i3 <= i2 + 4 ->
    i4 <= i3 + (E + 3) + (E + 4 + s1 + p1) * (cf - b) ->
    i4 <= i0 + (E + 3) + (E + 4 + s1 + p1) * (cf - a).
  Proof.
    intros.
    assert (Hd: p1 * (b - (a' + 1)) <= p1 * (b - a)) by (apply Z.mul_le_mono_nonneg_l; lia).
    assert (He: (E + 4 + s1) <= (E + 4 + s1) * (b - a)).
    { nia. }
    assert (Hs: (E + 4 + s1 + p1) * (cf - a) = (E + 4 + s1 + p1) * (cf - b) + (E + 4 + s1 + p1) * (b - a)) by ring.
    assert ((E + 4 + s1 + p1) * (b - a) = (E + 4 + s1) * (b - a) + p1 * (b - a)) by ring.
    lia.
  Qed.

  Section Exec.
    Context {pick_sp : PickSp}.

    Section Ev.
      Context (m : mem) (l : locals).
      Lemma nb_eval ex k mc v k' mc' :
        MetricLeakageSemantics.eval_expr m l ex k mc = Some (v, k', mc') -> (nb k <= nb k')%nat.
      Proof.
        intros H. destruct (exec.eval_expr_extends_trace _ _ _ _ _ _ _ _ H) as [k0 ->].
        rewrite nb_app. lia.
      Qed.
      Lemma nb_eval_args arges k mc args k' mc' :
        MetricLeakageSemantics.eval_call_args m l arges k mc = Some (args, k', mc') -> (nb k <= nb k')%nat.
      Proof.
        intros H. destruct (exec.eval_call_args_extends_trace _ _ _ _ _ _ _ _ H) as [k0 ->].
        rewrite nb_app. lia.
      Qed.
    End Ev.

    Lemma cost_exec (e : env) : forall c k t m l mc post,
        exec e c k t m l mc post ->
        forall fuel Sb Pb, cbnd e fuel c = Some (Sb, Pb) ->
        exec e c k t m l mc (fun k' t' m' l' mc' =>
          post k' t' m' l' mc' /\ (nb k <= nb k')%nat /\
          instructions mc' <= instructions mc + Sb + Pb * (Z.of_nat (nb k') - Z.of_nat (nb k))).
    Proof.
      induction 1 as
        [ k t m l mc post H
        | x ex k t m l mc post v k' mc' H H0
        | x k t m l mc post H
        | sz ea ev k t m l mc post a k' mc' H v k'' mc'' H0 m' H1 H2
        | x n body k t mSmall l mc post H H0 IH
        | k t m l mc ex c1 c2 post v k' mc' H H0 H1 IH
        | ex c1 c2 k t m l mc post v k' mc' H H0 H1 IH
        | c1 c2 k t m l mc post mid H IH1 H0 IH2
        | ex c k t m l mc post v k' mc' H H0 H1
        | ex c k t m l mc post v k' mc' H H0 mid H1 IH1 H2 IH2
        | binds fname arges k t m l mc post params rets fbody H args k' mc' H0 lf H1 mid H2 IH H3
        | binds action arges k t m l mc post mKeep mGive H args k' mc' H0 mid H1 H2 ];
        intros fuel Sb Pb Hb.
      - (* skip *)
        rewrite cbnd_skip in Hb; inversion Hb; subst.
        econstructor. split; [assumption|]. split; [lia|]. lia.
      - (* set *)
        rewrite cbnd_set in Hb; inversion Hb; subst.
        pose proof (eval_expr_cost _ _ _ _ _ _ _ _ H) as Hc. pose proof (nb_eval _ _ _ _ _ _ _ _ H) as Hn.
        pose proof (cost_set_le isRegStr x "" mc') as Hs.
        econstructor; [exact H|]. split; [assumption|]. split; [lia|]. lia.
      - (* unset *)
        rewrite cbnd_unset in Hb; inversion Hb; subst.
        econstructor. split; [assumption|]. split; [lia|]. lia.
      - (* store *)
        rewrite cbnd_store in Hb; inversion Hb; subst.
        pose proof (eval_expr_cost _ _ _ _ _ _ _ _ H) as Hc1. pose proof (nb_eval _ _ _ _ _ _ _ _ H) as Hn1.
        pose proof (eval_expr_cost _ _ _ _ _ _ _ _ H0) as Hc2. pose proof (nb_eval _ _ _ _ _ _ _ _ H0) as Hn2.
        pose proof (cost_store_le isRegStr "" "" mc'') as Hs.
        econstructor; [exact H|exact H0|exact H1|]. split; [assumption|].
        split; [cbn [nb]; lia|]. cbn [nb]. lia.
      - (* stackalloc *)
        rewrite cbnd_stackalloc in Hb; discriminate.
      - (* if_true *)
        rewrite cbnd_cond in Hb.
        destruct (cbnd e fuel c1) as [[s1 p1]|] eqn:E1; [|discriminate].
        destruct (cbnd e fuel c2) as [[s2 p2]|] eqn:E2; [|discriminate]. inversion Hb; subst.
        pose proof (eval_expr_cost _ _ _ _ _ _ _ _ H) as Hc. pose proof (nb_eval _ _ _ _ _ _ _ _ H) as Hn.
        pose proof (cost_if_le isRegStr "" (Some "") mc') as Hs.
        pose proof (cbnd_nonneg _ _ _ _ _ E1) as [Hs1 Hp1]. pose proof (cbnd_nonneg _ _ _ _ _ E2) as [Hs2 Hp2].
        pose proof (Z.le_max_l s1 s2). pose proof (Z.le_max_l p1 p2).
        eapply exec.if_true; [exact H|exact H0|].
        eapply exec.weaken; [eapply IH; exact E1|].
        cbv beta. intros kf t2 m2 l2 mc2 (Hp & Hn2 & Hi). cbn [nb] in Hn2, Hi.
        split; [exact Hp|]. split; [lia|].
        pose proof (arith_mono p1 (Z.max p1 p2) (Z.of_nat (nb kf) - Z.of_nat (nb k))
                      (Z.of_nat (nb kf) - Z.of_nat (S (nb k'))) Hp1 ltac:(lia) ltac:(lia) ltac:(lia)).
        rewrite Nat2Z.inj_succ in *. lia.
      - (* if_false *)
        rewrite cbnd_cond in Hb.
        destruct (cbnd e fuel c1) as [[s1 p1]|] eqn:E1; [|discriminate].
        destruct (cbnd e fuel c2) as [[s2 p2]|] eqn:E2; [|discriminate]. inversion Hb; subst.
        pose proof (eval_expr_cost _ _ _ _ _ _ _ _ H) as Hc. pose proof (nb_eval _ _ _ _ _ _ _ _ H) as Hn.
        pose proof (cost_if_le isRegStr "" (Some "") mc') as Hs.
        pose proof (cbnd_nonneg _ _ _ _ _ E1) as [Hs1 Hp1]. pose proof (cbnd_nonneg _ _ _ _ _ E2) as [Hs2 Hp2].
        pose proof (Z.le_max_r s1 s2). pose proof (Z.le_max_r p1 p2).
        eapply exec.if_false; [exact H|exact H0|].
        eapply exec.weaken; [eapply IH; exact E2|].
        cbv beta. intros kf t2 m2 l2 mc2 (Hp & Hn2 & Hi). cbn [nb] in Hn2, Hi.
        split; [exact Hp|]. split; [lia|].
        pose proof (arith_mono p2 (Z.max p1 p2) (Z.of_nat (nb kf) - Z.of_nat (nb k))
                      (Z.of_nat (nb kf) - Z.of_nat (S (nb k'))) Hp2 ltac:(lia) ltac:(lia) ltac:(lia)).
        rewrite Nat2Z.inj_succ in *. lia.
      - (* seq *)
        rewrite cbnd_seq in Hb.
        destruct (cbnd e fuel c1) as [[s1 p1]|] eqn:E1; [|discriminate].
        destruct (cbnd e fuel c2) as [[s2 p2]|] eqn:E2; [|discriminate]. inversion Hb; subst.
        pose proof (cbnd_nonneg _ _ _ _ _ E1) as [Hs1 Hp1]. pose proof (cbnd_nonneg _ _ _ _ _ E2) as [Hs2 Hp2].
        eapply exec.seq with (mid := fun k' t' m' l' mc' => mid k' t' m' l' mc' /\ (nb k <= nb k')%nat /\
          instructions mc' <= instructions mc + s1 + p1 * (Z.of_nat (nb k') - Z.of_nat (nb k))).
        + eapply IH1. exact E1.
        + intros k' t' m' l' mc' (Hm & Hn & Hi).
          eapply exec.weaken; [eapply IH2; [exact Hm|exact E2]|].
          cbv beta. intros kf t2 m2 l2 mc2 (Hp & Hn2 & Hi2).
          split; [exact Hp|]. split; [lia|].
          exact (arith_seq _ _ _ _ _ _ _ (Z.of_nat (nb k)) (Z.of_nat (nb k')) (Z.of_nat (nb kf)) Hp1 Hp2 ltac:(lia) ltac:(lia) Hi Hi2).
      - (* while_false *)
        rewrite cbnd_while in Hb.
        destruct (cbnd e fuel c) as [[s1 p1]|] eqn:E1; [|discriminate]. inversion Hb; subst.
        pose proof (cbnd_nonneg _ _ _ _ _ E1) as [Hs1 Hp1].
        pose proof (eval_expr_cost _ _ _ _ _ _ _ _ H) as Hc. pose proof (nb_eval _ _ _ _ _ _ _ _ H) as Hn.
        pose proof (cost_loop_false_le isRegStr "" (Some "") mc') as Hs.
        pose proof (ecost_nonneg ex) as HE.
        pose proof (Z.mul_nonneg_nonneg (ecost ex + 4 + s1 + p1) (Z.of_nat (nb (leak_bool false :: k')) - Z.of_nat (nb k))
                      ltac:(lia) ltac:(cbn [nb]; lia)).
        econstructor; [exact H|exact H0|]. split; [assumption|]. split; [cbn [nb]; lia|]. cbn [nb] in *. lia.
      - (* while_true *)
        pose proof Hb as Hb0.
        rewrite cbnd_while in Hb.
        destruct (cbnd e fuel c) as [[s1 p1]|] eqn:E1; [|discriminate]. inversion Hb; subst.
        pose proof (cbnd_nonneg _ _ _ _ _ E1) as [Hs1 Hp1].
        pose proof (eval_expr_cost _ _ _ _ _ _ _ _ H) as Hc. pose proof (nb_eval _ _ _ _ _ _ _ _ H) as Hn.
        pose proof (ecost_nonneg ex) as HE.
        eapply exec.while_true with (mid := fun k'' t' m' l' mc'' => mid k'' t' m' l' mc'' /\
           (nb (leak_bool true :: k') <= nb k'')%nat /\
           instructions mc'' <= instructions mc' + s1 + p1 * (Z.of_nat (nb k'') - Z.of_nat (nb (leak_bool true :: k')))).
        + exact H.
        + exact H0.
        + eapply IH1. exact E1.
        + intros k'' t' m' l' mc'' (Hm & Hn1 & Hi).
          eapply exec.weaken; [eapply IH2; [exact Hm|exact Hb0]|].
          cbv beta. intros kf t2 m2 l2 mc2 (Hp & Hn2 & Hi2).
          split; [exact Hp|]. cbn [nb] in Hn1. split; [lia|].
          pose proof (cost_loop_true_le isRegStr "" (Some "") mc'') as Hlt.
          rewrite ?nb_cons_bool in *; rewrite ?Nat2Z.inj_succ in *.
          eapply (arith_while (ecost ex) s1 p1 (instructions mc) (instructions mc') (instructions mc'')
                    (instructions (cost_loop_true isRegStr "" (Some "") mc'')) (instructions mc2)
                    (Z.of_nat (nb k)) (Z.of_nat (nb k')) (Z.of_nat (nb k'')) (Z.of_nat (nb kf)));
            try assumption; try lia.
      - (* call *)
        rewrite cbnd_call in Hb.
        destruct fuel as [|fu]; [discriminate|].
        rewrite H in Hb.
        destruct (cbnd e fu fbody) as [[s p]|] eqn:E1; [|discriminate]. inversion Hb; subst.
        pose proof (cbnd_nonneg _ _ _ _ _ E1) as [Hs1 Hp1].
        pose proof (eval_call_args_cost _ _ _ _ _ _ _ _ H0) as Hc. pose proof (nb_eval_args _ _ _ _ _ _ _ _ H0) as Hn.
        eapply exec.call with (mid := fun k'' t' m' l' mc'' => mid k'' t' m' l' mc'' /\
           (nb (leak_unit :: k') <= nb k'')%nat /\
           instructions mc'' <= instructions mc' + s + Pb * (Z.of_nat (nb k'') - Z.of_nat (nb (leak_unit :: k')))).
        + exact H.
        + exact H0.
        + exact H1.
        + eapply IH. exact E1.
        + intros k'' t' m' st1 mc'' (Hm & Hn1 & Hi).
          destruct (H3 _ _ _ _ _ Hm) as (retvs & Hr & l' & Hp & Hpost).
          exists retvs. split; [exact Hr|]. exists l'. split; [exact Hp|].
          pose proof (cost_call_le PreSpill mc'') as Hcc.
          cbn [nb] in Hn1, Hi.
          pose proof (arith_mono Pb Pb (Z.of_nat (nb k'') - Z.of_nat (nb k)) (Z.of_nat (nb k'') - Z.of_nat (nb k'))
                        Hp1 ltac:(lia) ltac:(lia) ltac:(lia)).
          split; [exact Hpost|]. split; [lia|]. lia.
      - (* interact *)
        rewrite cbnd_interact in Hb; discriminate.
    Qed.
    (** Même énoncé pour un appel de fonction : la borne est celle du corps de [fname]. *)
    Lemma cost_call (e : env) fname k t m args mc post :
      call e fname k t m args mc post ->
      forall fuel Sb Pb,
        (match map.get e fname with Some (_, _, body) => cbnd e fuel body | None => None end) = Some (Sb, Pb) ->
        call e fname k t m args mc (fun k' t' m' rets mc' =>
          post k' t' m' rets mc' /\ (nb k <= nb k')%nat /\
          instructions mc' <= instructions mc + Sb + Pb * (Z.of_nat (nb k') - Z.of_nat (nb k))).
    Proof.
      unfold call. intros (an & rn & body & Hget & l & Hz & Hex) fuel Sb Pb Hb.
      assert (Hget' : map.get e fname = Some (an, rn, body)) by exact Hget. rewrite Hget' in Hb.
      exists an, rn, body. split; [exact Hget|]. exists l. split; [exact Hz|].
      eapply exec.weaken; [eapply cost_exec; [exact Hex|exact Hb]|].
      cbv beta. intros k' t' m' l' mc' ((rets & Hr & Hp) & Hn & Hi).
      exists rets. split; [exact Hr|]. auto.
    Qed.
  End Exec.
End WithParams.

(** Tactique de calcul de [nb] sur les préfixes de trace construits par [close_trace]. *)
Ltac solve_nb :=
  repeat first [rewrite nb_app | rewrite nb_leak_binop | rewrite nb_leak_op1 | progress cbn [nb]];
  lia.
