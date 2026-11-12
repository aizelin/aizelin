Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Import Syntax BinInt String List.ListNotations.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope list_scope.

(** Appel système du processus [p] : [cbase] = tableau des contextes (36 mots par processus, disposition
    de [trap_entry]), [qbase] = tableau des files ([cap + 1] mots chacune), [tdom], [tsrc], [tdst] =
    tables de configuration, [ne] = nombre d'endpoints.  Numéro 1 (a7) : send(e = a0, a1) ; numéro 2 :
    recv(e = a0), le message arrive dans a1.  Tout autre cas : sans effet. *)
Definition syscall := func! (cbase, p, qbase, tdom, tsrc, tdst, ne, cap) {
  c = cbase + $144 * p;
  sysno = load4(c + $68);
  e = load4(c + $40);
  v = load4(c + $44);
  if sysno == $1 {
    if e < ne {
      d = load4(tdom + $4 * p);
      s = load4(tsrc + $4 * e);
      if s == d {
        unpack! r = send(qbase + e * ($4 * (cap + $1)), cap, v)
      }
    }
  } else if sysno == $2 {
    if e < ne {
      d = load4(tdom + $4 * p);
      s = load4(tdst + $4 * e);
      if s == d {
        unpack! ok, msg = recv(qbase + e * ($4 * (cap + $1)));
        if ok {
          store4(c + $44, msg)
        }
      }
    }
  }
}.

(** Gestionnaire de trap : avance [mepc] de 4, traite l'appel système, passe au processus suivant
    (tourniquet) et renvoie son contexte. *)
Definition kernel_trap := func! (cur, cbase, qbase, tdom, tsrc, tdst, ne, cap) ~> nextctx {
  p = load4(cur);
  np = load4(cur + $4);
  c = cbase + $144 * p;
  pc = load4(c + $128);
  store4(c + $128, pc + $4);
  syscall(cbase, p, qbase, tdom, tsrc, tdst, ne, cap);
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
Require Import KSend KRecv KCost KArr AbsKernel.
From Stdlib Require Import List ZArith Lia.
Import ListNotations.

Section WithParameters.
  Local Notation word := (bits 32).
  Context {mem: map.map word Byte.byte} {mem_ok: map.ok mem}.
  Context {pick_sp: PickSp}.

  Definition W2N (w : word) : nat := Z.to_nat (Zmod.unsigned w).
  Definition N2W (n : nat) : word := bits.of_Z 32 (Z.of_nat n).

  (** Une file est (messages, mots libres). *)
  Definition q_el (a : word) (uf : list word * list word) : mem -> Prop := queue a (fst uf) (snd uf).

  (** Mémoire du noyau, sans le numéro du processus courant. *)
  Definition KArrs (cbase qbase tdom tsrc tdst : word) (cap : nat)
             (ctxs : list word) (qs : list (list word * list word))
             (doms srcs dsts : list word) : mem -> Prop :=
    sep (array scalar32 (bits.of_Z 32 4) cbase ctxs)
    (sep (array q_el (bits.of_Z 32 (4 * (Z.of_nat cap + 1))) qbase qs)
    (sep (array scalar32 (bits.of_Z 32 4) tdom doms)
    (sep (array scalar32 (bits.of_Z 32 4) tsrc srcs)
         (array scalar32 (bits.of_Z 32 4) tdst dsts)))).

  (** Vue abstraite (valeurs = mots) : l'état local du processus p est le mot a1 (indice 11) de son
      contexte. *)
  Definition absOf (ctxs : list word) (qs : list (list word * list word)) : @State word :=
    mkState (fun p => nth (36 * p + 11) ctxs (bits.of_Z 32 0)) (fun e => fst (nth e qs ([], []))).

  (** L'action du processus [p] : a7 (indice 17) = numéro d'appel, a0 (indice 10) = endpoint. *)
  Definition decode (ctxs : list word) (p : nat) (ne : nat) : @Action word :=
    let sysno := nth (36 * p + 17) ctxs (bits.of_Z 32 0) in
    let e := W2N (nth (36 * p + 10) ctxs (bits.of_Z 32 0)) in
    if andb (Z.eqb (Zmod.unsigned sysno) 1) (Nat.ltb e ne) then Act p (Send e)
    else if andb (Z.eqb (Zmod.unsigned sysno) 2) (Nat.ltb e ne) then Act p (Recv e)
    else Act p (Compute (fun v => v)).

  Definition agree_abs (np ne : nat) (S1 S2 : @State word) : Prop :=
    (forall p, (p < np)%nat -> locals S1 p = locals S2 p) /\
    (forall e, (e < ne)%nat -> mbox S1 e = mbox S2 e).

  (** Relation entre les contextes avant et après [syscall] : même longueur, et seules les cases [a1]
      (indice 11 du bloc de chaque processus) peuvent changer (le paramètre [p] est inutilisé). *)
  Definition ctxs_rel (p : nat) (ctxs ctxs' : list word) : Prop :=
    length ctxs' = length ctxs /\
    forall i, (i < length ctxs)%nat -> (i mod 36 <> 11)%nat ->
      nth i ctxs' (bits.of_Z 32 0) = nth i ctxs (bits.of_Z 32 0).

  (** Relation entre les contextes avant et après [kernel_trap] : seules les cases [a1] (indice 11) et le [pc]
      sauvé du processus [p] (indice 32) peuvent changer, et ce [pc] avance de 4.  C'est ce qui garantit que le
      mot [ksp] (indice 35) de chaque contexte survit au noyau, et que le processus reprend 4 octets après son
      [ecall]. *)
  Definition ctxs_trap (p : nat) (ctxs ctxs' : list word) : Prop :=
    length ctxs' = length ctxs /\
    (forall i, (i < length ctxs)%nat -> (i mod 36 <> 11)%nat -> i <> (36 * p + 32)%nat ->
      nth i ctxs' (bits.of_Z 32 0) = nth i ctxs (bits.of_Z 32 0)) /\
    nth (36 * p + 32) ctxs' (bits.of_Z 32 0) = Zmod.add (nth (36 * p + 32) ctxs (bits.of_Z 32 0)) (bits.of_Z 32 4).

  Lemma ctxs_rel_refl p ctxs : ctxs_rel p ctxs ctxs.
  Proof. exact (conj eq_refl (fun _ _ _ => eq_refl)). Qed.

  Global Instance spec_of_syscall : spec_of "syscall" :=
    fnspec! "syscall" cbase p qbase tdom tsrc tdst ne cap /
      (ctxs : list word) (qs : list (list word * list word))
      (doms srcs dsts : list word) (pn npn nen capn : nat) R,
    { requires k t m :=
        m =* KArrs cbase qbase tdom tsrc tdst capn ctxs qs doms srcs dsts * R /\
        p = N2W pn /\ ne = N2W nen /\ cap = N2W capn /\
        (pn < npn)%nat /\ length ctxs = (36 * npn)%nat /\ length qs = nen /\
        length doms = npn /\ length srcs = nen /\ length dsts = nen /\
        (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) /\
        Z.of_nat (npn + nen + capn)%nat < 2 ^ 20;
      ensures K T M :=
        T = t /\ (exists k', K = k' ++ k /\ (nb k' <= 8 + capn)%nat) /\
        exists ctxs' qs',
          M =* KArrs cbase qbase tdom tsrc tdst capn ctxs' qs' doms srcs dsts * R /\
          ctxs_rel pn ctxs ctxs' /\ length qs' = nen /\
          (forall uf, In uf qs' -> (length (fst uf) + length (snd uf) = capn)%nat) /\
          agree_abs npn nen (absOf ctxs' qs')
                    (step (fun p => W2N (nth p doms (bits.of_Z 32 0)))
                          (fun e => W2N (nth e srcs (bits.of_Z 32 0)))
                          (fun e => W2N (nth e dsts (bits.of_Z 32 0))) capn
                          (absOf ctxs qs) (decode ctxs pn nen)) }.

  Lemma N2W_W2N (w : word) : N2W (W2N w) = w.
  Proof.
    unfold N2W, W2N.
    pose proof (bits.unsigned_range w ltac:(lia)) as R.
    rewrite Z2Nat.id by lia. apply Zmod.of_Z_unsigned.
  Qed.

  Lemma W2N_N2W n : (Z.of_nat n < 2 ^ 32) -> W2N (N2W n) = n.
  Proof.
    intros H. unfold N2W, W2N. rewrite Zmod.unsigned_of_Z, Z.mod_small by lia. apply Nat2Z.id.
  Qed.

  Lemma ctx_addr cbase (pn : nat) (k : nat) (z : Z) :
    4 * Z.of_nat k = z ->
    addr_at (bits.of_Z 32 4) cbase (36 * pn + k) = (cbase + 144 * N2W pn + bits.of_Z 32 z)%Zmod.
  Proof.
    intros <-. unfold addr_at, N2W. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul.
    change (Zmod.unsigned (bits.of_Z 32 4)) with 4. ring.
  Qed.

  Lemma length_setn {A} (n : nat) (v : A) xs : (n < length xs)%nat -> length (setn n v xs) = length xs.
  Proof.
    intros H. unfold setn. rewrite length_app. cbn [length]. rewrite length_firstn, length_skipn. lia.
  Qed.

  Lemma nth_setn_same {A} (n : nat) (v d : A) xs : (n < length xs)%nat -> nth n (setn n v xs) d = v.
  Proof.
    intros H. unfold setn. rewrite app_nth2 by (rewrite length_firstn; lia).
    rewrite length_firstn. replace (n - Nat.min n (length xs))%nat with 0%nat by lia. reflexivity.
  Qed.

  Lemma nth_setn_other {A} (n m : nat) (v d : A) xs : (n < length xs)%nat -> m <> n -> nth m (setn n v xs) d = nth m xs d.
  Proof.
    intros H Hne. unfold setn.
    destruct (Nat.lt_ge_cases m n) as [Hlt|Hge].
    - rewrite app_nth1 by (rewrite length_firstn; lia).
      rewrite nth_firstn. destruct (Nat.ltb_spec m n); [reflexivity|lia].
    - rewrite app_nth2 by (rewrite length_firstn; lia). rewrite length_firstn.
      replace (m - Nat.min n (length xs))%nat with (m - n)%nat by lia.
      destruct (m - n)%nat as [|j] eqn:Ej; [lia|]. cbn [nth].
      rewrite nth_skipn. f_equal. lia.
  Qed.

  Lemma ctxs_rel_setn11 p pn x ctxs : (36 * pn + 11 < length ctxs)%nat -> ctxs_rel p ctxs (setn (36 * pn + 11) x ctxs).
  Proof.
    intros H. split; [apply length_setn; exact H|].
    intros i Hi Hm. apply nth_setn_other; [exact H|]. intros E. apply Hm. subst i.
    replace (36 * pn + 11)%nat with (11 + pn * 36)%nat by lia.
    first [rewrite Nat.Div0.mod_add | rewrite Nat.mod_add by lia]. reflexivity.
  Qed.

  Lemma ctxs_trap_of p v ctxs ctxs2 :
    ctxs_rel p (setn (36 * p + 32) v ctxs) ctxs2 -> (36 * p + 32 < length ctxs)%nat ->
    v = Zmod.add (nth (36 * p + 32) ctxs (bits.of_Z 32 0)) (bits.of_Z 32 4) -> ctxs_trap p ctxs ctxs2.
  Proof.
    intros (Hl & Hu) H Hv. refine (conj _ (conj _ _)).
    - rewrite Hl; apply length_setn; exact H.
    - intros i Hi Hm Hp. rewrite Hu; [apply nth_setn_other; [exact H|exact Hp] | rewrite length_setn by exact H; exact Hi | exact Hm].
    - assert (Hm32 : ((36 * p + 32) mod 36 <> 11)%nat).
      { replace (36 * p + 32)%nat with (32 + p * 36)%nat by lia.
        first [rewrite Nat.Div0.mod_add | rewrite Nat.mod_add by lia]. cbn. lia. }
      rewrite Hu; [| rewrite length_setn by exact H; exact H | exact Hm32].
      rewrite nth_setn_same by exact H. exact Hv.
  Qed.

  Section Pure.
    Variables (dom src dst : nat -> nat) (cap : nat).
    Local Notation stp := (step dom src dst cap).

    Lemma agree_refl np ne (S1 : @State word) : agree_abs np ne S1 S1.
    Proof. split; intros; reflexivity. Qed.

    Lemma agree_compute_id np ne (S1 : @State word) p :
      agree_abs np ne S1 (stp S1 (Act p (Compute (fun v => v)))).
    Proof.
      split; [|intros; reflexivity]. intros q Hq. cbn [step locals]. unfold upd.
      destruct (Nat.eqb_spec q p); [subst; reflexivity|reflexivity].
    Qed.

    Lemma step_send_refused (S1 : @State word) p e :
      (Nat.eqb (src e) (dom p) = false) \/ (Nat.ltb (length (mbox S1 e)) cap = false) ->
      stp S1 (Act p (Send e)) = S1.
    Proof.
      intros [H|H]; cbn [step]; rewrite ?H; [reflexivity|].
      destruct (Nat.eqb (src e) (dom p)); rewrite ?H; reflexivity.
    Qed.

    Lemma step_recv_refused (S1 : @State word) p e :
      (Nat.eqb (dst e) (dom p) = false) \/ (mbox S1 e = []) -> stp S1 (Act p (Recv e)) = S1.
    Proof.
      intros [H|H]; cbn [step]; rewrite ?H; [reflexivity|].
      destruct (Nat.eqb (dst e) (dom p)); rewrite ?H; reflexivity.
    Qed.
  End Pure.

  Lemma setn_nth_self {A} (d : A) n xs : (n < length xs)%nat -> setn n (nth n xs d) xs = xs.
  Proof. intros H. unfold setn. symmetry. apply (KArr.split_nth d n xs H). Qed.

  Lemma In_setn {A} (n : nat) (v : A) xs x : In x (setn n v xs) -> x = v \/ In x xs.
  Proof.
    unfold setn. rewrite in_app_iff. intros [H|[H|H]].
    - right. rewrite <-(firstn_skipn n xs). apply in_app_iff. left. exact H.
    - left. symmetry. exact H.
    - right. rewrite <-(firstn_skipn (S n) xs). apply in_app_iff. right. exact H.
  Qed.

  Section Pure2.
    Variables (dom src dst : nat -> nat) (cap : nat).
    Local Notation stp := (step dom src dst cap).

    Lemma agree_send_ok np ne (ctxs : list word) (qs : list (list word * list word)) p e u' f' :
      (e < length qs)%nat -> (e < ne)%nat ->
      Nat.eqb (src e) (dom p) = true ->
      Nat.ltb (length (fst (nth e qs ([], [])))) cap = true ->
      u' = fst (nth e qs ([], [])) ++ [nth (36 * p + 11) ctxs (bits.of_Z 32 0)] ->
      agree_abs np ne (absOf ctxs (setn e (u', f') qs)) (stp (absOf ctxs qs) (Act p (Send e))).
    Proof.
      intros He1 He2 Hs Hl Hu. cbn [step]. cbn [absOf mbox locals] in *. rewrite Hs, Hl.
      split; [intros; reflexivity|]. intros e' Hne'. cbn [mbox absOf]. unfold upd.
      destruct (Nat.eqb_spec e' e) as [->|Hne].
      - rewrite nth_setn_same by exact He1. cbn [fst]. rewrite Hu. reflexivity.
      - rewrite nth_setn_other by (try exact He1; exact Hne). reflexivity.
    Qed.

    Lemma agree_recv_ok np ne (ctxs ctxs' : list word) (qs : list (list word * list word)) p e x rest f' :
      (e < length qs)%nat -> (e < ne)%nat -> (p < np)%nat ->
      Nat.eqb (dst e) (dom p) = true ->
      fst (nth e qs ([], [])) = x :: rest ->
      (forall q, (q < np)%nat -> nth (36 * q + 11) ctxs' (bits.of_Z 32 0) =
                  if Nat.eqb q p then x else nth (36 * q + 11) ctxs (bits.of_Z 32 0)) ->
      agree_abs np ne (absOf ctxs' (setn e (rest, f') qs)) (stp (absOf ctxs qs) (Act p (Recv e))).
    Proof.
      intros He1 He2 Hp Hd Hx Hc. cbn [step]. rewrite Hd. cbn [absOf mbox] in *. rewrite Hx.
      split.
      - intros q Hq. cbn [locals absOf]. rewrite (Hc q Hq). unfold upd.
        destruct (Nat.eqb_spec q p); reflexivity.
      - intros e' Hne'. cbn [mbox absOf]. unfold upd. destruct (Nat.eqb_spec e' e) as [->|Hne].
        + rewrite nth_setn_same by exact He1. reflexivity.
        + rewrite nth_setn_other by (try exact He1; exact Hne). reflexivity.
    Qed.
  End Pure2.

  Lemma decode_send ctxs pn nen :
    Zmod.unsigned (nth (36 * pn + 17) ctxs (bits.of_Z 32 0)) = 1 ->
    (W2N (nth (36 * pn + 10) ctxs (bits.of_Z 32 0)) < nen)%nat ->
    decode ctxs pn nen = Act pn (Send (W2N (nth (36 * pn + 10) ctxs (bits.of_Z 32 0)))).
  Proof.
    intros H1 H2. unfold decode. cbv zeta. rewrite H1. cbn [Z.eqb].
    destruct (Nat.ltb_spec (W2N (nth (36 * pn + 10) ctxs (bits.of_Z 32 0))) nen); [reflexivity|lia].
  Qed.

  Lemma decode_recv ctxs pn nen :
    Zmod.unsigned (nth (36 * pn + 17) ctxs (bits.of_Z 32 0)) = 2 ->
    (W2N (nth (36 * pn + 10) ctxs (bits.of_Z 32 0)) < nen)%nat ->
    decode ctxs pn nen = Act pn (Recv (W2N (nth (36 * pn + 10) ctxs (bits.of_Z 32 0)))).
  Proof.
    intros H1 H2. unfold decode. cbv zeta. rewrite H1. cbn [Z.eqb].
    destruct (Nat.ltb_spec (W2N (nth (36 * pn + 10) ctxs (bits.of_Z 32 0))) nen); [|lia].
    reflexivity.
  Qed.

  Lemma decode_other ctxs pn nen :
    (Zmod.unsigned (nth (36 * pn + 17) ctxs (bits.of_Z 32 0)) <> 1 /\ Zmod.unsigned (nth (36 * pn + 17) ctxs (bits.of_Z 32 0)) <> 2)
    \/ ~ (W2N (nth (36 * pn + 10) ctxs (bits.of_Z 32 0)) < nen)%nat ->
    decode ctxs pn nen = Act pn (Compute (fun v => v)).
  Proof.
    intros H. unfold decode. cbv zeta.
    destruct (Z.eqb_spec (Zmod.unsigned (nth (36 * pn + 17) ctxs (bits.of_Z 32 0))) 1) as [E1|E1];
    destruct (Z.eqb_spec (Zmod.unsigned (nth (36 * pn + 17) ctxs (bits.of_Z 32 0))) 2) as [E2|E2];
    destruct (Nat.ltb_spec (W2N (nth (36 * pn + 10) ctxs (bits.of_Z 32 0))) nen); cbn [andb]; try reflexivity;
    exfalso; destruct H as [[? ?]|?]; try lia; try contradiction.
  Qed.

  Lemma tab_addr base (n : nat) : addr_at (bits.of_Z 32 4) base n = (base + 4 * N2W n)%Zmod.
  Proof.
    unfold addr_at, N2W. change (Zmod.unsigned (bits.of_Z 32 4)) with 4. ring.
  Qed.

  Lemma q_addr qbase (capn n : nat) :
    (Z.of_nat capn < 2 ^ 20) ->
    addr_at (bits.of_Z 32 (4 * (Z.of_nat capn + 1))) qbase n = (qbase + N2W n * (4 * (N2W capn + Zmod.of_Z (2 ^ 32) 1)))%Zmod.
  Proof.
    intros H. unfold addr_at, N2W. rewrite Zmod.unsigned_of_Z, Z.mod_small by lia.
    ring.
  Qed.

  Lemma cond_eq (w : word) (n : Z) :
    0 <= n < 2 ^ 32 ->
    (Zmod.unsigned (if Zmod.eqb w (Zmod.of_Z (2 ^ 32) n) then (1%Zmod : word) else (0%Zmod : word)) <> 0 <-> Zmod.unsigned w = n).
  Proof.
    intros Hn. destruct (Zmod.eqb w (Zmod.of_Z (2 ^ 32) n)) eqn:E.
    - apply Zmod.eqb_eq in E. subst w. rewrite Zmod.unsigned_of_Z, Z.mod_small by lia.
      change (Zmod.unsigned (1%Zmod : word)) with 1. split; [auto|intros _; lia].
    - assert (Hne: w <> Zmod.of_Z (2 ^ 32) n) by (intros ->; rewrite Zmod.eqb_refl in E; discriminate).
      change (Zmod.unsigned (0%Zmod : word)) with 0. split; [intros H; lia|].
      intros H. exfalso. apply Hne. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_of_Z, Z.mod_small by lia. exact H.
  Qed.

  Lemma cond_eqw (a b : word) :
    (Zmod.unsigned (if Zmod.eqb a b then (1%Zmod : word) else (0%Zmod : word)) <> 0 <-> a = b).
  Proof.
    destruct (Zmod.eqb a b) eqn:E.
    - apply Zmod.eqb_eq in E. subst. change (Zmod.unsigned (1%Zmod : word)) with 1. split; [auto|intros _; lia].
    - change (Zmod.unsigned (0%Zmod : word)) with 0. split; [intros; lia|].
      intros ->. rewrite Zmod.eqb_refl in E. discriminate.
  Qed.

  Lemma cond_ltu (a b : word) :
    (Zmod.unsigned (if Zmod.unsigned a <? Zmod.unsigned b then (1%Zmod : word) else (0%Zmod : word)) <> 0 <-> Zmod.unsigned a < Zmod.unsigned b).
  Proof.
    destruct (Z.ltb_spec (Zmod.unsigned a) (Zmod.unsigned b)).
    - change (Zmod.unsigned (1%Zmod : word)) with 1. split; [auto|intros _; lia].
    - change (Zmod.unsigned (0%Zmod : word)) with 0. split; [intros; lia|intros; lia].
  Qed.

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

  Lemma W2N_inj (a b : word) : W2N a = W2N b -> a = b.
  Proof.
    unfold W2N. intros H.
    pose proof (bits.unsigned_range a ltac:(lia)) as Ra. pose proof (bits.unsigned_range b ltac:(lia)) as Rb.
    apply Zmod.unsigned_inj. lia.
  Qed.

  (** Incrément du processus courant : [p+1], ramené à 0 quand il atteint [np]. *)
  Lemma W2N_Z (a : word) : Z.of_nat (W2N a) = Zmod.unsigned a.
  Proof.
    unfold W2N. pose proof (bits.unsigned_range a ltac:(lia)). rewrite Z2Nat.id; lia.
  Qed.

  Lemma unsigned_N2W n : Zmod.unsigned (N2W n) = Z.of_nat n mod 2^32.
  Proof. unfold N2W. rewrite Zmod.unsigned_of_Z. reflexivity. Qed.

  Lemma unsigned_inc (a : word) :
    Zmod.unsigned (a + Zmod.of_Z (2^32) 1)%Zmod = (Zmod.unsigned a + 1) mod 2^32.
  Proof.
    first [rewrite Zmod.unsigned_add | rewrite bits.unsigned_add].
    rewrite Zmod.unsigned_of_Z. rewrite (Z.mod_small 1 (2^32)) by lia. reflexivity.
  Qed.

  Lemma inc_eq_iff (curp : word) npn :
    (W2N curp < npn)%nat -> (Z.of_nat npn < 2^32) ->
    ((curp + Zmod.of_Z (2^32) 1)%Zmod = N2W npn <-> (W2N curp + 1)%nat = npn).
  Proof.
    intros H1 H2. split; intros H.
    - pose proof (f_equal Zmod.unsigned H) as E.
      rewrite unsigned_inc, unsigned_N2W in E.
      pose proof (W2N_Z curp). pose proof (bits.unsigned_range curp ltac:(lia)).
      rewrite (Z.mod_small (Z.of_nat npn) (2^32)) in E by lia.
      rewrite (Z.mod_small (Zmod.unsigned curp + 1) (2^32)) in E by lia.
      lia.
    - subst npn. apply Zmod.unsigned_inj. rewrite unsigned_inc, unsigned_N2W.
      rewrite Nat2Z.inj_add, W2N_Z. reflexivity.
  Qed.

  Lemma next_wrap (curp : word) npn :
    (W2N curp < npn)%nat -> (Z.of_nat npn < 2^32) ->
    (curp + Zmod.of_Z (2^32) 1)%Zmod = N2W npn ->
    N2W ((W2N curp + 1) mod npn) = Zmod.of_Z (2^32) 0.
  Proof.
    intros H1 H2 H3. apply (inc_eq_iff curp npn H1 H2) in H3. rewrite H3.
    rewrite Nat.Div0.mod_same. reflexivity.
  Qed.

  Lemma next_nowrap (curp : word) npn :
    (W2N curp < npn)%nat -> (Z.of_nat npn < 2^32) ->
    (curp + Zmod.of_Z (2^32) 1)%Zmod <> N2W npn ->
    N2W ((W2N curp + 1) mod npn) = (curp + Zmod.of_Z (2^32) 1)%Zmod.
  Proof.
    intros H1 H2 H3.
    assert (Hn: (W2N curp + 1)%nat <> npn) by (intro E; apply H3; apply (inc_eq_iff curp npn H1 H2); exact E).
    rewrite Nat.mod_small by lia.
    apply Zmod.unsigned_inj. rewrite unsigned_inc, unsigned_N2W.
    rewrite Nat2Z.inj_add, W2N_Z. reflexivity.
  Qed.

  Lemma agree_trans np ne (S1 S2 S3 : @State word) :
    agree_abs np ne S1 S2 -> agree_abs np ne S2 S3 -> agree_abs np ne S1 S3.
  Proof.
    intros [A B] [C D]. split; intros; [rewrite A, C|rewrite B, D]; auto.
  Qed.

  Definition valid_act np ne (a : @Action word) : Prop :=
    match a with
    | Act p (Compute _) => (p < np)%nat
    | Act p (Send e) => (p < np)%nat /\ (e < ne)%nat
    | Act p (Recv e) => (p < np)%nat /\ (e < ne)%nat
    end.

  Lemma decode_valid ctxs pn np ne : (pn < np)%nat -> valid_act np ne (decode ctxs pn ne).
  Proof.
    intros H. unfold decode. cbv zeta.
    destruct (andb (Z.eqb (Zmod.unsigned (nth (36 * pn + 17) ctxs (bits.of_Z 32 0))) 1)
                   (Nat.ltb (W2N (nth (36 * pn + 10) ctxs (bits.of_Z 32 0))) ne)) eqn:H1.
    - apply andb_prop in H1 as [_ H2]. apply Nat.ltb_lt in H2. cbn. split; [exact H|exact H2].
    - destruct (andb (Z.eqb (Zmod.unsigned (nth (36 * pn + 17) ctxs (bits.of_Z 32 0))) 2)
                     (Nat.ltb (W2N (nth (36 * pn + 10) ctxs (bits.of_Z 32 0))) ne)) eqn:H2.
      + apply andb_prop in H2 as [_ H3]. apply Nat.ltb_lt in H3. cbn. split; [exact H|exact H3].
      + cbn. exact H.
  Qed.


  Section Pure3.
    Variables (dom src dst : nat -> nat) (cap : nat).
    Local Notation stp := (step dom src dst cap).

    Lemma step_congr np ne (S1 S2 : @State word) a :
      agree_abs np ne S1 S2 -> valid_act np ne a -> agree_abs np ne (stp S1 a) (stp S2 a).
    Proof.
      intros [A B] Hv. destruct a as [p [f|e|e]]; cbn [valid_act] in Hv; cbn [step].
      - split; [|intros; cbn; apply B; auto]. intros q Hq. cbn [locals]. unfold upd.
        destruct (Nat.eqb_spec q p); [subst; rewrite (A p Hv); reflexivity|apply A; exact Hq].
      - destruct Hv as [Hp He]. rewrite (B e He).
        destruct (Nat.eqb (src e) (dom p)); [|split; assumption].
        destruct (Nat.ltb (length (mbox S2 e)) cap); [|split; assumption].
        split.
        + intros q Hq. cbn [locals]. apply A. exact Hq.
        + intros e' He'. cbn [mbox]. unfold upd. destruct (Nat.eqb_spec e' e) as [->|Hn]; [rewrite (A p Hp); reflexivity|apply B; exact He'].
      - destruct Hv as [Hp He]. rewrite (B e He).
        destruct (Nat.eqb (dst e) (dom p)); [|split; assumption].
        destruct (mbox S2 e) as [|m r]; [split; assumption|].
        split.
        + intros q Hq. cbn [locals]. unfold upd. destruct (Nat.eqb_spec q p); [reflexivity|apply A; exact Hq].
        + intros e' He'. cbn [mbox]. unfold upd. destruct (Nat.eqb_spec e' e); [reflexivity|apply B; exact He'].
    Qed.
  End Pure3.

  Lemma nextctx_eq (cbase : word) n :
    (cbase + 144 * N2W n)%Zmod = (cbase + Zmod.of_Z (2^32) (144 * Z.of_nat n))%Zmod.
  Proof. unfold N2W. rewrite Zmod.of_Z_mul. reflexivity. Qed.

  Lemma decode_setn_pc ctxs pn nen v :
    (36 * pn + 32 < length ctxs)%nat ->
    decode (setn (36 * pn + 32) v ctxs) pn nen = decode ctxs pn nen.
  Proof.
    intros H. unfold decode. cbv zeta. rewrite !nth_setn_other by lia. reflexivity.
  Qed.

  Lemma absOf_setn_pc npn nen ctxs qs pn v :
    (pn < npn)%nat -> length ctxs = (36 * npn)%nat ->
    agree_abs npn nen (absOf (setn (36 * pn + 32) v ctxs) qs) (absOf ctxs qs).
  Proof.
    intros H Hl. split; [|intros; reflexivity]. intros q Hq. cbn [absOf locals].
    rewrite nth_setn_other; [reflexivity|lia|lia].
  Qed.

  Lemma agree_final (dom src dst : nat -> nat) (cap : nat) np ne ctxs qs ctxs2 qs2 pn v :
    (pn < np)%nat -> length ctxs = (36 * np)%nat -> (36 * pn + 32 < length ctxs)%nat ->
    agree_abs np ne (absOf ctxs2 qs2)
      (step dom src dst cap (absOf (setn (36 * pn + 32) v ctxs) qs) (decode (setn (36 * pn + 32) v ctxs) pn ne)) ->
    agree_abs np ne (absOf ctxs2 qs2) (step dom src dst cap (absOf ctxs qs) (decode ctxs pn ne)).
  Proof.
    intros H1 H2 H3 H4. rewrite decode_setn_pc in H4 by exact H3.
    eapply agree_trans; [exact H4|].
    apply step_congr; [apply absOf_setn_pc; assumption | apply decode_valid; exact H1].
  Qed.

  Lemma syscall_ok : program_logic_goal_for_function! syscall.
  Proof.
    repeat straightline.
    subst p. unfold KArrs in *.
    assert (Hp32: 2 ^ 32 = 4294967296) by reflexivity.
    assert (Hp31: 2 ^ 31 = 2147483648) by reflexivity.
    assert (Hp20: 2 ^ 20 = 1048576) by reflexivity.
    assert (Hpn: (36 * pn + 17 < length ctxs)%nat) by lia.
    eassert (Hm2: (sep (array scalar32 (bits.of_Z 32 4) cbase ctxs) _) m) by ecancel_assumption.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * pn + 17) ctxs _ m Hpn Hm2)
      as (Rest2 & Hc2 & Hb2).
    rewrite (ctx_addr cbase pn 17 68 eq_refl) in Hc2.
    repeat straightline.
    clear Hb2 Hc2 Hm2 Rest2.
    assert (Hpn3: (36 * pn + 10 < length ctxs)%nat) by lia.
    eassert (Hm3: (sep (array scalar32 (bits.of_Z 32 4) cbase ctxs) _) m) by ecancel_assumption.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * pn + 10) ctxs _ m Hpn3 Hm3)
      as (Rest3 & Hc3 & Hb3).
    rewrite (ctx_addr cbase pn 10 40 eq_refl) in Hc3.
    repeat straightline.
    clear Hb3 Hc3 Hm3 Rest3.
    assert (Hpn4: (36 * pn + 11 < length ctxs)%nat) by lia.
    eassert (Hm4: (sep (array scalar32 (bits.of_Z 32 4) cbase ctxs) _) m) by ecancel_assumption.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * pn + 11) ctxs _ m Hpn4 Hm4)
      as (Rest4 & Hc4 & Hb4).
    rewrite (ctx_addr cbase pn 11 44 eq_refl) in Hc4.
    repeat straightline.
    clear Hb4 Hc4 Hm4 Rest4.
    hnf. eexists. eexists. split; [repeat straightline|].
    split; intros Hv.
    - (* sysno = 1 : send *)
      assert (Hs1: Zmod.unsigned v = 1) by (exact ((proj1 (cond_eq v 1 ltac:(lia))) Hv)).
      hnf. eexists. eexists. split; [repeat straightline|].
      split; intros Hv2.
      + (* e < ne *)
        apply cond_ltu in Hv2.
        assert (Hel: (W2N v0 < nen)%nat).
        { unfold ne, N2W in Hv2. rewrite Zmod.unsigned_of_Z, Z.mod_small in Hv2 by lia.
          unfold W2N. pose proof (bits.unsigned_range v0 ltac:(lia)). lia. }
        assert (Hpd: (pn < length doms)%nat) by lia.
        eassert (Hmd: (sep (array scalar32 (bits.of_Z 32 4) tdom doms) _) m) by ecancel_assumption.
        destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) tdom pn doms _ m Hpd Hmd)
          as (Rd & Hcd & Hbd).
        rewrite tab_addr in Hcd.
        repeat straightline.
        clear Hbd Hcd Hmd Rd.
        assert (Hes: (W2N v0 < length srcs)%nat) by lia.
        eassert (Hms: (sep (array scalar32 (bits.of_Z 32 4) tsrc srcs) _) m) by ecancel_assumption.
        destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) tsrc (W2N v0) srcs _ m Hes Hms)
          as (Rs & Hcs & Hbs).
        rewrite tab_addr, N2W_W2N in Hcs.
        repeat straightline.
        clear Hbs Hcs Hms Rs.
        hnf. eexists. eexists. split; [repeat straightline|].
        split; intros Hv3.
        * (* s == d *)
          apply cond_eqw in Hv3.
          assert (HqE: (W2N v0 < length qs)%nat) by lia.
          eassert (Hmq: (sep (array q_el (bits.of_Z 32 (4 * (Z.of_nat capn + 1))) qbase qs) _) m) by ecancel_assumption.
          destruct (array_lens q_el (bits.of_Z 32 (4 * (Z.of_nat capn + 1))) ([], []) qbase (W2N v0) qs _ m HqE Hmq)
            as (Rq & Hcq & Hbq).
          rewrite (q_addr qbase capn (W2N v0) ltac:(lia)), N2W_W2N in Hcq.
          unfold q_el in Hcq.
          destruct (nth (W2N v0) qs ([], [])) as [used free] eqn:Huf. cbn [fst snd] in Hcq.
          repeat straightline.
          assert (HIn: In (used, free) qs) by (rewrite <-Huf; apply nth_In; lia).
          pose proof (H11 _ HIn) as Hcap. cbn [fst snd] in Hcap.
          rewrite (q_addr qbase capn (W2N v0) ltac:(lia)), N2W_W2N in Hbq.

          change (N2W capn) with cap in Hcq, Hbq.
          straightline_call.
          { refine (conj _ (conj _ _)).
            { ecancel_assumption. }
            { unfold cap, N2W. rewrite Hcap. reflexivity. }
            { rewrite Hcap. lia. } }
          intros (ret & Hret & Ht & (k' & Hk & Hnbk) & Hmatch).
          assert (Hdec: decode ctxs pn nen = Act pn (Send (W2N v0))) by (apply decode_send; [exact Hs1|exact Hel]).
          assert (Hperm: Nat.eqb (W2N v2) (W2N d) = true) by (rewrite Hv3; apply Nat.eqb_refl).
          subst a2. destruct free as [|f0 rest]; destruct Hmatch as [Hr Hq1].
          { (* file pleine : aucun effet *)
            pose proof (Hbq _ (used, []) Hq1) as Hfin.
            rewrite <-Huf in Hfin. rewrite (setn_nth_self _ _ _ HqE) in Hfin.
            eexists. split; [reflexivity|]. cbn [list_map].
            refine (conj eq_refl (conj Ht (conj _ (ex_intro _ ctxs (ex_intro _ qs (conj _ (conj (ctxs_rel_refl _ _) (conj H7 (conj H11 _))))))))).
            { rewrite Hk. close_trace. }
            { unfold KArrs. ecancel_assumption. }
            { rewrite Hdec. rewrite step_send_refused; [apply agree_refl|].
              right. cbn [mbox absOf]. rewrite Huf. cbn [fst]. cbn [length] in Hcap.
              rewrite Nat.add_0_r in Hcap. rewrite Hcap. apply Nat.ltb_irrefl. }
          }
          { (* succès *)
            pose proof (Hbq _ (used ++ [v1], rest) Hq1) as Hfin.
            eexists. split; [reflexivity|]. cbn [list_map].
            refine (conj eq_refl (conj Ht (conj _ (ex_intro _ ctxs (ex_intro _ (setn (W2N v0) (used ++ [v1], rest) qs)
                      (conj _ (conj (ctxs_rel_refl _ _) (conj _ (conj _ _))))))))).
            { rewrite Hk. close_trace. }
            { unfold KArrs. ecancel_assumption. }
            { rewrite length_setn by exact HqE. exact H7. }
            { intros uf Huf'. apply In_setn in Huf' as [->|Hin].
              - cbn [fst snd]. rewrite length_app. cbn [length] in Hcap |- *. lia.
              - exact (H11 uf Hin). }
            { rewrite Hdec. apply agree_send_ok.
              - exact HqE.
              - exact Hel.
              - exact Hperm.
              - apply Nat.ltb_lt. rewrite Huf. cbn [fst]. cbn [length] in Hcap. lia.
              - rewrite Huf. reflexivity. } }
        * (* s <> d : refusé *)
          assert (Hne: v2 <> d) by (intro E; exact ((proj2 (cond_eqw v2 d)) E Hv3)).
          repeat straightline.
          split; [close_trace|].
          exists ctxs, qs.
          refine (conj _ (conj (ctxs_rel_refl _ _) (conj H7 (conj H11 _)))).
          { unfold KArrs. ecancel_assumption. }
          { rewrite (decode_send ctxs pn nen Hs1 Hel). rewrite step_send_refused; [apply agree_refl|].
            left. apply Nat.eqb_neq. intro E. apply Hne. apply W2N_inj. exact E. }
      + (* e >= ne : refusé *)
        assert (Hge: ~ (W2N v0 < nen)%nat).
        { intro E. apply ((proj2 (cond_ltu v0 ne))); [|exact Hv2].
          unfold ne, N2W. rewrite Zmod.unsigned_of_Z, Z.mod_small by lia.
          unfold W2N in E. pose proof (bits.unsigned_range v0 ltac:(lia)). lia. }
        repeat straightline.
        split; [close_trace|].
        exists ctxs, qs.
        refine (conj _ (conj (ctxs_rel_refl _ _) (conj H7 (conj H11 _)))).
        { unfold KArrs. ecancel_assumption. }
        { rewrite (decode_other ctxs pn nen) by (right; exact Hge). apply agree_compute_id. }
    - (* sysno <> 1 *)
      hnf. eexists. eexists. split; [repeat straightline|].
      split; intros Hv2.
      + (* sysno = 2 : recv *)
        assert (Hs2: Zmod.unsigned v = 2) by (exact ((proj1 (cond_eq v 2 ltac:(lia))) Hv2)).
        hnf. eexists. eexists. split; [repeat straightline|].
        split; intros Hv3.
        * (* e < ne *)
          apply cond_ltu in Hv3.
          assert (Hel: (W2N v0 < nen)%nat).
          { unfold ne, N2W in Hv3. rewrite Zmod.unsigned_of_Z, Z.mod_small in Hv3 by lia.
            unfold W2N. pose proof (bits.unsigned_range v0 ltac:(lia)). lia. }
          assert (Hpd: (pn < length doms)%nat) by lia.
          eassert (Hmd: (sep (array scalar32 (bits.of_Z 32 4) tdom doms) _) m) by ecancel_assumption.
          destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) tdom pn doms _ m Hpd Hmd)
            as (Rd & Hcd & Hbd).
          rewrite tab_addr in Hcd.
          repeat straightline.
          clear Hbd Hcd Hmd Rd.
          assert (Hes: (W2N v0 < length dsts)%nat) by lia.
          eassert (Hms: (sep (array scalar32 (bits.of_Z 32 4) tdst dsts) _) m) by ecancel_assumption.
          destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) tdst (W2N v0) dsts _ m Hes Hms)
            as (Rs & Hcs & Hbs).
          rewrite tab_addr, N2W_W2N in Hcs.
          repeat straightline.
          clear Hbs Hcs Hms Rs.
          hnf. eexists. eexists. split; [repeat straightline|].
          split; intros Hv4.
          { (* s == d *)
            apply cond_eqw in Hv4.
            assert (HqE: (W2N v0 < length qs)%nat) by lia.
            eassert (Hmq: (sep (array q_el (bits.of_Z 32 (4 * (Z.of_nat capn + 1))) qbase qs) _) m) by ecancel_assumption.
            destruct (array_lens q_el (bits.of_Z 32 (4 * (Z.of_nat capn + 1))) ([], []) qbase (W2N v0) qs _ m HqE Hmq)
              as (Rq & Hcq & Hbq).
            rewrite (q_addr qbase capn (W2N v0) ltac:(lia)), N2W_W2N in Hcq.
            rewrite (q_addr qbase capn (W2N v0) ltac:(lia)), N2W_W2N in Hbq.
            unfold q_el in Hcq.
            destruct (nth (W2N v0) qs ([], [])) as [used free] eqn:Huf. cbn [fst snd] in Hcq.
            change (N2W capn) with cap in Hcq, Hbq.
            assert (HIn: In (used, free) qs) by (rewrite <-Huf; apply nth_In; lia).
            pose proof (H11 _ HIn) as Hcap. cbn [fst snd] in Hcap.
            repeat straightline.
            straightline_call.
            { refine (conj _ _).
              { ecancel_assumption. }
              { rewrite Hcap. lia. } }
            intros (ok & msg & Hrets & Ht & (k' & Hk & Hnbk) & Hmatch).
            assert (Hdec: decode ctxs pn nen = Act pn (Recv (W2N v0))) by (apply decode_recv; [exact Hs2|exact Hel]).
            assert (Hperm: Nat.eqb (W2N v2) (W2N d) = true) by (rewrite Hv4; apply Nat.eqb_refl).
            subst a2. destruct used as [|x rest].
            { (* file vide *)
              destruct Hmatch as (Hok0 & Hmsg0 & Hq1).
              pose proof (Hbq _ ([], free) Hq1) as Hfin.
              rewrite <-Huf in Hfin. rewrite (setn_nth_self _ _ _ HqE) in Hfin.
              eexists. split; [reflexivity|].
              hnf. eexists. eexists. split; [repeat straightline|].
              split; intros Hv5.
              - exfalso. apply Hv5. subst ok. reflexivity.
              - repeat straightline.
                split; [unfold a; close_trace|].
                exists ctxs, qs.
                refine (conj _ (conj (ctxs_rel_refl _ _) (conj H7 (conj H11 _)))).
                { unfold KArrs. ecancel_assumption. }
                { rewrite Hdec. rewrite step_recv_refused; [apply agree_refl|].
                  right. cbn [mbox absOf]. rewrite Huf. reflexivity. } }
            { (* message reçu *)
              destruct Hmatch as (Hok1 & Hmsg & junk & Hq1).
              pose proof (Hbq _ (rest, junk :: free) Hq1) as Hfin.
              eexists. split; [reflexivity|].
              hnf. eexists. eexists. split; [repeat straightline|].
              split; intros Hv5.
              - assert (Hi: (36 * pn + 11 < length ctxs)%nat) by lia.
                eassert (Hmc: (sep (array scalar32 (bits.of_Z 32 4) cbase ctxs) _) a1) by ecancel_assumption.
                destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * pn + 11) ctxs _ a1 Hi Hmc)
                  as (Rc & Hcc & Hbc).
                rewrite (ctx_addr cbase pn 11 44 eq_refl) in Hcc, Hbc.
                repeat straightline.
                pose proof (Hbc _ _ H2) as Hfin2.
                split; [unfold a; close_trace|].
                exists (setn (36 * pn + 11) x ctxs), (setn (W2N v0) (rest, junk :: free) qs).
                refine (conj _ (conj _ (conj _ (conj _ _)))).
                { unfold KArrs. ecancel_assumption. }
                { apply ctxs_rel_setn11; lia. }
                { rewrite length_setn by exact HqE. exact H7. }
                { intros uf Huf'. apply In_setn in Huf' as [->|Hin].
                  - cbn [fst snd]. cbn [length] in Hcap |- *. lia.
                  - exact (H11 uf Hin). }
                { rewrite Hdec. eapply agree_recv_ok with (x := x) (rest := rest) (f' := junk :: free).
                  - exact HqE.
                  - exact Hel.
                  - exact H5.
                  - exact Hperm.
                  - rewrite Huf. reflexivity.
                  - intros q Hq. destruct (Nat.eqb_spec q pn) as [->|Hne].
                    + apply nth_setn_same. lia.
                    + apply nth_setn_other; lia. }
              - exfalso. rewrite Hok1 in Hv5. cbv in Hv5. discriminate Hv5. } }
          { (* s <> d : refusé *)
            assert (Hne: v2 <> d) by (intro E; exact ((proj2 (cond_eqw v2 d)) E Hv4)).
            repeat straightline.
            split; [close_trace|].
            exists ctxs, qs.
            refine (conj _ (conj (ctxs_rel_refl _ _) (conj H7 (conj H11 _)))).
            { unfold KArrs. ecancel_assumption. }
            { rewrite (decode_recv ctxs pn nen Hs2 Hel). rewrite step_recv_refused; [apply agree_refl|].
              left. apply Nat.eqb_neq. intro E. apply Hne. apply W2N_inj. exact E. } }
        * (* e >= ne : refusé *)
          assert (Hge: ~ (W2N v0 < nen)%nat).
          { intro E. apply ((proj2 (cond_ltu v0 ne))); [|exact Hv3].
            unfold ne, N2W. rewrite Zmod.unsigned_of_Z, Z.mod_small by lia.
            unfold W2N in E. pose proof (bits.unsigned_range v0 ltac:(lia)). lia. }
          repeat straightline.
          split; [close_trace|].
          exists ctxs, qs.
          refine (conj _ (conj (ctxs_rel_refl _ _) (conj H7 (conj H11 _)))).
          { unfold KArrs. ecancel_assumption. }
          { rewrite (decode_other ctxs pn nen) by (right; exact Hge). apply agree_compute_id. }
      + (* sysno <> 2 : aucun effet *)
        repeat straightline.
        assert (Hn1: Zmod.unsigned v <> 1) by (intro E; exact ((proj2 (cond_eq v 1 ltac:(lia))) E Hv)).
        assert (Hn2: Zmod.unsigned v <> 2) by (intro E; exact ((proj2 (cond_eq v 2 ltac:(lia))) E Hv2)).
        split; [close_trace|].
        exists ctxs, qs.
        refine (conj _ (conj (ctxs_rel_refl _ _) (conj H7 (conj H11 _)))).
        { ecancel_assumption. }
        { rewrite (decode_other ctxs pn nen) by (left; split; assumption).
          apply agree_compute_id. }
  Qed.

  Global Instance spec_of_kernel_trap : spec_of "kernel_trap" :=
    fnspec! "kernel_trap" cur cbase qbase tdom tsrc tdst ne cap /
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
        T = t /\ (exists k', K = k' ++ k /\ (nb k' <= 9 + capn)%nat) /\
        exists ctxs' qs',
          M =* scalar32 cur (N2W ((W2N curp + 1) mod npn)%nat) * scalar32 (cur + bits.of_Z 32 4) (N2W npn) *
               KArrs cbase qbase tdom tsrc tdst capn ctxs' qs' doms srcs dsts * R /\
          nextctx = Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)) /\
          ctxs_trap (W2N curp) ctxs ctxs' /\ length qs' = nen /\
          (forall uf, In uf qs' -> (length (fst uf) + length (snd uf) = capn)%nat) /\
          agree_abs npn nen (absOf ctxs' qs')
                    (step (fun p => W2N (nth p doms (bits.of_Z 32 0)))
                          (fun e => W2N (nth e srcs (bits.of_Z 32 0)))
                          (fun e => W2N (nth e dsts (bits.of_Z 32 0))) capn
                          (absOf ctxs qs) (decode ctxs (W2N curp) nen)) }.

  Lemma kernel_trap_ok : program_logic_goal_for_function! kernel_trap.
  Proof.
    repeat straightline.
    unfold KArrs in *.
    assert (Hp32: 2 ^ 32 = 4294967296) by reflexivity.
    assert (Hp20: 2 ^ 20 = 1048576) by reflexivity.
    assert (Hcp: curp = N2W (W2N curp)) by (symmetry; apply N2W_W2N).
    assert (Hi: (36 * W2N curp + 32 < length ctxs)%nat) by lia.
    eassert (Hm0: (sep (array scalar32 (bits.of_Z 32 4) cbase ctxs) _) m) by ecancel_assumption.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * W2N curp + 32) ctxs _ m Hi Hm0)
      as (Rest1 & Hc1 & Hb1).
    assert (E1: addr_at (bits.of_Z 32 4) cbase (36 * W2N curp + 32) = (c + 128)%Zmod).
    { subst c. rewrite (ctx_addr cbase (W2N curp) 32 128 eq_refl). rewrite N2W_W2N. reflexivity. }
    rewrite E1 in Hc1.
    repeat straightline.
    rewrite E1 in Hb1.
    lazymatch goal with Hh: (sep (scalar32 (c + 128) _) Rest1 _) |- _ => pose proof (Hb1 _ _ Hh) as HmA end.
    assert (Hv0 : v0 = Zmod.add (nth (36 * W2N curp + 32) ctxs (bits.of_Z 32 0)) (bits.of_Z 32 4)) by (subst v0; first [reflexivity | (subst v; reflexivity) | (cbv; reflexivity)]).
    set (ctxs1 := setn (36 * W2N curp + 32) v0 ctxs) in *.
    assert (Hl1: length ctxs1 = (36 * npn)%nat) by (subst ctxs1; rewrite length_setn; lia).
    repeat straightline.
    straightline_call.
    { refine (conj _ (conj Hcp (conj eq_refl (conj eq_refl (conj H9 (conj Hl1 (conj H5 (conj H6 (conj H7 (conj H8 (conj H10 H11))))))))))).
      unfold KArrs. pose proof (Hb1 _ _ H1) as H1'. ecancel_assumption. }
    intros (Hr0 & Ht & (k' & Hk & Hnbk) & ctxs2 & qs2 & Hm2 & Hlen2 & Hqlen2 & Hinv2 & Hagree).
    subst a3 a1.
    eexists; split; [reflexivity|].
    repeat straightline.
    hnf. eexists. eexists. split; [repeat straightline|].
    split; intros Hv.
    - repeat straightline.
      apply cond_eqw in Hv.
      assert (Hpn32 : Z.of_nat npn < 2^32) by lia.
      pose proof (next_wrap curp npn H9 Hpn32 Hv) as Hw.
      rewrite <- nextctx_eq, Hw.
      split.
      { unfold a0. close_trace. }
      exists ctxs2, qs2.
      refine (conj _ (conj _ (conj _ (conj Hqlen2 (conj Hinv2 _))))).
      { unfold KArrs in H2. ecancel_assumption. }
      { reflexivity. }
      { exact (ctxs_trap_of _ _ _ _ Hlen2 Hi Hv0). }
      { eapply agree_final; [exact H9 | exact H4 | exact Hi | exact Hagree]. }
    - repeat straightline.
      assert (Hne : (curp + Zmod.of_Z (2^32) 1)%Zmod <> N2W npn) by (intro E; exact (proj2 (cond_eqw _ _) E Hv)).
      assert (Hpn32 : Z.of_nat npn < 2^32) by lia.
      pose proof (next_nowrap curp npn H9 Hpn32 Hne) as Hw.
      rewrite <- nextctx_eq, Hw.
      split.
      { unfold a0. close_trace. }
      exists ctxs2, qs2.
      refine (conj _ (conj _ (conj _ (conj Hqlen2 (conj Hinv2 _))))).
      { unfold KArrs in H2. ecancel_assumption. }
      { reflexivity. }
      { exact (ctxs_trap_of _ _ _ _ Hlen2 Hi Hv0). }
      { eapply agree_final; [exact H9 | exact H4 | exact Hi | exact Hagree]. }
  Qed.
End WithParameters.
