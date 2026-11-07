(** T3, étape 3 (§5.10), palier 7 : le lien entre les fusions démontrées et l'assemblage du module.  Le module est
    décrit sous forme structurée (liste de fils, une référence par sortie), sans passer par le texte : sa
    sémantique est l'évaluation des fils dans l'ordre ([evprog], FidFlat.v), et ce que l'afficheur écrit ensuite
    est une transcription de cette structure (reste dans la base de confiance).  On démontre que les sorties du
    module assemblé à partir des écritures fusionnées ont la valeur voulue : condition vraie ssi la condition d'une
    écriture de ce registre est vraie, valeur égale à celle d'une telle écriture. *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVTree fid.FidFlat fid.FidPrint fid.FidMerge fid.FidMergeN.
Import ListNotations.
Local Open Scope list_scope.

Fixpoint flat_all (vs: list sv) (ws: list (nat * sv)) : list sv * list (nat * sv) :=
  match vs with
  | nil => (nil, ws)
  | v :: r => let '(rv, w1) := flat v ws in let '(rr, w2) := flat_all r w1 in (rv :: rr, w2)
  end.

Lemma flat_all_sound env : forall vs ws, Forall fresh vs ->
  (exists ex, snd (flat_all vs ws) = ws ++ ex) /\
  length (fst (flat_all vs ws)) = length vs /\
  Forall2 (fun r v => ref_ok (List.length (snd (flat_all vs ws))) r /\
     evs (env_total env (evprog env (snd (flat_all vs ws)))) r = evs env v) (fst (flat_all vs ws)) vs.
Proof.
  induction vs as [|v r IH]; intros ws Hf; cbn [flat_all].
  - split; [exists []; rewrite app_nil_r; reflexivity|split; [reflexivity|constructor]].
  - inversion Hf as [|? ? Hv Hr]; subst.
    pose proof (flat_sound env v ws Hv) as P1.
    destruct (flat v ws) as [rv w1] eqn:E1. cbn [fst snd] in P1.
    destruct P1 as [[ex1 Ew1] [R1 V1]].
    pose proof (IH w1 Hr) as I2.
    destruct (flat_all r w1) as [rr w2] eqn:E2'. cbn [fst snd] in I2 |- *.
    destruct I2 as [[ex2 E2] [L F]].
    split; [exists (ex1 ++ ex2); rewrite E2, Ew1, app_assoc; reflexivity|].
    split; [cbn [length]; rewrite L; reflexivity|].
    constructor.
    + assert (Hlen: ref_ok (List.length w2) rv).
      { apply (ref_ok_mono (List.length w1)); [exact R1|]. rewrite E2, length_app. lia. }
      split; [exact Hlen|]. rewrite (stable_at env w1 w2 ex2 rv E2 R1). exact V1.
    + exact F.
Qed.

Definition OutE := { k : Kind & SExp k }.

Fixpoint tosv_list (kd: string -> option Kind) (l: list OutE) : option (list sv) :=
  match l with
  | nil => Some nil
  | o :: r => match tosv_g true (Some kd) (projT2 o), tosv_list kd r with Some v, Some vs => Some (v :: vs) | _, _ => None end
  end.

Lemma f2_comp {A B C} (P: A -> B -> Prop) (Q: B -> C -> Prop) (R: A -> C -> Prop) la lb lc :
  (forall a b c, P a b -> Q b c -> R a c) -> Forall2 P la lb -> Forall2 Q lb lc -> Forall2 R la lc.
Proof.
  intros H H1. revert lc. induction H1 as [|a b ra rb Pab _ IH]; intros lc H2; inversion H2; subst; constructor; [eapply H; eauto|apply IH; assumption].
Qed.

Section Mod.
  Variable kd : string -> option Kind.
  Variable rho : forall k, string -> type k.
  Variable env : string -> Z.
  (** Palier 11 : cohérence aux seuls noms que [kd] connaît (voir [FidSVTree.Henv]). *)
  Hypothesis Henv : forall x k0, kd x = Some k0 -> env x = encK k0 (rho k0 x).

  Lemma tosv_list_sound l : forall vs, tosv_list kd l = Some vs ->
    Forall2 (fun v (o: OutE) => evs env v = encK (projT1 o) (den rho (projT2 o))) vs l.
  Proof.
    induction l as [|o r IH]; intros vs H; cbn [tosv_list] in H.
    - injection H as <-. constructor.
    - destruct (tosv_g true (Some kd) (projT2 o)) as [v|] eqn:E1; [|discriminate].
      destruct (tosv_list kd r) as [vs'|] eqn:E2; [|discriminate]. injection H as <-.
      constructor; [exact (tosv_sound true kd rho env Henv _ _ _ E1)|exact (IH _ eq_refl)].
  Qed.

  Definition mk_mod (l: list OutE) : option (list sv * list (nat * sv)) :=
    match tosv_list kd l with Some vs => Some (flat_all vs nil) | None => None end.

  (** Les sorties d'un module assemblé valent la valeur (codée) des expressions de Kami. *)
  Theorem mk_mod_sound l rs ws : mk_mod l = Some (rs, ws) ->
    (forall vs, tosv_list kd l = Some vs -> Forall fresh vs) ->
    Forall2 (fun r (o: OutE) => evs (env_total env (evprog env ws)) r = encK (projT1 o) (den rho (projT2 o))) rs l.
  Proof.
    intros H Hfr. unfold mk_mod in H. destruct (tosv_list kd l) as [vs|] eqn:E; [|discriminate].
    injection H as Hr. pose proof (flat_all_sound env vs nil (Hfr vs eq_refl)) as (_ & _ & F).
    rewrite Hr in F. cbn [fst snd] in F.
    refine (f2_comp _ _ _ _ _ _ _ F (tosv_list_sound l vs E)).
    intros a b c [_ H1] H2. rewrite H1. exact H2.
  Qed.

  (** Sémantique des sorties d'un registre fusionné. *)
  Definition EntSem (M: sv -> Z) (l: list Item) (r: string) (k: Kind) (rc rv: sv) : Prop :=
    (M rc = 1%Z <-> exists c' k' v', In (c', r, existT (fun k => SE k) k' v') l /\ den rho c' = true) /\
    (M rc = 1%Z -> exists c' v', In (c', r, existT (fun k => SE k) k v') l /\ den rho c' = true /\ M rv = encK k (den rho v')).

  Fixpoint ents_sem (M: sv -> Z) (l: list Item) (mw: list WEnt) (rs: list sv) : Prop :=
    match mw, rs with
    | nil, nil => True
    | (r, existT _ k (c, v)) :: mr, rc :: rv :: rest => EntSem M l r k rc rv /\ ents_sem M l mr rest
    | _, _ => False
    end.

  Definition mw_outs (mw: list WEnt) : list OutE :=
    flat_map (fun e => match e with (r, existT _ k (c, v)) => [existT _ Bool c; existT _ k v] end) mw.

  Lemma ents_sem_of (M: sv -> Z) (l: list Item) (mw: list WEnt) : forall rs,
    (forall r k c v, In (r, existT _ k (c, v)) mw ->
       ((den rho c = true <-> exists c' k' v', In (c', r, existT (fun k => SE k) k' v') l /\ den rho c' = true) /\
        (den rho c = true -> exists c' v', In (c', r, existT (fun k => SE k) k v') l /\ den rho c' = true /\ den rho v = den rho v'))) ->
    Forall2 (fun r (o: OutE) => M r = encK (projT1 o) (den rho (projT2 o))) rs (mw_outs mw) ->
    ents_sem M l mw rs.
  Proof.
    induction mw as [|[r [k [c v]]] mr IH]; intros rs Hs F; cbn [mw_outs flat_map] in F; cbn [ents_sem].
    - inversion F; subst. exact I.
    - inversion F as [|rc ? ? ? Hc F1]; subst. inversion F1 as [|rv ? ? ? Hv F2]; subst.
      cbn [projT1 projT2] in Hc, Hv. cbn [encK] in Hc.
      destruct (Hs r k c v (or_introl eq_refl)) as [A B].
      split.
      + unfold EntSem. split.
        * rewrite Hc. split; intro H.
          -- apply A. destruct (den rho c); [reflexivity|discriminate H].
          -- apply A in H. rewrite H. reflexivity.
        * intro H. rewrite Hc in H. assert (Hd: den rho c = true) by (destruct (den rho c); [reflexivity|discriminate H]).
          destruct (B Hd) as (c' & v' & Hi & Hc' & Hv'). exists c', v'. repeat split; try assumption.
          rewrite Hv, Hv'. reflexivity.
      + apply IH; [|exact F2]. intros r1 k1 c1 v1 Hin. apply Hs. right. exact Hin.
  Qed.

  (** Théorème d'assemblage : les fusions de l'imprimeur, assemblées en module, donnent les sorties voulues. *)
  Theorem asm_writes_sound (l: list Item) rs ws :
    Hkind l -> mk_mod (mw_outs (rev (merge_writes l nil))) = Some (rs, ws) ->
    (forall vs, tosv_list kd (mw_outs (rev (merge_writes l nil))) = Some vs -> Forall fresh vs) ->
    ents_sem (fun r => evs (env_total env (evprog env ws)) r) l (rev (merge_writes l nil)) rs.
  Proof.
    intros HK Hm Hfr. pose proof (merge_writes_sound rho l HK) as Hsp.
    pose proof (SpecAcc_rev rho _ _ Hsp) as (_ & Hs1 & _).
    apply ents_sem_of.
    - intros r k c v Hin. destruct (Hs1 r k c v Hin) as (A & B & _). exact (conj A B).
    - exact (mk_mod_sound _ _ _ Hm Hfr).
  Qed.
  (** Même assemblage pour les écritures de registres natifs : trois sorties par registre (écriture, validité,
      charge). *)
  Definition EntSemN (M: sv -> Z) (l: list NItem) (r: string) (rc rb rp: sv) : Prop :=
    (M rc = 1%Z <-> exists c' b' p', In (c', r, b', p') l /\ den rho c' = true) /\
    (M rc = 1%Z -> exists c' b' p', In (c', r, b', p') l /\ den rho c' = true /\
       M rb = encK Bool (den rho b') /\ M rp = encK (Bit 32) (den rho p')).

  Fixpoint ents_sem_n (M: sv -> Z) (l: list NItem) (mw: list NEnt) (rs: list sv) : Prop :=
    match mw, rs with
    | nil, nil => True
    | (r, (c, b, p)) :: mr, rc :: rb :: rp :: rest => EntSemN M l r rc rb rp /\ ents_sem_n M l mr rest
    | _, _ => False
    end.

  Definition nw_outs (mw: list NEnt) : list OutE :=
    flat_map (fun e => match e with (r, (c, b, p)) => [existT _ Bool c; existT _ Bool b; existT _ (Bit 32) p] end) mw.

  Lemma ents_sem_n_of (M: sv -> Z) (l: list NItem) (mw: list NEnt) : forall rs,
    (forall e, In e mw -> EntOk rho l e) ->
    Forall2 (fun r (o: OutE) => M r = encK (projT1 o) (den rho (projT2 o))) rs (nw_outs mw) ->
    ents_sem_n M l mw rs.
  Proof.
    induction mw as [|[r [[c b] p]] mr IH]; intros rs Hs F; cbn [nw_outs flat_map] in F; cbn [ents_sem_n].
    - inversion F; subst. exact I.
    - inversion F as [|rc ? ? ? Hc F1]; subst. inversion F1 as [|rb ? ? ? Hb F2]; subst.
      inversion F2 as [|rp ? ? ? Hp F3]; subst.
      cbn [projT1 projT2] in Hc, Hb, Hp. cbn [encK] in Hc, Hb.
      destruct (Hs _ (or_introl eq_refl)) as [A [B _]].
      split.
      + unfold EntSemN. split.
        * rewrite Hc. split; intro H.
          -- apply A. destruct (den rho c); [reflexivity|discriminate H].
          -- apply A in H. rewrite H. reflexivity.
        * intro H. rewrite Hc in H. assert (Hd: den rho c = true) by (destruct (den rho c); [reflexivity|discriminate H]).
          destruct (B Hd) as (c' & b' & p' & Hi & Hc' & Hb' & Hp'). exists c', b', p'. repeat split; try assumption.
          -- rewrite Hb, Hb'. reflexivity.
          -- rewrite Hp, Hp'. reflexivity.
      + apply IH; [|exact F3]. intros e Hin. apply Hs. right. exact Hin.
  Qed.

  Theorem asm_nwrites_sound (ln: list (BExp * string * bool * SExp (Bit 32))) rs ws :
    mk_mod (nw_outs (rev (merge_nwrites ln nil))) = Some (rs, ws) ->
    (forall vs, tosv_list kd (nw_outs (rev (merge_nwrites ln nil))) = Some vs -> Forall fresh vs) ->
    ents_sem_n (fun r => evs (env_total env (evprog env ws)) r) (map nconv ln) (rev (merge_nwrites ln nil)) rs.
  Proof.
    intros Hm Hfr. pose proof (SpecN_rev rho _ _ (merge_nwrites_sound rho ln)) as (_ & Hs1 & _).
    apply ents_sem_n_of; [exact Hs1|exact (mk_mod_sound _ _ _ Hm Hfr)].
  Qed.
End Mod.
