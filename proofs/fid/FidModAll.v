(** T3, étape 3 (§5.10), palier 8 : le théorème d'assemblage d'une règle entière.  Une règle de Kami, vue par
    l'imprimeur ([Eff] de FidSym.v : garde, écritures, appels, écritures natives), devient *un seul* module
    structuré : la garde, les écritures ordinaires fusionnées ([merge_writes]), les appels et les écritures
    natives fusionnées ([merge_nwrites]) sont des sorties d'un même programme de fils partagé ([mk_mod], FidMod.v),
    dans l'ordre où [sv_rule] les déclare.  On démontre, pour ce programme unique, la valeur de chacune des sorties :

    - la sortie de garde vaut la garde de la règle ;
    - pour chaque appel, la sortie de condition et celle de l'argument valent les expressions de l'appel ;
    - pour chaque registre écrit, la sortie d'écriture vaut 1 ssi la condition d'une écriture de ce registre est
      vraie, et la valeur est alors celle d'une telle écriture ([asm_writes_sound]) ;
    - de même pour les registres natifs (validité et charge, [asm_nwrites_sound]).

    Rien de plus que FidMod.v n'est supposé : [Hkind] des écritures ordinaires (elle porte sur les genres des
    écritures d'un même registre) et [fresh] sur les arbres SV des sorties (aucun nom d'entrée ne commence par
    [#]).  Ce que l'afficheur écrit ensuite (le texte) reste une transcription de cette structure, hors preuve. *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVTree fid.FidFlat fid.FidPrint fid.FidMerge
  fid.FidMergeN fid.FidMod.
Import ListNotations.
Local Open Scope list_scope.

Definition CallItem := (BExp * string * SignatureT * nat * { k : Kind & SE k })%type.

(** Sorties des appels : condition, puis argument (comme [out_c] : [ce<n>_<m>], [ca<n>_<m>]). *)
Definition call_outs (l: list CallItem) : list OutE :=
  flat_map (fun e => match e with (c, _, _, _, existT _ k v) => [existT _ Bool c; existT _ k v] end) l.

(** Les sorties du module d'une règle, dans l'ordre de [sv_rule] : garde, écritures, appels, écritures natives. *)
Definition rule_outs (eff: Eff) : list OutE :=
  existT _ Bool (e_guard eff)
  :: (mw_outs (rev (merge_writes (e_writes eff) nil))
      ++ (call_outs (e_calls eff) ++ nw_outs (rev (merge_nwrites (e_nwrites eff) nil)))).

Lemma Forall2_app_split {A B} (P: A -> B -> Prop) (l: list A) (l1 l2: list B) :
  Forall2 P l (l1 ++ l2) -> exists la lb, l = la ++ lb /\ Forall2 P la l1 /\ Forall2 P lb l2.
Proof.
  revert l. induction l1 as [|b r IH]; intros l H; cbn [app] in H.
  - exists [], l. exact (conj eq_refl (conj (Forall2_nil _) H)).
  - inversion H as [|a l' ? ? Hab Hr]; subst. destruct (IH _ Hr) as (la & lb & -> & F1 & F2).
    exists (a :: la), lb. exact (conj eq_refl (conj (Forall2_cons _ _ Hab F1) F2)).
Qed.

Section Rule.
  Variable kd : string -> option Kind.
  Variable rho : forall k, string -> type k.
  Variable env : string -> Z.
  Hypothesis Henv : forall x k0, kd x = Some k0 -> env x = encK k0 (rho k0 x).

  (** Sémantique des sorties d'appels : une paire (condition, argument) par appel. *)
  Fixpoint calls_sem (M: sv -> Z) (l: list CallItem) (rs: list sv) : Prop :=
    match l, rs with
    | nil, nil => True
    | (c, _, _, _, existT _ k v) :: l', rc :: ra :: rest =>
      M rc = encK Bool (den rho c) /\ M ra = encK k (den rho v) /\ calls_sem M l' rest
    | _, _ => False
    end.

  Lemma calls_sem_of (M: sv -> Z) (l: list CallItem) : forall rs,
    Forall2 (fun r (o: OutE) => M r = encK (projT1 o) (den rho (projT2 o))) rs (call_outs l) ->
    calls_sem M l rs.
  Proof.
    induction l as [|[[[[c m] s] n] [k v]] l' IH]; intros rs F; cbn [call_outs flat_map] in F; cbn [calls_sem].
    - inversion F; subst. exact I.
    - inversion F as [|rc ? ? ? Hc F1]; subst. inversion F1 as [|ra ? ? ? Ha F2]; subst.
      cbn [projT1 projT2] in Hc, Ha. cbn [encK] in Hc.
      refine (conj Hc (conj Ha _)). apply IH. exact F2.
  Qed.

  (** Les écritures ordinaires fusionnées, depuis les sorties seules (c'est le corps d'[asm_writes_sound]). *)
  Lemma ents_sem_writes (M: sv -> Z) (l: list Item) : Hkind l -> forall rs,
    Forall2 (fun r (o: OutE) => M r = encK (projT1 o) (den rho (projT2 o))) rs (mw_outs (rev (merge_writes l nil))) ->
    ents_sem rho M l (rev (merge_writes l nil)) rs.
  Proof.
    intros HK rs F. pose proof (merge_writes_sound rho l HK) as Hsp.
    pose proof (SpecAcc_rev rho _ _ Hsp) as (_ & Hs1 & _).
    apply ents_sem_of; [|exact F].
    intros r k c v Hin. destruct (Hs1 r k c v Hin) as (A & B & _). exact (conj A B).
  Qed.

  Lemma ents_sem_nwrites (M: sv -> Z) (ln: list (BExp * string * bool * SExp (Bit 32))) : forall rs,
    Forall2 (fun r (o: OutE) => M r = encK (projT1 o) (den rho (projT2 o))) rs (nw_outs (rev (merge_nwrites ln nil))) ->
    ents_sem_n rho M (map nconv ln) (rev (merge_nwrites ln nil)) rs.
  Proof.
    intros rs F. pose proof (SpecN_rev rho _ _ (merge_nwrites_sound rho ln)) as (_ & Hs1 & _).
    apply ents_sem_n_of; [exact Hs1|exact F].
  Qed.

  (** Théorème d'assemblage d'une règle : un seul module, un seul programme de fils [ws] ; les sorties se
      découpent en garde, écritures, appels, écritures natives, et chaque famille a la sémantique voulue. *)
  Theorem asm_rule_sound (eff: Eff) rs ws :
    Hkind (e_writes eff) ->
    mk_mod kd (rule_outs eff) = Some (rs, ws) ->
    (forall vs, tosv_list kd (rule_outs eff) = Some vs -> Forall fresh vs) ->
    exists rg rw rc rn, rs = rg :: (rw ++ (rc ++ rn)) /\
      (let M := fun r => evs (env_total env (evprog env ws)) r in
       M rg = encK Bool (den rho (e_guard eff)) /\
       ents_sem rho M (e_writes eff) (rev (merge_writes (e_writes eff) nil)) rw /\
       calls_sem M (e_calls eff) rc /\
       ents_sem_n rho M (map nconv (e_nwrites eff)) (rev (merge_nwrites (e_nwrites eff) nil)) rn).
  Proof.
    intros HK Hm Hfr. pose proof (mk_mod_sound kd rho env Henv _ _ _ Hm Hfr) as F.
    unfold rule_outs in F. inversion F as [|rg ? ? ? Hg F1]; subst.
    destruct (Forall2_app_split _ _ _ _ F1) as (rw & r2 & -> & Fw & F2).
    destruct (Forall2_app_split _ _ _ _ F2) as (rc & rn & -> & Fc & Fn).
    exists rg, rw, rc, rn. split; [reflexivity|]. cbn zeta.
    cbn [projT1 projT2] in Hg. cbn [encK] in Hg.
    refine (conj Hg (conj _ (conj _ _))).
    - exact (ents_sem_writes _ _ HK _ Fw).
    - exact (calls_sem_of _ _ _ Fc).
    - exact (ents_sem_nwrites _ _ _ Fn).
  Qed.
End Rule.

(** Inventaire des axiomes du théorème d'assemblage. *)
Print Assumptions asm_rule_sound.

(** Non-vacuité : le module de la règle triviale (garde constante vraie, aucun effet) s'assemble, avec exactement
    une sortie ; les hypothèses de [asm_rule_sound] ne sont donc pas contradictoires pour ce cas. *)
Example rule_triv_assembles :
  exists rs ws, mk_mod (fun _ => None) (rule_outs (mkEff (SConst (ConstBool true)) nil nil nil nil)) = Some (rs, ws) /\ length rs = 1.
Proof. eexists _, _. split; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
