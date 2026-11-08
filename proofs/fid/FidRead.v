(** T3, afficheur (palier 18), partie 1 : un lexeur du texte SystemVerilog imprimé et ses lemmes d'aller-retour.

    But : montrer que le texte d'une ligne imprimée par l'afficheur (FidPrint2.v) se relit sans ambiguïté : il détermine la
    classe de largeur, le nom du fil, la FORME de l'expression (une entrée de la table de FidReadTable.v) et les noms
    d'opérande imprimés.  Cela ne dit PAS que le texte détermine le constructeur de l'arbre [sv] : plusieurs constructeurs
    s'impriment de la même façon (voir FidReadPrint.form_of : tranche, extension tronquante ; élément de vecteur et de
    tableau ; mise à jour), et certains paramètres ne sont pas imprimés (la taille [sz] des tableaux).  Cela ne dit pas non
    plus que Yosys lit ce texte comme l'opérateur que la table note : cette correspondance texte -> opérateur SystemVerilog
    reste dans la base de confiance.

    Le texte est coupé en jetons : une suite maximale de caractères d'identifiant (liste blanche [is_wl] : lettres, chiffres,
    « _ » et « $ ») est un jeton [TId], tout autre caractère (espace, signes, point, dièse, retour à la ligne, tabulation…)
    un jeton [TSym]. *)

From Coq Require Import String Ascii List Arith Bool.
Import ListNotations.
Local Open Scope string_scope.

(** Caractères d'identifiant, par liste blanche : [0-9], [A-Z], [a-z], « _ » (95) et « $ » (36).  Le point-virgule, l'apostrophe
    (« 1'b1 ») et tous les autres caractères sont des caractères de structure. *)
Definition is_wl (c: ascii) : bool :=
  let n := Ascii.nat_of_ascii c in
  orb (andb (Nat.leb 48 n) (Nat.leb n 57))
    (orb (andb (Nat.leb 65 n) (Nat.leb n 90))
      (orb (andb (Nat.leb 97 n) (Nat.leb n 122))
        (orb (Nat.eqb n 95) (Nat.eqb n 36)))).

Definition is_punct (c: ascii) : bool := negb (is_wl c).
Definition is_idc (c: ascii) : bool := negb (is_punct c).

Fixpoint all_idc (s: string) : bool :=
  match s with EmptyString => true | String c r => andb (is_idc c) (all_idc r) end.

(** Un identifiant : non vide, sans caractère de structure. *)
Definition ident_b (s: string) : bool := andb (negb (String.eqb s "")) (all_idc s).

Inductive tok := TId (s: string) | TSym (c: ascii).

Definition tok_eqb (a b: tok) : bool :=
  match a, b with
  | TId x, TId y => String.eqb x y
  | TSym c, TSym d => Ascii.eqb c d
  | _, _ => false
  end.

Definition flush (p: string) : list tok := match p with EmptyString => nil | _ => cons (TId p) nil end.

(** [lexa pre s] coupe [pre "" ++ s], où [pre] accumule l'identifiant en cours (liste de différences : pas de carburant). *)
Fixpoint lexa (pre: string -> string) (s: string) : list tok :=
  match s with
  | EmptyString => flush (pre EmptyString)
  | String c r =>
    if is_idc c then lexa (fun t => pre (String c t)) r
    else app (flush (pre EmptyString)) (cons (TSym c) (lexa (fun t => t) r))
  end.

Definition lex (s: string) : list tok := lexa (fun t => t) s.

(** Un identifiant suivi de rien ou d'un caractère de structure. *)
Definition starts_punct (s: string) : bool :=
  match s with EmptyString => true | String c _ => is_punct c end.

Lemma lexa_ident a : forall pre s, all_idc a = true -> starts_punct s = true ->
  lexa pre (a ++ s) = app (flush (pre a)) (lexa (fun t => t) s).
Proof.
  induction a as [|d a IH]; intros pre s Ha Hs.
  - cbn [append]. destruct s as [|c r]; cbn [lexa].
    + cbn. rewrite app_nil_r. reflexivity.
    + cbn [starts_punct] in Hs. unfold is_idc. rewrite Hs. cbn [negb]. reflexivity.
  - cbn [all_idc] in Ha. apply andb_true_iff in Ha as [Hd Ha].
    cbn [append lexa]. rewrite Hd. rewrite (IH (fun t => pre (String d t)) s Ha Hs). reflexivity.
Qed.

Lemma lex_ident a s : ident_b a = true -> starts_punct s = true -> lex (a ++ s) = cons (TId a) (lex s).
Proof.
  intros Ha Hs. unfold ident_b in Ha. apply andb_true_iff in Ha as [Hne Ha].
  unfold lex. rewrite (lexa_ident a (fun t => t) s Ha Hs).
  destruct a as [|c r]; [discriminate Hne|]. reflexivity.
Qed.

Lemma lex_sym c s : is_punct c = true -> lex (String c s) = cons (TSym c) (lex s).
Proof.
  intro Hc. unfold lex. cbn [lexa]. unfold is_idc. rewrite Hc. cbn [negb]. reflexivity.
Qed.

Lemma lex_nil : lex EmptyString = nil.
Proof. reflexivity. Qed.

(** Un texte qui finit par un caractère de structure se découpe sans fusion avec ce qui suit. *)
Fixpoint ends_punct (s: string) : bool :=
  match s with
  | EmptyString => true
  | String c EmptyString => is_punct c
  | String _ r => ends_punct r
  end.

Lemma lexa_S pre c r : lexa pre (String c r) =
  if is_idc c then lexa (fun t => pre (String c t)) r
  else app (flush (pre EmptyString)) (cons (TSym c) (lexa (fun t => t) r)).
Proof. reflexivity. Qed.

Lemma lexa_app_punct s : forall pre r, ends_punct s = true -> s <> EmptyString ->
  lexa pre (s ++ r) = app (lexa pre s) (lexa (fun t => t) r).
Proof.
  induction s as [|c s IH]; intros pre r He Hne; [contradiction|].
  destruct s as [|d s'].
  - cbn [append ends_punct] in *. cbn [lexa].
    destruct (is_idc c) eqn:Hc; [unfold is_idc in Hc; rewrite He in Hc; discriminate|].
    cbn [lexa]. rewrite <- app_assoc. cbn [app]. reflexivity.
  - assert (He': ends_punct (String d s') = true) by exact He.
    change (String c (String d s') ++ r) with (String c (String d s' ++ r)).
    rewrite (lexa_S pre c (String d s' ++ r)), (lexa_S pre c (String d s')).
    destruct (is_idc c).
    + apply IH; [exact He'|discriminate].
    + rewrite <- app_assoc. cbn [app]. f_equal. f_equal.
      apply IH; [exact He'|discriminate].
Qed.

Lemma lex_app_punct s r : ends_punct s = true -> s <> EmptyString ->
  lex (s ++ r) = app (lex s) (lex r).
Proof. intros. unfold lex. apply lexa_app_punct; assumption. Qed.
