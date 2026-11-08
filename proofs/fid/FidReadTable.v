(** T3, afficheur (palier 18), partie 2 : la table des formes d'expression imprimées, le lecteur, et l'aller-retour.

    Chaque forme du texte SystemVerilog que l'afficheur écrit à droite du « = » d'un fil (FidPrint2.pnode) est un modèle :
    une suite de morceaux littéraux et de trous (opérandes et paramètres numériques, tous imprimés comme des identifiants).
    [fill] écrit un modèle, [read] relit un texte : il le coupe en jetons (FidRead.lex), reconnaît le modèle d'après la forme
    des jetons (les identifiants sont tous vus comme « un trou »), puis lit les trous.  On démontre [read (lex (fill t args))
    = Some (i, args)] pour chaque modèle de la table : le texte détermine le modèle et ses arguments.

    La CORRESPONDANCE entre un modèle et l'opérateur SystemVerilog qu'il note (par exemple « x + y » = addition modulaire de
    même largeur) n'est pas démontrée : ce sont les commentaires des entrées de [tbl] ci-dessous, relus à la main (permuter
    de façon cohérente deux textes d'opérateur dans [pnode], [rhs_text] et [tbl] laisserait toutes les preuves intactes) ;
    la lecture du texte par Yosys reste dans la base de confiance.  Le lecteur [read] est seulement un inverse à gauche de
    [fill] : il accepte des textes que l'afficheur n'écrit jamais (il n'impose pas l'égalité des trous répétés des formes 18
    et 20) et ne doit pas servir d'analyseur du texte de Yosys sans ce contrôle. *)

From Coq Require Import String Ascii List Arith Bool Lia.
Require Import fid.FidSym fid.FidPrint fid.FidRead.
Import ListNotations.
Local Open Scope string_scope.

Inductive item := Lit (s: string) | Hole.
Definition tmpl := list item.

Fixpoint nholes (t: tmpl) : nat :=
  match t with nil => 0 | Hole :: r => S (nholes r) | Lit _ :: r => nholes r end.

Fixpoint fill (t: tmpl) (args: list string) : string :=
  match t with
  | nil => ""
  | Lit s :: r => s ++ fill r args
  | Hole :: r => match args with a :: args' => a ++ fill r args' | nil => fill r nil end
  end.

Fixpoint toks (t: tmpl) (args: list string) : list tok :=
  match t with
  | nil => nil
  | Lit s :: r => app (lex s) (toks r args)
  | Hole :: r => match args with a :: args' => TId a :: toks r args' | nil => toks r nil end
  end.

(** Un modèle bien formé : un littéral non final est non vide et finit par un caractère de structure ; un trou est
    final ou suivi d'un littéral non vide qui commence par un caractère de structure (donc deux trous ne se touchent pas). *)
Definition lit_ok (s: string) (r: tmpl) : bool :=
  match r with nil => true | _ => andb (negb (String.eqb s "")) (ends_punct s) end.

Fixpoint wfb (t: tmpl) : bool :=
  match t with
  | nil => true
  | Lit s :: r => andb (lit_ok s r) (wfb r)
  | Hole :: nil => true
  | Hole :: Lit s :: r => andb (andb (negb (String.eqb s "")) (starts_punct s)) (andb (lit_ok s r) (wfb r))
  | Hole :: Hole :: _ => false
  end.

Lemma starts_punct_app s x : s <> EmptyString -> starts_punct s = true -> starts_punct (s ++ x) = true.
Proof. destruct s; [contradiction|]. intros _ H. exact H. Qed.

Lemma append_nil_r (s: string) : s ++ "" = s.
Proof. induction s as [|c s IH]; [reflexivity|cbn; rewrite IH; reflexivity]. Qed.

Lemma lex_fill t : forall args, wfb t = true -> length args = nholes t ->
  Forall (fun a => ident_b a = true) args -> lex (fill t args) = toks t args.
Proof.
  induction t as [|it r IH]; intros args Hw Hl Hf; [reflexivity|].
  destruct it as [s|].
  - cbn [wfb] in Hw. apply andb_true_iff in Hw as [Hlit Hw2].
    destruct r as [|it2 r2].
    + cbn [fill toks]. rewrite append_nil_r. rewrite app_nil_r. reflexivity.
    + cbn [lit_ok] in Hlit. apply andb_true_iff in Hlit as [Hne Hep].
      apply negb_true_iff in Hne. apply String.eqb_neq in Hne.
      cbn [fill toks nholes] in *. rewrite lex_app_punct by assumption.
      f_equal. apply IH; assumption.
  - destruct args as [|a args']; [cbn [nholes] in Hl; discriminate|].
    cbn [nholes] in Hl. inversion Hl as [Hl']. inversion Hf as [|? ? Ha Hf']; subst.
    cbn [fill toks]. destruct r as [|it2 r2].
    + cbn [fill toks]. rewrite append_nil_r.
      unfold lex. change (lexa (fun t => t) a) with (lex a).
      rewrite <- (append_nil_r a) at 1. rewrite (lex_ident a "" Ha eq_refl). reflexivity.
    + destruct it2 as [s|]; [|cbn [wfb] in Hw; discriminate].
      cbn [wfb] in Hw. apply andb_true_iff in Hw as [Hw1 Hw2]. apply andb_true_iff in Hw1 as [Hne Hsp].
      apply negb_true_iff in Hne. apply String.eqb_neq in Hne.
      rewrite lex_ident; [|exact Ha|].
      * f_equal. apply IH; [|assumption|assumption].
        cbn [wfb]. exact Hw2.
      * cbn [fill]. apply starts_punct_app; assumption.
Qed.

(** * Formes des jetons et lecture d'un modèle connu *)

Definition shape (ts: list tok) : list (option ascii) :=
  map (fun t => match t with TId _ => None | TSym c => Some c end) ts.

Definition dummy (n: nat) : list string := repeat "x" n.
Definition tshape (t: tmpl) : list (option ascii) := shape (toks t (dummy (nholes t))).

Lemma shape_toks t : forall args, length args = nholes t -> shape (toks t args) = tshape t.
Proof.
  unfold tshape. induction t as [|it r IH]; intros args Hl; [reflexivity|].
  destruct it as [s|].
  - cbn [toks nholes] in *. unfold shape. rewrite !map_app. f_equal. exact (IH args Hl).
  - destruct args as [|a args']; [cbn [nholes] in Hl; discriminate|].
    cbn [nholes dummy repeat toks]. unfold shape in *. cbn [map]. f_equal. apply IH. cbn [nholes length] in Hl. lia.
Qed.

Fixpoint strip (p ts: list tok) : option (list tok) :=
  match p, ts with
  | nil, _ => Some ts
  | x :: p', y :: ts' => if tok_eqb x y then strip p' ts' else None
  | _, _ => None
  end.

Fixpoint matchp (t: tmpl) (ts: list tok) : option (list string) :=
  match t, ts with
  | nil, nil => Some nil
  | nil, _ => None
  | Lit s :: r, _ => match strip (lex s) ts with Some ts' => matchp r ts' | None => None end
  | Hole :: r, TId a :: ts' => match matchp r ts' with Some l => Some (a :: l) | None => None end
  | Hole :: _, _ => None
  end.

Lemma tok_eqb_refl x : tok_eqb x x = true.
Proof. destruct x as [s|c]; cbn; [apply String.eqb_refl|apply Ascii.eqb_refl]. Qed.

Lemma strip_app p rest : strip p (app p rest) = Some rest.
Proof. induction p as [|x p IH]; [reflexivity|cbn; rewrite tok_eqb_refl; exact IH]. Qed.

Lemma matchp_toks t : forall args, length args = nholes t -> matchp t (toks t args) = Some args.
Proof.
  induction t as [|it r IH]; intros args Hl.
  - destruct args; [reflexivity|cbn [nholes] in Hl; discriminate].
  - destruct it as [s|].
    + cbn [toks matchp nholes] in *. rewrite strip_app. apply IH. exact Hl.
    + destruct args as [|a args']; [cbn [nholes] in Hl; discriminate|].
      cbn [toks matchp nholes length] in *. rewrite IH by lia. reflexivity.
Qed.

(** * La table *)

Definition L (s: string) : item := Lit s.
Definition bin (op: string) : tmpl := [Hole; Lit op; Hole].

Definition tbl : list tmpl := [
  (* 0  *) [Lit "!"; Hole];                                             (* non booléen *)
  (* 1  *) bin " && ";                                                  (* et booléen *)
  (* 2  *) bin " || ";                                                  (* ou booléen *)
  (* 3  *) [Lit "~"; Hole];                                             (* négation bit à bit *)
  (* 4  *) [Lit "-"; Hole];                                             (* opposé *)
  (* 5  *) bin " + ";                                                   (* addition modulo 2^w *)
  (* 6  *) bin " - ";                                                   (* soustraction modulo 2^w *)
  (* 7  *) bin " & ";                                                   (* et bit à bit *)
  (* 8  *) bin " | ";                                                   (* ou bit à bit *)
  (* 9  *) bin " ^ ";                                                   (* ou exclusif *)
  (* 10 *) bin " << ";                                                  (* décalage à gauche *)
  (* 11 *) bin " >> ";                                                  (* décalage logique à droite *)
  (* 12 *) [Lit "$signed("; Hole; Lit ") >>> "; Hole];                  (* décalage arithmétique à droite *)
  (* 13 *) [Lit "{"; Hole; Lit ", "; Hole; Lit "}"];                    (* concaténation de deux opérandes *)
  (* 14 *) [Lit "{"; Hole; Lit "}"];                                    (* concaténation d'un seul opérande *)
  (* 15 *) [Lit "{}"];                                                  (* concaténation vide *)
  (* 16 *) [Hole; Lit "["; Hole; Lit ":"; Hole; Lit "]"];               (* sélection de bits x[hi:lo] *)
  (* 17 *) [Lit "{"; Hole; Lit "'b0, "; Hole; Lit "}"];                 (* extension par des zéros *)
  (* 18 *) [Lit "{{"; Hole; Lit "{"; Hole; Lit "["; Hole; Lit ":"; Hole; Lit "]}}, "; Hole; Lit "}"];
                                                                       (* extension de signe *)
  (* 19 *) [Hole; Lit "["; Hole; Lit " * "; Hole; Lit " +: "; Hole; Lit "]"];   (* élément d'un vecteur *)
  (* 20 *) [Lit "("; Hole; Lit " & ~({"; Hole; Lit "'b0, {"; Hole; Lit "{1'b1}}} << ("; Hole; Lit " * "; Hole;
            Lit "))) | ({"; Hole; Lit "'b0, "; Hole; Lit "} << ("; Hole; Lit " * "; Hole; Lit "))"];   (* mise à jour *)
  (* 21 *) [Hole; Lit " ? "; Hole; Lit " : "; Hole];                    (* multiplexeur *)
  (* 22 *) [Lit "1'b1"];                                                (* égalité de largeur nulle : vrai *)
  (* 23 *) bin " == ";                                                  (* égalité *)
  (* 24 *) bin " < ";                                                   (* comparaison non signée *)
  (* 25 *) [Lit "$signed("; Hole; Lit ") < $signed("; Hole; Lit ")"];   (* comparaison signée *)
  (* 26 *) bin " * ";                                                   (* produit (opérateur M, jamais engendré) *)
  (* 27 *) bin " / ";                                                   (* quotient non signé (idem) *)
  (* 28 *) bin " % ";                                                   (* reste non signé (idem) *)
  (* 29 *) [Lit "$signed("; Hole; Lit ") / $signed("; Hole; Lit ")"];   (* quotient signé (idem) *)
  (* 30 *) [Lit "$signed("; Hole; Lit ") % $signed("; Hole; Lit ")"]    (* reste signé (idem) *)
].

(** Les formes sont bien formées, et deux formes distinctes ont des formes de jetons distinctes. *)
Definition tbl_wf : bool := forallb wfb tbl.

Fixpoint shape_eqb (a b: list (option ascii)) : bool :=
  match a, b with
  | nil, nil => true
  | x :: a', y :: b' =>
    andb (match x, y with None, None => true | Some c, Some d => Ascii.eqb c d | _, _ => false end) (shape_eqb a' b')
  | _, _ => false
  end.

Lemma shape_eqb_refl a : shape_eqb a a = true.
Proof.
  induction a as [|x a IH]; [reflexivity|]. cbn. rewrite IH. destruct x; [rewrite Ascii.eqb_refl|]; reflexivity.
Qed.

Definition distinct_b (T: list tmpl) : bool :=
  forallb (fun i => forallb (fun j => negb (shape_eqb (tshape (nth j T nil)) (tshape (nth i T nil)))) (seq 0 i))
          (seq 0 (length T)).

Lemma tbl_wf_ok : tbl_wf = true.
Proof. vm_compute. reflexivity. Qed.

Lemma distinct_ok : distinct_b tbl = true.
Proof. vm_compute. reflexivity. Qed.

(** * Le lecteur *)

Fixpoint find_shape (sh: list (option ascii)) (l: list tmpl) (k: nat) : option (nat * tmpl) :=
  match l with
  | nil => None
  | t :: l' => if shape_eqb sh (tshape t) then Some (k, t) else find_shape sh l' (S k)
  end.

Definition read (T: list tmpl) (ts: list tok) : option (nat * list string) :=
  match find_shape (shape ts) T 0 with
  | Some (i, t) => match matchp t ts with Some a => Some (i, a) | None => None end
  | None => None
  end.

Lemma find_shape_nth sh l : forall k i, i < length l ->
  shape_eqb sh (tshape (nth i l nil)) = true ->
  (forall j, j < i -> shape_eqb sh (tshape (nth j l nil)) = false) ->
  find_shape sh l k = Some (k + i, nth i l nil).
Proof.
  induction l as [|t l IH]; intros k i Hi Hs Hj; [cbn in Hi; lia|].
  destruct i as [|i].
  - cbn [nth find_shape] in *. rewrite Hs. rewrite Nat.add_0_r. reflexivity.
  - pose proof (Hj 0 (Nat.lt_0_succ i)) as H0. cbn [nth] in H0. cbn [find_shape]. rewrite H0.
    cbn [nth] in Hs. cbn [length] in Hi.
    assert (Hi': i < length l) by lia.
    assert (Hj': forall j, j < i -> shape_eqb sh (tshape (nth j l nil)) = false).
    { intros j Hjl. assert (Hsj: S j < S i) by lia. pose proof (Hj (S j) Hsj) as H. cbn [nth] in H. exact H. }
    cbn [nth]. rewrite (IH (S k) i Hi' Hs Hj'). f_equal. f_equal. lia.
Qed.

Lemma shape_eqb_sym a b : shape_eqb a b = true -> shape_eqb b a = true.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] H; cbn in H |- *; try discriminate; try reflexivity.
  apply andb_true_iff in H as [H1 H2]. apply andb_true_iff. split; [|apply IH; exact H2].
  destruct x as [c|], y as [d|]; cbn in *; try discriminate; try reflexivity. rewrite Ascii.eqb_sym. exact H1.
Qed.

Lemma distinct_before T : distinct_b T = true -> forall i j, i < length T -> j < i ->
  shape_eqb (tshape (nth i T nil)) (tshape (nth j T nil)) = false.
Proof.
  intros H i j Hi Hj. unfold distinct_b in H.
  rewrite forallb_forall in H. specialize (H i). rewrite in_seq in H.
  assert (Hi' : 0 <= i < 0 + length T) by lia. specialize (H Hi').
  rewrite forallb_forall in H. specialize (H j). rewrite in_seq in H.
  assert (Hj' : 0 <= j < 0 + i) by lia. specialize (H Hj').
  apply negb_true_iff in H.
  destruct (shape_eqb (tshape (nth i T nil)) (tshape (nth j T nil))) eqn:E; [|reflexivity].
  exfalso.
  rewrite (shape_eqb_sym _ _ E) in H. discriminate.
Qed.

(** L'aller-retour, pour toute table bien formée dont les formes de jetons sont deux à deux distinctes. *)
Theorem read_print_gen T i args :
  forallb wfb T = true -> distinct_b T = true ->
  i < length T -> length args = nholes (nth i T nil) ->
  Forall (fun a => ident_b a = true) args ->
  read T (lex (fill (nth i T nil) args)) = Some (i, args).
Proof.
  intros Hwt Hdt Hi Hl Hf.
  assert (Hwf : wfb (nth i T nil) = true).
  { rewrite forallb_forall in Hwt. apply Hwt. apply nth_In. exact Hi. }
  rewrite (lex_fill _ args Hwf Hl Hf). unfold read.
  rewrite (shape_toks _ args Hl).
  rewrite (find_shape_nth (tshape (nth i T nil)) T 0 i Hi (shape_eqb_refl _)).
  - cbv iota. pose proof (matchp_toks _ args Hl) as M. unfold tmpl in *. rewrite M. reflexivity.
  - intros j Hj. apply (distinct_before T Hdt); assumption.
Qed.

(** La table des expressions. *)
Theorem read_print i args :
  i < length tbl -> length args = nholes (nth i tbl nil) ->
  Forall (fun a => ident_b a = true) args ->
  read tbl (lex (fill (nth i tbl nil) args)) = Some (i, args).
Proof. intros Hi Hl Hf. exact (read_print_gen tbl i args tbl_wf_ok distinct_ok Hi Hl Hf). Qed.

(** Une consequence directe : l'impression est injective sur les modèles de la table. *)
Corollary print_injective i1 a1 i2 a2 :
  i1 < length tbl -> i2 < length tbl ->
  length a1 = nholes (nth i1 tbl nil) -> length a2 = nholes (nth i2 tbl nil) ->
  Forall (fun a => ident_b a = true) a1 -> Forall (fun a => ident_b a = true) a2 ->
  fill (nth i1 tbl nil) a1 = fill (nth i2 tbl nil) a2 -> i1 = i2 /\ a1 = a2.
Proof.
  intros H1 H2 L1 L2 F1 F2 E.
  pose proof (read_print i1 a1 H1 L1 F1) as R1. pose proof (read_print i2 a2 H2 L2 F2) as R2.
  rewrite E in R1. rewrite R1 in R2. injection R2 as <- <-. split; reflexivity.
Qed.

Print Assumptions read_print.
