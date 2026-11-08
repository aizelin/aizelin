(** T3, afficheur (palier 18), partie 4 : la ligne de déclaration d'un fil.

    [pdecl] écrit « [  wire <largeur> tN = <expression>;] ».  Cette ligne est un modèle de la table [dtbl] : l'en-tête
    (largeur 1 : « [  wire ] » + nom ; largeur > 1 : « [  wire [hi:0] ] » + nom) suivi d'un modèle d'expression de
    FidReadTable.v et d'un « ; » final.  On démontre que le lecteur retrouve, dans la ligne imprimée pour un nœud, la
    classe de largeur, le nom du fil, la forme de l'expression et ses arguments ([pnode_line]), puis que cette hypothèse
    (arguments = identifiants) est un calcul booléen [check_prog] sur le programme de fils de [mk_mod], exécutable sur le
    code extrait.

    Ce que cela ne dit pas : que Yosys lit « [x + y] » comme une addition modulaire ; la table est une relecture du
    texte, pas une sémantique de SystemVerilog.  Ni que le texte détermine le constructeur de [sv] (tranche, extensions
    tronquantes, éléments de vecteur et de tableau, mises à jour : voir [form_of]), ni la taille [sz] des tableaux, qui n'est
    pas imprimée. *)

From Coq Require Import String Ascii List Arith Bool Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Lib.Struct Kami.Lib.ilist.
Require Import fid.FidSym fid.FidPrint fid.FidSVTree fid.FidFlat fid.FidPrint2 fid.FidRead fid.FidReadTable fid.FidReadPrint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(** * Les atomes sont des identifiants *)

Lemma all_idc_app a b : all_idc (a ++ b) = andb (all_idc a) (all_idc b).
Proof. induction a as [|c a IH]; [reflexivity|cbn [append all_idc]; rewrite IH, andb_assoc; reflexivity]. Qed.

Lemma digit_idc d : d < 10 -> is_idc (Ascii.ascii_of_nat (48 + d)) = true.
Proof. intro H. do 10 (destruct d as [|d]; [reflexivity|]). exfalso. lia. Qed.

Lemma app_digit_ne x c : x ++ String c "" <> "".
Proof. destruct x; cbn [append]; discriminate. Qed.

Lemma nat_str_ok fuel : forall n, nat_str fuel n <> "" /\ all_idc (nat_str fuel n) = true.
Proof.
  induction fuel as [|f IH]; intro n.
  - cbn [nat_str]. split; [discriminate|reflexivity].
  - assert (Hd : Nat.modulo n 10 < 10) by (apply Nat.mod_upper_bound; lia).
    cbn [nat_str]. destruct (Nat.ltb n 10).
    + split; [discriminate|]. cbn [all_idc]. rewrite (digit_idc _ Hd). reflexivity.
    + destruct (IH (Nat.div n 10)) as [_ Hid]. split.
      * apply app_digit_ne.
      * rewrite all_idc_app, Hid. cbn [all_idc]. rewrite (digit_idc _ Hd). reflexivity.
Qed.

Lemma ident_nstr n : ident_b (nstr n) = true.
Proof.
  unfold ident_b, nstr. destruct (nat_str_ok 20 n) as [H1 H2]. rewrite H2, andb_true_r.
  apply negb_true_iff. apply String.eqb_neq. exact H1.
Qed.

Lemma ident_t s : ident_b s = true -> ident_b ("t" ++ s) = true.
Proof.
  intro H. unfold ident_b in *. apply andb_true_iff in H as [_ H].
  assert (E : is_idc "t"%char = true) by reflexivity.
  cbn [append all_idc String.eqb negb]. rewrite E, H. reflexivity.
Qed.

(** * Les lignes *)

Definition dline (nm: string) (w: nat) (rhs: string) : string := "  wire " ++ wdecl w ++ nm ++ " = " ++ rhs ++ ";".

Lemma pdecl_decl nm w rhs st : w <> 0 -> ps_decl (pdecl nm w rhs st) = dline nm w rhs :: ps_decl st.
Proof.
  intro H. unfold pdecl. destruct (Nat.eqb w 0) eqn:E; [apply Nat.eqb_eq in E; contradiction|]. reflexivity.
Qed.

(** Le « ; » final est collé au dernier littéral (ou ajouté après un trou). *)
Fixpoint snoc_semi (t: tmpl) : tmpl :=
  match t with
  | nil => [Lit ";"]
  | Lit s :: nil => [Lit (s ++ ";")]
  | x :: r => x :: snoc_semi r
  end.

Lemma nholes_app a b : nholes (app a b) = nholes a + nholes b.
Proof. induction a as [|[s|] r IH]; cbn [app nholes]; [reflexivity|exact IH|rewrite IH; reflexivity]. Qed.

Lemma nholes_snoc t : nholes (snoc_semi t) = nholes t.
Proof.
  induction t as [|x r IH]; [reflexivity|].
  destruct x as [s|], r as [|y r']; cbn [snoc_semi nholes] in *; try reflexivity; rewrite IH; reflexivity.
Qed.

Lemma fill_snoc t : forall args, fill (snoc_semi t) args = fill t args ++ ";".
Proof.
  induction t as [|x r IH]; intro args.
  - cbn [snoc_semi fill]. rewrite append_nil_r. reflexivity.
  - destruct x as [s|].
    + destruct r as [|y r'].
      * cbn [snoc_semi fill]. rewrite !append_nil_r. reflexivity.
      * cbn [snoc_semi fill] in *. rewrite (IH args). rewrite sassoc. reflexivity.
    + cbn [snoc_semi fill]. destruct args as [|a args'].
      * apply IH.
      * rewrite IH. rewrite sassoc. reflexivity.
Qed.

(** Modèles d'expression (table de FidReadTable.v) + la copie d'un identifiant (opérateur coupé [cut…], indice 31). *)
Definition rtbl : list tmpl := app tbl [[Hole]].
Definition h1 : tmpl := [Lit "  wire "; Hole; Lit " = "].
Definition h2 : tmpl := [Lit "  wire ["; Hole; Lit ":0] "; Hole; Lit " = "].
Definition dtbl : list tmpl :=
  app (map (fun t => app h1 (snoc_semi t)) rtbl) (map (fun t => app h2 (snoc_semi t)) rtbl).

Lemma tbl_len : length tbl = 31. Proof. reflexivity. Qed.
Lemma rtbl_len : length rtbl = 32. Proof. reflexivity. Qed.
Lemma dtbl_len : length dtbl = 64. Proof. reflexivity. Qed.

Lemma dtbl_wf : forallb wfb dtbl = true. Proof. vm_compute. reflexivity. Qed.
Lemma dtbl_distinct : distinct_b dtbl = true. Proof. vm_compute. reflexivity. Qed.

Lemma nth_rtbl i : i < 31 -> nth i rtbl nil = nth i tbl nil.
Proof. intro H. unfold rtbl. apply app_nth1. rewrite tbl_len. exact H. Qed.

Lemma nth_map_tmpl (f: tmpl -> tmpl) l : forall i, i < length l -> nth i (map f l) nil = f (nth i l nil).
Proof.
  induction l as [|x l IH]; intros [|i] H; cbn [length] in H; try (exfalso; lia); cbn [map nth]; [reflexivity|apply IH; lia].
Qed.

(** Le nom, précédé de « hi » (largeur - 1) quand la largeur dépasse 1. *)
Definition hdr (w: nat) (nm: string) : list string := if Nat.leb w 1 then [nm] else [nstr (w - 1); nm].
Definition lidx (w i: nat) : nat := if Nat.leb w 1 then i else 32 + i.

Lemma nth_dtbl w i : i < 32 -> nth (lidx w i) dtbl nil =
  app (if Nat.leb w 1 then h1 else h2) (snoc_semi (nth i rtbl nil)).
Proof.
  intro Hi. unfold lidx, dtbl. destruct (Nat.leb w 1).
  - rewrite app_nth1 by (rewrite length_map, rtbl_len; exact Hi).
    rewrite nth_map_tmpl by (rewrite rtbl_len; exact Hi). reflexivity.
  - rewrite app_nth2 by (rewrite length_map, rtbl_len; lia).
    rewrite length_map, rtbl_len. replace (32 + i - 32) with i by lia.
    rewrite nth_map_tmpl by (rewrite rtbl_len; exact Hi). reflexivity.
Qed.

Lemma dline_fill w nm i args : w <> 0 -> i < 32 ->
  dline nm w (fill (nth i rtbl nil) args) = fill (nth (lidx w i) dtbl nil) (app (hdr w nm) args).
Proof.
  intros Hw Hi. rewrite (nth_dtbl w i Hi). unfold dline, hdr, wdecl. destruct (Nat.leb w 1).
  - cbn [h1 app fill]. rewrite fill_snoc. repeat rewrite ?sassoc. reflexivity.
  - cbn [h2 app fill]. rewrite fill_snoc. repeat rewrite ?sassoc. reflexivity.
Qed.

Lemma nholes_dtbl w i : i < 32 -> nholes (nth (lidx w i) dtbl nil) = length (hdr w "") + nholes (nth i rtbl nil).
Proof.
  intro Hi. rewrite (nth_dtbl w i Hi). rewrite nholes_app, nholes_snoc. unfold hdr. destruct (Nat.leb w 1); reflexivity.
Qed.

(** L'aller-retour d'une ligne de déclaration. *)
Theorem line_read w nm i args :
  w <> 0 -> i < 32 -> length args = nholes (nth i rtbl nil) ->
  ident_b nm = true -> Forall (fun a => ident_b a = true) args ->
  read dtbl (lex (dline nm w (fill (nth i rtbl nil) args))) = Some (lidx w i, app (hdr w nm) args).
Proof.
  intros Hw Hi Hl Hnm Hf. rewrite (dline_fill w nm i args Hw Hi).
  apply read_print_gen.
  - exact dtbl_wf.
  - exact dtbl_distinct.
  - rewrite dtbl_len. unfold lidx. destruct (Nat.leb w 1); lia.
  - rewrite (nholes_dtbl w i Hi). rewrite length_app. unfold hdr. destruct (Nat.leb w 1); cbn [length]; lia.
  - apply Forall_app. split; [|exact Hf]. unfold hdr. destruct (Nat.leb w 1);
      repeat constructor; try exact Hnm; apply ident_nstr.
Qed.

(** Injectivité de l'impression des lignes de nœud : deux lignes égales ont la même classe de largeur, la même forme, le même
    nom de fil et les mêmes arguments (et, pour une largeur > 1, la même chaîne [nstr (w-1)]).  Ce n'est PAS l'injectivité de
    l'impression des nœuds [sv] : plusieurs constructeurs s'impriment de la même façon (voir [form_of]). *)
Theorem line_injective w1 nm1 i1 a1 w2 nm2 i2 a2 :
  w1 <> 0 -> w2 <> 0 -> i1 < 32 -> i2 < 32 ->
  length a1 = nholes (nth i1 rtbl nil) -> length a2 = nholes (nth i2 rtbl nil) ->
  ident_b nm1 = true -> ident_b nm2 = true ->
  Forall (fun a => ident_b a = true) a1 -> Forall (fun a => ident_b a = true) a2 ->
  dline nm1 w1 (fill (nth i1 rtbl nil) a1) = dline nm2 w2 (fill (nth i2 rtbl nil) a2) ->
  lidx w1 i1 = lidx w2 i2 /\ app (hdr w1 nm1) a1 = app (hdr w2 nm2) a2.
Proof.
  intros Hw1 Hw2 Hi1 Hi2 Hl1 Hl2 Hn1 Hn2 Hf1 Hf2 E.
  pose proof (line_read w1 nm1 i1 a1 Hw1 Hi1 Hl1 Hn1 Hf1) as R1.
  pose proof (line_read w2 nm2 i2 a2 Hw2 Hi2 Hl2 Hn2 Hf2) as R2.
  rewrite E in R1. rewrite R1 in R2. injection R2 as <- <-. split; reflexivity.
Qed.

(** * Le lien avec [pnode] *)

Theorem form_of_ok n xs i args : form_of n xs = Some (i, args) ->
  i < 31 /\ length args = nholes (nth i tbl nil).
Proof.
  intro H. destruct n; cbn [form_of] in H; destruct xs as [|p1 [|p2 [|p3 [|p4 xs']]]]; try discriminate;
    revert H; repeat (match goal with |- context [if ?c then _ else _] => destruct c; cbv iota beta end);
    intro H; injection H as <- <-; (split; [lia|reflexivity]).
Qed.

Definition tnm (base k: nat) : string := "t" ++ nstr (base + k).

Theorem pnode_line base k w n st xs st' i args :
  w <> 0 -> operands n <> nil -> prefs base (operands n) st = (xs, st') ->
  form_of n xs = Some (i, args) -> Forall (fun a => ident_b a = true) args ->
  ps_decl (pnode base k w n st) = dline (tnm base k) w (fill (nth i tbl nil) args) :: ps_decl st' /\
  read dtbl (lex (dline (tnm base k) w (fill (nth i tbl nil) args))) = Some (lidx w i, app (hdr w (tnm base k)) args).
Proof.
  intros Hw Hop Hp Hf Hid. destruct (form_of_ok _ _ _ _ Hf) as [Hi Hl].
  assert (Hr : rhs_text n xs = fill (nth i tbl nil) args) by (apply (rhs_fill n xs i args); exact Hf).
  split.
  - rewrite (pnode_rhs base k w n st Hop), Hp. cbn [fst snd]. rewrite pdecl_decl by exact Hw.
    unfold tnm. rewrite Hr. reflexivity.
  - rewrite <- (nth_rtbl i Hi).
    apply line_read; [exact Hw|lia|rewrite (nth_rtbl i Hi); exact Hl|apply ident_t, ident_nstr|exact Hid].
Qed.

Print Assumptions line_read.
Print Assumptions line_injective.
Print Assumptions pnode_line.
