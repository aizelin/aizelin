(** T3, afficheur (palier 18), partie 5 : lignes de littéral, croissance de la liste des déclarations, contrôle d'un nœud.

    - [emit_lit_line] : la ligne « [  wire tN = <w>'h<hex>;] » écrite par [emit] pour une constante est relue (classe de
      largeur, nom, largeur et valeur en chaînes) sous la seule hypothèse [w <> 0] (aucune ligne pour [w = 0]).
    - [grows] : [pref], [prefs] et [pnode] n'ajoutent des déclarations qu'en tête de [ps_decl] ; les lignes d'un nœud
      restent donc dans le texte final.
    - [check_node] : calcul booléen (exécutable sur le code extrait) de l'hypothèse de [pnode_line] pour un nœud. *)

From Coq Require Import String Ascii List Arith Bool Lia ZArith.
Require Import Kami.Lib.Word Kami.Syntax Kami.Lib.Struct Kami.Lib.ilist.
Require Import fid.FidSym fid.FidPrint fid.FidSVTree fid.FidFlat fid.FidPrint2 fid.FidRead fid.FidReadTable
  fid.FidReadPrint fid.FidReadDecl.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

(** * Les chiffres hexadécimaux sont des caractères d'identifiant *)

Lemma hexd_idc (d: Z) : (d < 16)%Z -> all_idc (z_hex_digit d) = true.
Proof.
  intro H. unfold z_hex_digit. cbn [all_idc]. rewrite andb_true_r.
  destruct (Z.ltb d 10) eqn:E; cbv iota.
  - apply Z.ltb_lt in E. apply digit_idc. lia.
  - apply Z.ltb_ge in E.
    assert (Hk : (10 <= Z.to_nat d)%nat /\ (Z.to_nat d < 16)%nat) by lia.
    remember (Z.to_nat d) as k eqn:Hk'. clear Hk' E H d.
    destruct Hk as [H1 H2].
    do 10 (destruct k as [|k]; [exfalso; lia|]).
    do 6 (destruct k as [|k]; [reflexivity|]). exfalso. lia.
Qed.

Lemma z_hex_idc fuel : forall z, all_idc (z_hex fuel z) = true.
Proof.
  induction fuel as [|f IH]; intro z; [reflexivity|].
  cbn [z_hex]. destruct (Z.ltb z 16) eqn:E.
  - apply Z.ltb_lt in E. apply hexd_idc. exact E.
  - rewrite all_idc_app, IH. cbn [andb]. apply hexd_idc. pose proof (Z.mod_pos_bound z 16 ltac:(lia)) as [_ H]. exact H.
Qed.

Lemma z_hex_ne fuel z : (0 < fuel)%nat -> z_hex fuel z <> "".
Proof.
  intro H. destruct fuel as [|f]; [exfalso; lia|]. cbn [z_hex]. destruct (Z.ltb z 16);
    unfold z_hex_digit; [discriminate|apply app_digit_ne].
Qed.

Lemma ident_h z : ident_b ("h" ++ z_hex 40 z) = true.
Proof.
  unfold ident_b. cbn [append String.eqb negb all_idc].
  assert (E : is_idc "h"%char = true) by reflexivity. rewrite E, z_hex_idc. reflexivity.
Qed.

(** * Les lignes de littéral *)

Definition ltmpl : tmpl := [Hole; Lit "'"; Hole].
Definition ltbl : list tmpl := [app h1 (snoc_semi ltmpl); app h2 (snoc_semi ltmpl)].
Definition lbidx (w: nat) : nat := if Nat.leb w 1 then 0 else 1.

Lemma ltbl_wf : forallb wfb ltbl = true. Proof. vm_compute. reflexivity. Qed.
Lemma ltbl_distinct : distinct_b ltbl = true. Proof. vm_compute. reflexivity. Qed.

Lemma lit_fill w z : w <> 0 -> lit w z = fill ltmpl [nstr w; "h" ++ z_hex 40 z].
Proof.
  intro Hw. unfold lit. destruct (Nat.eqb w 0) eqn:E; [apply Nat.eqb_eq in E; contradiction|].
  cbn [ltmpl fill]. repeat rewrite ?sassoc, ?append_nil_r. reflexivity.
Qed.

Lemma dline_lfill w nm args :
  dline nm w (fill ltmpl args) = fill (nth (lbidx w) ltbl nil) (app (hdr w nm) args).
Proof.
  unfold ltbl, lbidx, dline, hdr, wdecl. destruct (Nat.leb w 1); cbn [nth h1 h2 app fill];
    rewrite fill_snoc; repeat rewrite ?sassoc; reflexivity.
Qed.

(** Aller-retour de la ligne d'une constante. *)
Theorem lit_line_read w nm z : w <> 0 -> ident_b nm = true ->
  read ltbl (lex (dline nm w (lit w z))) = Some (lbidx w, app (hdr w nm) [nstr w; "h" ++ z_hex 40 z]).
Proof.
  intros Hw Hnm. rewrite (lit_fill w z Hw), dline_lfill. apply read_print_gen.
  - exact ltbl_wf.
  - exact ltbl_distinct.
  - unfold lbidx, ltbl. destruct (Nat.leb w 1); cbn [length]; lia.
  - unfold lbidx, ltbl, hdr. destruct (Nat.leb w 1); reflexivity.
  - apply Forall_app. split.
    + unfold hdr. destruct (Nat.leb w 1); repeat constructor; try exact Hnm; apply ident_nstr.
    + repeat constructor; [apply ident_nstr|apply ident_h].
Qed.

Lemma emit_decl w rhs st : w <> 0 ->
  ps_decl (snd (FidPrint.emit w rhs st)) = dline ("t" ++ nstr (ps_n st)) w rhs :: ps_decl st.
Proof.
  intro H. unfold FidPrint.emit. destruct (Nat.eqb w 0) eqn:E; [apply Nat.eqb_eq in E; contradiction|]. reflexivity.
Qed.

(** La constante écrite par [pref] : ligne ajoutée au texte, et relue. *)
Theorem emit_lit_line w z st : w <> 0 ->
  ps_decl (snd (FidPrint.emit w (lit w z) st)) = dline ("t" ++ nstr (ps_n st)) w (lit w z) :: ps_decl st /\
  read ltbl (lex (dline ("t" ++ nstr (ps_n st)) w (lit w z))) =
    Some (lbidx w, app (hdr w ("t" ++ nstr (ps_n st))) [nstr w; "h" ++ z_hex 40 z]).
Proof.
  intro Hw. split; [apply emit_decl; exact Hw|]. apply lit_line_read; [exact Hw|apply ident_t, ident_nstr].
Qed.

(** * Les déclarations ne font que s'allonger en tête *)

Definition grows (st st': PS) : Prop := exists l, ps_decl st' = app l (ps_decl st).

Lemma grows_refl st : grows st st. Proof. exists nil. reflexivity. Qed.
Lemma grows_trans a b c : grows a b -> grows b c -> grows a c.
Proof. intros [l1 H1] [l2 H2]. exists (app l2 l1). rewrite H2, H1, app_assoc. reflexivity. Qed.
Lemma grows_cons st x st' : ps_decl st' = x :: ps_decl st -> grows st st'.
Proof. intro H. exists [x]. exact H. Qed.

Lemma grows_addvar nm w st : grows st (addvar nm w st).
Proof. unfold addvar. destruct (existsb _ _); [apply grows_refl|exists nil; reflexivity]. Qed.

Lemma grows_emit w rhs st : grows st (snd (FidPrint.emit w rhs st)).
Proof. unfold FidPrint.emit. destruct (Nat.eqb w 0); [apply grows_refl|eapply grows_cons; reflexivity]. Qed.

Lemma grows_pref base c st : grows st (snd (pref base c st)).
Proof.
  destruct c; cbn [pref]; try apply grows_refl.
  - match goal with |- context [unwn ?x] => destruct (unwn x) as [?|] end;
      [match goal with |- context [Nat.eqb ?w 0] => destruct (Nat.eqb w 0) end; apply grows_refl|apply grows_addvar].
  - apply grows_emit.
Qed.

Lemma grows_prefs base l : forall st, grows st (snd (prefs base l st)).
Proof.
  induction l as [|a r IH]; intro st; cbn [prefs]; [apply grows_refl|].
  pose proof (grows_pref base a st) as G1.
  destruct (pref base a st) as [x st1]; cbn [snd] in G1.
  pose proof (IH st1) as G2.
  destruct (prefs base r st1) as [xs st2]; cbn [snd] in G2 |- *.
  exact (grows_trans _ _ _ G1 G2).
Qed.

Lemma grows_pnode base k w n st : grows st (pnode base k w n st).
Proof.
  destruct (operands n) as [|a l] eqn:E.
  - destruct n; cbn [operands] in E; try discriminate; apply grows_refl.
  - rewrite (pnode_rhs base k w n st) by (rewrite E; discriminate).
    pose proof (grows_prefs base (operands n) st) as G.
    destruct (prefs base (operands n) st) as [xs st'] eqn:Hp. cbn [snd] in G.
    eapply grows_trans; [exact G|]. unfold pdecl.
    destruct (Nat.eqb w 0); [apply grows_refl|eapply grows_cons; reflexivity].
Qed.

(** * Le contrôle d'un nœud *)

(** L'hypothèse de [pnode_line] pour le nœud [n] (base 0, comme dans les modules de [mk_mod]) : les arguments de la
    forme de l'expression sont des identifiants.  Calcul booléen, exécutable sur le code extrait. *)
Definition check_node (n: sv) (st: PS) : bool :=
  match operands n with
  | nil => true
  | _ :: _ => let '(xs, _) := prefs 0 (operands n) st in
              match form_of n xs with Some (_, args) => forallb ident_b args | None => false end
  end.

Lemma check_node_spec n st : operands n <> nil -> check_node n st = true ->
  exists xs st' i args, prefs 0 (operands n) st = (xs, st') /\ form_of n xs = Some (i, args) /\
    Forall (fun a => ident_b a = true) args.
Proof.
  intros Hop H. unfold check_node in H.
  destruct (operands n) as [|a l] eqn:E; [exfalso; apply Hop; reflexivity|].
  cbv iota in H. destruct (prefs 0 (a :: l) st) as [xs st'] eqn:Hp.
  destruct (form_of n xs) as [[i args]|] eqn:Hf; [|discriminate].
  exists xs, st', i, args. split; [reflexivity|]. split; [exact Hf|].
  apply Forall_forall. intros x Hx. rewrite forallb_forall in H. apply H. exact Hx.
Qed.

(** Le théorème de nœud : la ligne imprimée est relue comme (classe de largeur, forme, nom, arguments). *)
Theorem node_line k w n st : w <> 0 -> operands n <> nil -> check_node n st = true ->
  exists xs st' i args,
    prefs 0 (operands n) st = (xs, st') /\ form_of n xs = Some (i, args) /\ grows st st' /\
    ps_decl (pnode 0 k w n st) = dline (tnm 0 k) w (fill (nth i tbl nil) args) :: ps_decl st' /\
    read dtbl (lex (dline (tnm 0 k) w (fill (nth i tbl nil) args))) = Some (lidx w i, app (hdr w (tnm 0 k)) args).
Proof.
  intros Hw Hop Hc. destruct (check_node_spec n st Hop Hc) as (xs & st' & i & args & Hp & Hf & Hid).
  exists xs, st', i, args. split; [exact Hp|]. split; [exact Hf|].
  split.
  - pose proof (grows_prefs 0 (operands n) st) as G. rewrite Hp in G. exact G.
  - exact (pnode_line 0 k w n st xs st' i args Hw Hop Hp Hf Hid).
Qed.

(** Le contrôle peut échouer : un nom libre avec un espace n'est pas un identifiant, « a_b » en est un. *)
Example check_node_pos : check_node (VAdd 8 (VVar "a_b" 8) (VVar "c" 8)) (mkPS 0 nil nil) = true.
Proof. vm_compute. reflexivity. Qed.
Example check_node_neg : check_node (VAdd 8 (VVar "a b" 8) (VVar "c" 8)) (mkPS 0 nil nil) = false.
Proof. vm_compute. reflexivity. Qed.
(** Un opérande de largeur nulle (nom vide) hors concaténation et égalité n'est pas un identifiant. *)
Example check_node_vide : check_node (VAdd 8 (VVar "#" 0) (VVar "c" 8)) (mkPS 0 nil nil) = false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions emit_lit_line.
Print Assumptions node_line.
