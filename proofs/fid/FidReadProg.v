(** T3, afficheur (palier 18), partie 6 : le programme de fils imprimé par [FidPrint3.pprog3], puis le module de [print_mod].

    [check_prog] est un calcul booléen sur le programme de fils [ws] rendu par [FidMod.mk_mod] : pour chaque nœud de largeur
    non nulle qui n'est pas un opérateur de l'extension M, les arguments de la forme d'expression sont des identifiants.
    [check_mod eff] le lance sur le [ws] de [mk_mod (kd_rule eff) (rule_outs eff)], avec l'état initial de [print_mod]
    ([init_ps]).  Il est exécuté sur le code extrait pour les 24 règles du processeur ([FidExtract.chk_lines],
    [scripts/fid-gen.sh --controle]).

    Si [check_prog] vaut vrai, [prog_line] démontre que la ligne imprimée pour chaque nœud de ce type est une ligne de
    [ps_decl (pprog3 …)], que le lecteur de FidReadTable.v la relit comme (classe de largeur, nom, forme, arguments) et que
    ces arguments sont les opérandes imprimés du nœud ([prefs 0 (operands n) …]).  [cut_line] fait de même (sans contrôle)
    pour les opérateurs M, imprimés comme des entrées libres [cut<n>_…] (le nom est [cut_name]).  [mod_line] passe au texte du
    module : [sv_rule3] l'imprime comme [print_mod], dont le bloc des déclarations est [String.concat nl (mod_decls …)], et la
    ligne de chaque nœud est dans [mod_decls].

    Ce que cela ne dit pas : que le texte détermine le constructeur du nœud (voir [FidReadPrint.form_of]), ni rien des
    lignes [assign], des ports et de l'ordre de ces blocs (hors [mod_decls]). *)

From Coq Require Import String Ascii List Arith Bool Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Lib.Struct Kami.Lib.ilist.
Require Import fid.FidSym fid.FidPrint fid.FidSVTree fid.FidFlat fid.FidMod fid.FidModAll fid.FidFresh fid.FidPrint2
  fid.FidPrint3 fid.FidRead fid.FidReadTable fid.FidReadPrint fid.FidReadDecl fid.FidReadLine.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition is_cut (n: sv) : bool :=
  match n with VMul _ _ _ | VUdiv _ _ _ | VSquot _ _ _ | VUmod _ _ | VSrem _ _ _ => true | _ => false end.

(** Contrôle d'un nœud du programme : sans ligne (largeur nulle) ou opérateur coupé, rien à contrôler. *)
Definition check_node3 (w: nat) (n: sv) (st: PS) : bool :=
  if Nat.eqb w 0 then true else if is_cut n then true else check_node n st.

Fixpoint check_prog (k: nat) (ws: list (nat * sv)) (st: PS) : bool :=
  match ws with
  | nil => true
  | (w, n) :: r => andb (check_node3 w n st) (check_prog (S k) r (pnode3 k w n st))
  end.

Lemma pprog3_app a : forall k b st, pprog3 k (app a b) st = pprog3 (k + length a) b (pprog3 k a st).
Proof.
  induction a as [|[w n] a IH]; intros k b st.
  - cbn [app length pprog3]. rewrite Nat.add_0_r. reflexivity.
  - cbn [app length pprog3]. rewrite IH. f_equal. lia.
Qed.

Lemma check_prog_at pre : forall k st w n post,
  check_prog k (app pre ((w, n) :: post)) st = true -> check_node3 w n (pprog3 k pre st) = true.
Proof.
  induction pre as [|[w0 n0] pre IH]; intros k st w n post H.
  - cbn [app check_prog pprog3] in *. apply andb_true_iff in H as [H _]. exact H.
  - cbn [app check_prog pprog3] in *. apply andb_true_iff in H as [_ H]. exact (IH _ _ _ _ _ H).
Qed.

Lemma pnode3_eq k w n st : is_cut n = false -> pnode3 k w n st = pnode 0 k w n st.
Proof. intro H. destruct n; try reflexivity; cbn [is_cut] in H; discriminate. Qed.

Lemma grows_pdecl nm w rhs st : grows st (pdecl nm w rhs st).
Proof. unfold pdecl. destruct (Nat.eqb w 0); [apply grows_refl|eapply grows_cons; reflexivity]. Qed.

Lemma grows_pnode3 k w n st : grows st (pnode3 k w n st).
Proof.
  destruct (is_cut n) eqn:E.
  - unfold pnode3. destruct n; cbn [is_cut] in E; try discriminate; cbv zeta beta iota;
      (eapply grows_trans; [apply grows_addvar|apply grows_pdecl]).
  - rewrite (pnode3_eq k w n st E). apply grows_pnode.
Qed.

Lemma grows_pprog3 ws : forall k st, grows st (pprog3 k ws st).
Proof.
  induction ws as [|[w n] r IH]; intros k st; cbn [pprog3]; [apply grows_refl|].
  eapply grows_trans; [apply grows_pnode3|apply IH].
Qed.

(** * Opérateurs coupés *)

Lemma all_idc_nstr n : all_idc (nstr n) = true.
Proof. unfold nstr. destruct (nat_str_ok 20 n) as [_ H]. exact H. Qed.

Lemma ident_cut k op : all_idc op = true -> ident_b ("cut" ++ nstr k ++ "_" ++ op) = true.
Proof.
  intro H. unfold ident_b. cbn [append String.eqb negb all_idc]. rewrite all_idc_app, all_idc_nstr.
  cbn [append all_idc]. rewrite H. reflexivity.
Qed.

Lemma addvar_decl nm w st : ps_decl (addvar nm w st) = ps_decl st.
Proof. unfold addvar. destruct (existsb _ _); reflexivity. Qed.

(** La copie d'un identifiant (indice 31 de [rtbl]). *)
Lemma copy_line k w nm st : w <> 0 -> ident_b nm = true ->
  ps_decl (pdecl ("t" ++ nstr k) w nm (addvar nm w st)) = dline (tnm 0 k) w nm :: ps_decl st /\
  read dtbl (lex (dline (tnm 0 k) w nm)) = Some (lidx w 31, app (hdr w (tnm 0 k)) [nm]).
Proof.
  intros Hw Hnm. split.
  - rewrite pdecl_decl by exact Hw. rewrite addvar_decl. reflexivity.
  - assert (E : fill (nth 31 rtbl nil) [nm] = nm) by (change (nth 31 rtbl nil) with [Hole]; cbn [fill]; apply append_nil_r).
    pose proof (line_read w (tnm 0 k) 31 [nm] Hw ltac:(lia) ltac:(reflexivity)
                (ident_t _ (ident_nstr _)) (Forall_cons _ Hnm (Forall_nil _))) as R.
    rewrite E in R. exact R.
Qed.

(** Le nom de l'entrée libre qui remplace un opérateur de l'extension M.  [VUdiv] et [VSquot] s'impriment tous deux [div],
    [VUmod] et [VSrem] tous deux [rem] : le texte ne distingue pas ces constructeurs. *)
Definition cut_op (n: sv) : string :=
  match n with
  | VMul _ _ _ => "mul"
  | VUdiv _ _ _ | VSquot _ _ _ => "div"
  | VUmod _ _ | VSrem _ _ _ => "rem"
  | _ => ""
  end.
Definition cut_name (n: sv) (k: nat) : string := "cut" ++ nstr k ++ "_" ++ cut_op n.

Theorem cut_line k w n st : is_cut n = true -> w <> 0 ->
  ps_decl (pnode3 k w n st) = dline (tnm 0 k) w (cut_name n k) :: ps_decl st /\
  read dtbl (lex (dline (tnm 0 k) w (cut_name n k))) =
    Some (lidx w 31, app (hdr w (tnm 0 k)) [cut_name n k]).
Proof.
  intros Hc Hw. unfold pnode3. destruct n; cbn [is_cut] in Hc; try discriminate; cbv zeta beta iota;
    match goal with |- context [cut_name ?m k] =>
      apply (copy_line k w (cut_name m k) st Hw); apply ident_cut; reflexivity end.
Qed.

(** * Le théorème de programme *)

Theorem prog_line k pre w n post st :
  check_prog k (app pre ((w, n) :: post)) st = true ->
  w <> 0 -> operands n <> nil -> is_cut n = false ->
  exists xs i args st',
    prefs 0 (operands n) (pprog3 k pre st) = (xs, st') /\
    form_of n xs = Some (i, args) /\
    In (dline (tnm 0 (k + length pre)) w (fill (nth i tbl nil) args))
       (ps_decl (pprog3 k (app pre ((w, n) :: post)) st)) /\
    read dtbl (lex (dline (tnm 0 (k + length pre)) w (fill (nth i tbl nil) args))) =
      Some (lidx w i, app (hdr w (tnm 0 (k + length pre))) args).
Proof.
  intros Hc Hw Hop Hnc.
  pose proof (check_prog_at pre k st w n post Hc) as Hn.
  unfold check_node3 in Hn. destruct (Nat.eqb w 0) eqn:E0; [apply Nat.eqb_eq in E0; contradiction|].
  rewrite Hnc in Hn.
  destruct (node_line (k + length pre) w n (pprog3 k pre st) Hw Hop Hn) as (xs & st' & i & args & Hp & Hf & Hg & Hd & Hr).
  exists xs, i, args, st'. split; [exact Hp|]. split; [exact Hf|]. split; [|exact Hr].
  rewrite pprog3_app. cbn [pprog3]. rewrite (pnode3_eq _ _ _ _ Hnc).
  destruct (grows_pprog3 post (S (k + length pre)) (pnode 0 (k + length pre) w n (pprog3 k pre st))) as [l Hl].
  rewrite Hl, Hd. apply in_or_app. right. left. reflexivity.
Qed.

(** * Le module imprimé *)

Definition init_ps (ws: list (nat * sv)) : PS := mkPS (List.length ws) nil nil.

Definition check_mod (eff: Eff) : bool :=
  match mk_mod (kd_rule eff) (rule_outs eff) with
  | Some (_, ws) => check_prog 0 ws (init_ps ws)
  | None => false
  end.

Lemma grows_p_outs : forall ns rs st, grows st (snd (p_outs ns rs st)).
Proof.
  induction ns as [|[nm w] ns IH]; intros rs st; destruct rs as [|r rs]; cbn [p_outs]; try apply grows_refl.
  pose proof (grows_pref 0 r st) as G1.
  destruct (pref 0 r st) as [x st1]; cbn [snd] in G1.
  pose proof (IH rs st1) as G2.
  destruct (p_outs ns rs st1) as [[ds asg] st2]; cbn [snd] in G2.
  destruct (Nat.eqb w 0); cbn [snd]; exact (grows_trans _ _ _ G1 G2).
Qed.

(** Les lignes de déclaration que [print_mod] écrit (dans l'ordre du texte) : celles de l'état final, renversées. *)
Definition mod_decls (eff: Eff) (rs: list sv) (ws: list (nat * sv)) : list string :=
  rev (ps_decl (snd (p_outs (out_names eff) rs (pprog3 0 ws (init_ps ws))))).

Lemma print_mod_decls name eff rs ws :
  exists pre post, print_mod name eff rs ws = pre ++ (String.concat nl (mod_decls eff rs ws) ++ post).
Proof.
  unfold print_mod, mod_decls, init_ps.
  destruct (p_outs (out_names eff) rs (pprog3 0 ws (mkPS (List.length ws) nil nil))) as [[outs asg] st2].
  cbn [snd].
  exists ("module fid_" ++ name ++ " (" ++ nl ++ String.concat ("," ++ nl) (app (map decl_in (rev (ps_vars st2))) outs)
          ++ nl ++ ");" ++ nl).
  exists (nl ++ String.concat nl asg ++ nl
          ++ (match e_fail eff with nil => "" | l => "  // NON PRIS EN CHARGE : " ++ String.concat ", " l ++ nl end)
          ++ "endmodule" ++ nl).
  repeat rewrite ?sassoc. reflexivity.
Qed.

Theorem mod_line name eff s : sv_rule3 name eff = Some s -> check_mod eff = true ->
  exists rs ws, mk_mod (kd_rule eff) (rule_outs eff) = Some (rs, ws) /\ s = print_mod name eff rs ws /\
    (exists pre post, s = pre ++ (String.concat nl (mod_decls eff rs ws) ++ post)) /\
    forall pre0 w n post0, ws = app pre0 ((w, n) :: post0) -> w <> 0 -> operands n <> nil -> is_cut n = false ->
      exists xs st' i args,
        prefs 0 (operands n) (pprog3 0 pre0 (init_ps ws)) = (xs, st') /\ form_of n xs = Some (i, args) /\
        In (dline (tnm 0 (length pre0)) w (fill (nth i tbl nil) args)) (mod_decls eff rs ws) /\
        read dtbl (lex (dline (tnm 0 (length pre0)) w (fill (nth i tbl nil) args))) =
          Some (lidx w i, app (hdr w (tnm 0 (length pre0))) args).
Proof.
  intros Hs Hc. destruct (sv_rule3_of_mk_mod name eff s Hs) as (rs & ws & Hmk & Hsm).
  exists rs, ws. split; [exact Hmk|]. split; [exact Hsm|]. split.
  - rewrite Hsm. apply print_mod_decls.
  - intros pre0 w n post0 Hws Hw Hop Hnc. subst ws.
    unfold check_mod in Hc. rewrite Hmk in Hc.
    destruct (prog_line 0 pre0 w n post0 (init_ps (app pre0 ((w, n) :: post0))) Hc Hw Hop Hnc)
      as (xs & i & args & st' & Hp & Hf & Hin & Hr).
    exists xs, st', i, args. split; [exact Hp|]. split; [exact Hf|]. split; [|exact Hr].
    unfold mod_decls. apply (proj1 (in_rev _ _)).
    destruct (grows_p_outs (out_names eff) rs (pprog3 0 (app pre0 ((w, n) :: post0)) (init_ps (app pre0 ((w, n) :: post0)))))
      as [l Hl].
    rewrite Hl. apply in_or_app. right. exact Hin.
Qed.

Print Assumptions cut_line.
Print Assumptions prog_line.
Print Assumptions mod_line.
