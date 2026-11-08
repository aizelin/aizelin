(** T3, afficheur (palier 18), partie 6 : le programme de fils imprimé par [FidPrint3.pprog3].

    [check_prog] est un calcul booléen sur le programme de fils [ws] rendu par [FidMod.mk_mod] (même état initial que
    [FidPrint3.print_mod]) : pour chaque nœud de largeur non nulle qui n'est pas un opérateur de l'extension M, les
    arguments de la forme d'expression sont des identifiants.  Il est exécuté sur le code extrait pour les 24 règles du
    processeur ([FidExtract.chk_lines], [scripts/fid-gen.sh --controle]).

    Si [check_prog] vaut vrai, [prog_line] démontre que la ligne imprimée pour chaque nœud de ce type est une ligne du
    texte du module et que le lecteur de FidReadTable.v la relit comme (classe de largeur, nom, forme, arguments) : le texte
    détermine la structure.  [cut_line] fait de même (sans contrôle) pour les opérateurs M, imprimés comme des entrées
    libres [cut<n>_…]. *)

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

Theorem cut_line k w n st : is_cut n = true -> w <> 0 ->
  exists nm, ps_decl (pnode3 k w n st) = dline (tnm 0 k) w nm :: ps_decl st /\
    read dtbl (lex (dline (tnm 0 k) w nm)) = Some (lidx w 31, app (hdr w (tnm 0 k)) [nm]).
Proof.
  intros Hc Hw. unfold pnode3. destruct n; cbn [is_cut] in Hc; try discriminate; cbv zeta beta iota;
    match goal with |- context [addvar ?nm _ _] => exists nm; apply (copy_line k w nm st Hw); apply ident_cut; reflexivity end.
Qed.

(** * Le théorème de programme *)

Theorem prog_line k pre w n post st :
  check_prog k (app pre ((w, n) :: post)) st = true ->
  w <> 0 -> operands n <> nil -> is_cut n = false ->
  exists xs i args,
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
  exists xs, i, args. split; [exact Hf|]. split; [|exact Hr].
  rewrite pprog3_app. cbn [pprog3]. rewrite (pnode3_eq _ _ _ _ Hnc).
  destruct (grows_pprog3 post (S (k + length pre)) (pnode 0 (k + length pre) w n (pprog3 k pre st))) as [l Hl].
  rewrite Hl, Hd. apply in_or_app. right. left. reflexivity.
Qed.

Print Assumptions cut_line.
Print Assumptions prog_line.
