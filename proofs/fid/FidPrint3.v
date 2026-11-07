(** T3, palier 17 : les références SystemVerilog sont imprimées depuis le module structuré prouvé ([FidMod.mk_mod]).

    Jusqu'au palier 16, [FidPrint2.sv_rule2] imprimait chaque expression avec son propre aplatissement : le texte
    vérifié par Yosys et la structure dont les paliers 7 à 16 démontrent la correction ([mk_mod (kd_rule eff)
    (rule_outs eff)]) étaient deux calculs distincts, reliés seulement par l'afficheur.  [sv_rule3] imprime
    directement le programme de fils [ws] et les références de sortie [rs] rendus par [mk_mod] : un fil par nœud,
    dans l'ordre de [evprog], puis une affectation par sortie, dans l'ordre de [rule_outs].  Ce qui reste hors preuve
    est l'afficheur d'un nœud ([FidPrint2.pnode] : un opérateur de [sv] vers son texte SystemVerilog) et des noms.

    Les opérateurs de l'extension M ([VMul], [VUdiv], [VSquot], [VUmod], [VSrem]) sont imprimés comme des entrées
    libres [cut<n>_mul|div|rem], comme avant : le solveur ne compare pas deux diviseurs de structures différentes,
    et la branche M de [mkTop.v] est démontrée égale à l'ISA à part ([scripts/formal-m.sh]). *)

From Coq Require Import String List ZArith Arith.
Require Import Kami.Lib.Word Kami.Syntax Kami.Lib.Struct.
Require Import fid.FidSym fid.FidPrint fid.FidSVTree fid.FidFlat fid.FidMod fid.FidModAll fid.FidFresh fid.FidPrint2.
Import ListNotations.
Local Open Scope string_scope.

(** Un nœud du programme de [mk_mod] (base 0 : les fils sont numérotés comme dans [evprog]). *)
Definition pnode3 (k w: nat) (n: sv) (st: PS) : PS :=
  let cutin := fun op => let nm := "cut" ++ nstr k ++ "_" ++ op in pdecl ("t" ++ nstr k) w nm (addvar nm w st) in
  match n with
  | VMul _ _ _ => cutin "mul"
  | VUdiv _ _ _ | VSquot _ _ _ => cutin "div"
  | VUmod _ _ | VSrem _ _ _ => cutin "rem"
  | _ => pnode 0 k w n st
  end.

Fixpoint pprog3 (k: nat) (ws: list (nat * sv)) (st: PS) : PS :=
  match ws with
  | nil => st
  | (w, n) :: r => pprog3 (S k) r (pnode3 k w n st)
  end.

(** Noms et largeurs des sorties, dans l'ordre de [rule_outs]. *)
Definition names_w (mw: list WEnt) : list (string * nat) :=
  flat_map (fun x => match x with (r, existT _ k _) => [("we_" ++ sanit r, 1); ("wv_" ++ sanit r, kw k)] end) mw.
Definition names_c (l: list CallItem) : list (string * nat) :=
  flat_map (fun x => match x with (_, m, _, n, existT _ k _) =>
    [("ce" ++ nstr n ++ "_" ++ sanit m, 1); ("ca" ++ nstr n ++ "_" ++ sanit m, kw k)] end) l.
Definition names_n (mn: list FidPrint.NEnt) : list (string * nat) :=
  flat_map (fun x => match x with (r, _) => [("we_" ++ sanit r, 1); ("wvv_" ++ sanit r, 1); ("wvd_" ++ sanit r, 32)] end) mn.
Definition out_names (eff: Eff) : list (string * nat) :=
  ("guard", 1) :: (names_w (rev (merge_writes (e_writes eff) nil))
                   ++ (names_c (e_calls eff) ++ names_n (rev (FidPrint.merge_nwrites (e_nwrites eff) nil)))).

(** Une affectation par sortie de largeur non nulle ; le nom et la référence sont pris dans le même ordre. *)
Fixpoint p_outs (ns: list (string * nat)) (rs: list sv) (st: PS) : list string * list string * PS :=
  match ns, rs with
  | (nm, w) :: ns', r :: rs' =>
    let '(x, st) := pref 0 r st in
    let '(ds, asg, st) := p_outs ns' rs' st in
    if Nat.eqb w 0 then (ds, asg, st)
    else (decl_out w nm :: ds, ("  assign " ++ nm ++ " = " ++ x ++ ";") :: asg, st)
  | _, _ => (nil, nil, st)
  end.

Definition print_mod (name: string) (eff: Eff) (rs: list sv) (ws: list (nat * sv)) : string :=
  let st1 := pprog3 0 ws (mkPS (List.length ws) nil nil) in
  let '(outs, asg, st2) := p_outs (out_names eff) rs st1 in
  let ins := map decl_in (rev (ps_vars st2)) in
  "module fid_" ++ name ++ " (" ++ nl ++ String.concat ("," ++ nl) (ins ++ outs) ++ nl ++ ");" ++ nl
  ++ String.concat nl (rev (ps_decl st2)) ++ nl
  ++ String.concat nl asg ++ nl
  ++ (match e_fail eff with nil => "" | l => "  // NON PRIS EN CHARGE : " ++ String.concat ", " l ++ nl end)
  ++ "endmodule" ++ nl.

Definition sv_rule3 (name: string) (eff: Eff) : option string :=
  match mk_mod (kd_rule eff) (rule_outs eff) with
  | Some (rs, ws) => Some (print_mod name eff rs ws)
  | None => None
  end.

(** Le texte imprimé est celui du module dont [FidModAll.asm_rule_sound] et [FidComposeA.rule_fidelity_args]
    parlent : mêmes fils [ws], mêmes références de sortie [rs]. *)
Lemma sv_rule3_of_mk_mod name eff s : sv_rule3 name eff = Some s ->
  exists rs ws, mk_mod (kd_rule eff) (rule_outs eff) = Some (rs, ws) /\ s = print_mod name eff rs ws.
Proof.
  unfold sv_rule3. destruct (mk_mod (kd_rule eff) (rule_outs eff)) as [[rs ws]|]; [|discriminate].
  intro H. injection H as <-. exists rs, ws. split; reflexivity.
Qed.

(** Autant de noms que de sorties : aucune sortie n'est perdue ni décalée à l'impression. *)
Lemma names_w_length mw : List.length (names_w mw) = List.length (mw_outs mw).
Proof.
  unfold names_w, mw_outs. induction mw as [|[r [k [c v]]] t IH]; cbn [flat_map]; [reflexivity|].
  rewrite !length_app, IH. reflexivity.
Qed.

Lemma names_c_length l : List.length (names_c l) = List.length (call_outs l).
Proof.
  unfold names_c, call_outs. induction l as [|[[[[c m] s] n] [k v]] t IH]; cbn [flat_map]; [reflexivity|].
  rewrite !length_app, IH. reflexivity.
Qed.

Lemma names_n_length mn : List.length (names_n mn) = List.length (nw_outs mn).
Proof.
  unfold names_n, nw_outs. induction mn as [|[r [[c b] p]] t IH]; cbn [flat_map]; [reflexivity|].
  rewrite !length_app, IH. reflexivity.
Qed.

Lemma out_names_length eff : List.length (out_names eff) = List.length (rule_outs eff).
Proof.
  unfold out_names, rule_outs. cbn [List.length]. f_equal. rewrite !length_app.
  rewrite names_w_length, names_c_length, names_n_length. reflexivity.
Qed.

Print Assumptions out_names_length.
