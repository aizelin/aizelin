(** T3, palier 19, partie 3 : le contrôle exécuté sur le code extrait.

    [text_ok nm eff] relit le texte que [FidPrint3.print_mod] écrit pour la règle (celui des références [FID_SV=3]) avec
    la spécification [FidSVText.read_mod] et le confronte au programme de fils de [mk_mod] par [FidSVCheck.validate].
    [chk_text nm] le fait pour la règle de nom [nm] ; [FidExtract] l'extrait et [scripts/fid-gen.sh --controle]
    l'exécute pour les 24 règles.  [text_stage] ne sert qu'au diagnostic : il dit à quelle étape un échec se produit. *)

From Coq Require Import String List ZArith Bool.
Require Import Kami.Syntax Kami.Lib.Struct.
Require Import fid.FidSym fid.FidRun fid.FidSVTree fid.FidFlat fid.FidMod fid.FidModAll fid.FidFresh fid.FidPrint3
  fid.FidSVText fid.FidSVCheck.
Import ListNotations.

(** La table de genres est calculée une fois : [kd_rule eff] la recalcule à chaque consultation dans le code extrait
    (coût quadratique sur les grandes règles).  [kd_of (kd_table eff)] est [kd_rule eff] par définition. *)
Definition kd_of (t: list (string * Kind)) : string -> option Kind := fun x => assoc_kind x t.

Definition text_ok (nm: string) (eff: Eff) : bool :=
  let kd := kd_of (kd_table eff) in
  match mk_mod kd (rule_outs eff) with
  | Some (rs, ws) =>
    match read_mod (print_mod nm eff rs ws) with
    | Some m => validate kd (out_names eff) rs ws m
    | None => false
    end
  | None => false
  end.

Definition chk_text (nm: string) : bool :=
  match findRule nm with Some r => text_ok nm (symRule r) | None => false end.

(** Diagnostic : 0 accepté ; 1 règle absente ; 2 [mk_mod] échoue ; 3 lexeur ; 4 analyseur ; 5 [ws_ok] ; 6 références de
    sortie ; 7 longueurs ; 8 ports ; 9 liste des sorties ; 10 fils ; 11 affectations. *)
Definition validate_stage (kd: string -> option Kind) (os: list (string * nat)) (rs: list sv) (ws: list (nat * sv))
  (m: smod) : nat :=
  if negb (ws_ok kd ws) then 5
  else if negb (forallb (ref_chk kd ws (length ws)) rs) then 6
  else if negb (Nat.eqb (length os) (length rs)) then 7
  else match vports kd ws (binds ws rs) (m_ports m) nil nil nil with
       | Some (decl, outs, mp) =>
         let exp := expl os rs in
         if negb (peqb (rev outs) (map (fun t => (ename t, ewidth t)) exp)) then 9
         else match vwires ws (m_items m) decl outs mp with
              | Some (rest, mp') => if vassigns mp' exp rest then 0 else 11
              | None => 10
              end
       | None => 8
       end.

Definition text_stage (nm: string) : nat :=
  match findRule nm with
  | Some r =>
    let eff := symRule r in let kd := kd_of (kd_table eff) in
    match mk_mod kd (rule_outs eff) with
    | Some (rs, ws) =>
      let s := print_mod nm eff rs ws in
      match slex s with
      | Some ts => match p_mod ts with Some m => validate_stage kd (out_names eff) rs ws m | None => 4 end
      | None => 3
      end
    | None => 2
    end
  | None => 1
  end.

(** Le nombre de fils relus pour la règle (pour le compte rendu). *)
Definition text_items (nm: string) : nat :=
  match findRule nm with
  | Some r =>
    let eff := symRule r in
    match mk_mod (kd_of (kd_table eff)) (rule_outs eff) with
    | Some (rs, ws) => match read_mod (print_mod nm eff rs ws) with Some m => length (m_items m) | None => 0 end
    | None => 0
    end
  | None => 0
  end.
