(** T3, étape 3 (§5.10), palier 9 : les hypothèses [Hkind] et [fresh] de [asm_rule_sound] (FidModAll.v) sont
    démontrées, par calcul, pour les règles du processeur aplati que [tosv] traduit.

    Le palier 8 laissait deux hypothèses sur chaque règle : [Hkind (e_writes eff)] (les écritures d'un même registre
    ont le même genre) et [fresh] sur les arbres SV des sorties (aucun nom d'entrée ne commence par [#], le
    préfixe des fils engendrés).  On les remplace ici par des contrôleurs booléens ([hkind_b], [fresh_b]), dont la
    correction est démontrée, évalués par [vm_compute] sur les règles de [FidRun.flat].  Une règle que [tosv] ne
    traduit pas (aujourd'hui [execNm], à cause des opérateurs [Mul]/[Div]/[Rem]) a [tosv_list] = [None] : la
    deuxième hypothèse y est vide, mais [mk_mod] échoue et [asm_rule_sound] ne s'y applique pas ; le fait est
    démontré aussi ([translated_names]), pas supposé. *)

From Coq Require Import String List Bool ZArith.
Require Import Kami.Syntax Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSVTree fid.FidFlat fid.FidMerge fid.FidMod fid.FidModAll fid.FidRun fid.FidAR fid.FidARN fid.FidPrint.
Import ListNotations.
Local Open Scope list_scope.

(** * Contrôleur de [fresh] *)

Fixpoint fresh_b (v: sv) : bool :=
  match v with
  | VVar x _ => match unwn x with None => true | Some _ => false end
  | VLit _ _ => true
  | VNotB a => fresh_b a
  | VAndB a b => fresh_b a && fresh_b b
  | VOrB a b => fresh_b a && fresh_b b
  | VInv w a => fresh_b a
  | VNeg w a => fresh_b a
  | VAdd w a b => fresh_b a && fresh_b b
  | VSub w a b => fresh_b a && fresh_b b
  | VAnd a b => fresh_b a && fresh_b b
  | VOr a b => fresh_b a && fresh_b b
  | VXor a b => fresh_b a && fresh_b b
  | VSll w a b => fresh_b a && fresh_b b
  | VSrl a b => fresh_b a && fresh_b b
  | VSra w a b => fresh_b a && fresh_b b
  | VConcat w2 a b => fresh_b a && fresh_b b
  | VSlice w lo a => fresh_b a
  | VZext w a => fresh_b a
  | VSext w1 w2 a => fresh_b a
  | VIndex w a b => fresh_b a && fresh_b b
  | VUpdV w a b c => fresh_b a && fresh_b b && fresh_b c
  | VIndexC w sz a b => fresh_b a && fresh_b b
  | VUpdC w sz a b c => fresh_b a && fresh_b b && fresh_b c
  | VMux a b c => fresh_b a && fresh_b b && fresh_b c
  | VEq a b => fresh_b a && fresh_b b
  | VLt a b => fresh_b a && fresh_b b
  | VSlt w a b => fresh_b a && fresh_b b
  | VMul w a b => fresh_b a && fresh_b b
  | VUdiv w a b => fresh_b a && fresh_b b
  | VUmod a b => fresh_b a && fresh_b b
  | VSquot w a b => fresh_b a && fresh_b b
  | VSrem w a b => fresh_b a && fresh_b b
  end.

Lemma fresh_b_sound (v: sv) : fresh_b v = true -> fresh v.
Proof.
  induction v; cbn [fresh_b fresh]; intro H;
    repeat match goal with
           | H: _ && _ = true |- _ => apply andb_true_iff in H; destruct H
           end;
    try (destruct (unwn x); [discriminate|reflexivity]);
    repeat split; auto.
Qed.

Lemma fresh_list_sound (vs: list sv) : forallb fresh_b vs = true -> Forall fresh vs.
Proof.
  induction vs as [|v r IH]; intro H; constructor;
    cbn [forallb] in H; apply andb_true_iff in H; destruct H as [H1 H2];
    [exact (fresh_b_sound _ H1)|exact (IH H2)].
Qed.

(** * Contrôleur de [Hkind] *)

Definition kind_eqb (k1 k2: Kind) : bool := if decKind k1 k2 then true else false.

Lemma kind_eqb_true k1 k2 : kind_eqb k1 k2 = true -> k1 = k2.
Proof. unfold kind_eqb. destruct (decKind k1 k2) as [E|N]; [intros _; exact E|discriminate]. Qed.

Definition item_kind_ok (l: list Item) (it: Item) : bool :=
  let '(_, r, existT _ k _) := it in
  forallb (fun it2 => let '(_, r2, existT _ k2 _) := it2 in
                      if String.eqb r r2 then kind_eqb k k2 else true) l.

Definition hkind_b (l: list Item) : bool := forallb (item_kind_ok l) l.

Lemma hkind_b_sound (l: list Item) : hkind_b l = true -> Hkind l.
Proof.
  intros H c1 c2 r k1 k2 v1 v2 H1 H2. unfold hkind_b in H.
  rewrite forallb_forall in H. specialize (H _ H1). unfold item_kind_ok in H.
  rewrite forallb_forall in H. specialize (H _ H2). cbn in H.
  rewrite String.eqb_refl in H. exact (kind_eqb_true _ _ H).
Qed.

(** * Contrôle d'une règle *)

(** Palier 11 : genre des variables d'une règle.  Les noms viennent de [symA] : ["r_" ++ registre] (genre de [decl]),
    ["rvv_"]/["rvd_"] (registres natifs, [Bool] et [Bit 32]), ["c<n>_<méthode>"] (retour d'un appel, genre de la
    signature), ["nd<n>"] (lecture non déterministe).  [tosv_g] refuse une variable dont le genre ne concorde pas avec
    cette table : la table est donc validée par le contrôle lui-même, et les théorèmes d'assemblage ne supposent la
    cohérence de [env] qu'aux noms de la table (une hypothèse « pour tout genre » forcerait [env] à 0, le genre
    [Bit 0] n'ayant qu'une valeur : [FidKind.henv_forces_zero]). *)
Local Open Scope string_scope.

Fixpoint assoc_kind (x: string) (l: list (string * Kind)) : option Kind :=
  match l with
  | nil => None
  | (y, k) :: r => if String.eqb x y then Some k else assoc_kind x r
  end.

Definition kd_table (eff: Eff) : list (string * Kind) :=
  map (fun p => ("r_" ++ fst p, snd p)) decl ++
  flat_map (fun r => ("rvv_" ++ r, Bool) :: ("rvd_" ++ r, Bit 32) :: nil) ndecl ++
  map (fun c => let '(_, meth, sg, cnt, _) := c in ("c" ++ nstr cnt ++ "_" ++ meth, ret sg)) (e_calls eff) ++
  ("nd0"%string, Bool) :: nil.

Definition kd_rule (eff: Eff) : string -> option Kind := fun x => assoc_kind x (kd_table eff).

Definition rule_ok (r: Attribute (Action Void)) : bool :=
  let eff := symRule r in
  hkind_b (e_writes eff) &&
  match tosv_list (kd_rule eff) (rule_outs eff) with Some vs => forallb fresh_b vs | None => true end.

Definition rule_translated (r: Attribute (Action Void)) : bool :=
  let eff := symRule r in
  match tosv_list (kd_rule eff) (rule_outs eff) with Some _ => true | None => false end.

(** Palier 10 : [tosv_g true] traduit aussi [Mul]/[Div]/[Rem] ; [rule_full] ajoute à [rule_ok] que toutes les sorties de la
    règle sont traduites, donc que [mk_mod] réussit. *)
Definition rule_full (r: Attribute (Action Void)) : bool := rule_ok r && rule_translated r.

Lemma rule_translated_mk_mod (r: Attribute (Action Void)) : rule_translated r = true ->
  exists (rs: list sv) (ws: list (nat * sv)), mk_mod (kd_rule (symRule r)) (rule_outs (symRule r)) = Some (rs, ws).
Proof.
  unfold rule_translated, mk_mod. destruct (tosv_list (kd_rule (symRule r)) (rule_outs (symRule r))) as [vs|]; [|discriminate].
  intros _. destruct (flat_all vs nil) as [a b]. exists a, b. reflexivity.
Qed.

Theorem rule_ok_hyps (r: Attribute (Action Void)) : rule_ok r = true ->
  Hkind (e_writes (symRule r)) /\
  (forall vs, tosv_list (kd_rule (symRule r)) (rule_outs (symRule r)) = Some vs -> Forall fresh vs).
Proof.
  unfold rule_ok. intro H. apply andb_true_iff in H. destruct H as [H1 H2].
  refine (conj (hkind_b_sound _ H1) _). intros vs Hvs. rewrite Hvs in H2.
  exact (fresh_list_sound _ H2).
Qed.

