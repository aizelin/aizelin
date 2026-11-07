(** T3, palier 12 : composition « trace de Kami ⇒ sorties du module assemblé » pour une règle sans registre natif.

    Les paliers précédents ont démontré deux moitiés :
    - [FidGlue.rule_conv] (avec [FidAR], [FidRho]) : toute trace [SemAction] d'une règle concrète du processeur
      aplati a pour effets ceux de l'évaluateur symbolique ([symRule]) sous la valuation [rho_of oldRegs calls] ;
    - [FidModAll.asm_rule_sound] (avec [FidFresh], palier 11) : le module assemblé à partir de ces effets calcule
      la garde et les écritures de l'évaluateur symbolique.

    Ce fichier les compose : pour toute trace de la règle, il existe un environnement du module (cohérent avec la
    valuation aux noms de la table de genres) sous lequel la sortie de garde vaut 1 et, pour chaque registre fusionné,
    la sortie d'écriture vaut 1 ssi la trace écrit ce registre, avec la valeur (codée) qu'elle écrit. *)

From Coq Require Import String List ZArith Bool.
Require Import Kami.Syntax Kami.Lib.FMap Kami.Lib.Word Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVTree fid.FidFlat fid.FidPrint fid.FidMerge
  fid.FidMergeN fid.FidMod fid.FidModAll fid.FidRun fid.FidAR fid.FidConv fid.FidRho fid.FidGlue fid.FidFresh.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** La liste littérale [rl] de [FidAR] (celle de [ARrule]) est celle du contrôle (axiome [eq_rect_eq] seul). *)
Lemma rl_eq : rl = getRules flat.
Proof. vm_compute. reflexivity. Qed.

(** * Écritures activées *)

Section Lk.
  Variable rho : forall k, string -> type k.

  Lemma enW_in ws r e : In (r, e) (enW rho ws) <->
    exists c k v, In (c, r, existT (fun k => SE k) k v) ws /\ den rho c = true /\
                  e = existT (fun k => fullType type k) (SyntaxKind k) (den rho v).
  Proof.
    induction ws as [|[[c r'] [k v]] t IH]; cbn [enW]; split.
    - intro H. destruct H.
    - intros (c & k & v & H & _). destruct H.
    - destruct (den rho c) eqn:Hc.
      + intros [H|H].
        * injection H as <- <-. exists c, k, v. split; [left; reflexivity|]. split; [exact Hc|reflexivity].
        * apply IH in H. destruct H as (c1 & k1 & v1 & H1 & H2 & H3). exists c1, k1, v1.
          split; [right; exact H1|]. split; assumption.
      + intro H. apply IH in H. destruct H as (c1 & k1 & v1 & H1 & H2 & H3). exists c1, k1, v1.
        split; [right; exact H1|]. split; assumption.
    - intros (c1 & k1 & v1 & H1 & H2 & H3). destruct H1 as [H1|H1].
      + injection H1 as Ec Er Es. subst c1 r'.
        subst k1. apply (Eqdep_dec.inj_pair2_eq_dec _ decKind) in H. subst v1. subst e. rewrite H2. left. reflexivity.
      + destruct (den rho c) eqn:Hc.
        * right. apply IH. exists c1, k1, v1. split; [exact H1|]. split; assumption.
        * apply IH. exists c1, k1, v1. split; [exact H1|]. split; assumption.
  Qed.
End Lk.

Lemma lkW_some r (l: list (string * { k : FullKind & fullType type k })) e : lkW r l = Some e -> In (r, e) l.
Proof.
  induction l as [|[r' v] t IH]; cbn [lkW]; [discriminate|].
  destruct (String.eqb r r') eqn:E; intro H.
  - injection H as <-. apply String.eqb_eq in E. subst. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma lkW_of_in r (l: list (string * { k : FullKind & fullType type k })) e :
  NoDup (map fst l) -> In (r, e) l -> lkW r l = Some e.
Proof.
  induction l as [|[r' v] t IH]; cbn [lkW map]; intros Hnd Hin; [destruct Hin|].
  inversion Hnd as [|? ? Hn Hnd']; subst. cbn [fst] in Hn.
  destruct (String.eqb r r') eqn:E.
  - apply String.eqb_eq in E. subst. destruct Hin as [H|H].
    + injection H as <-. reflexivity.
    + exfalso. apply Hn. change r' with (fst (r', e)). apply in_map. exact H.
  - destruct Hin as [H|H].
    + injection H as <- _. rewrite String.eqb_refl in E. discriminate.
    + apply IH; assumption.
Qed.

(** Sorties d'écriture d'un registre fusionné vues depuis les écritures [upd] d'une trace : la sortie de condition
    vaut 1 ssi la trace écrit le registre, et la sortie de valeur est alors la valeur codée écrite. *)
Fixpoint ents_upd (M: sv -> Z) (upd: UpdatesT) (mw: list WEnt) (rs: list sv) : Prop :=
  match mw, rs with
  | nil, nil => True
  | (r, existT _ k (c, v)) :: mr, rc :: rv :: rest =>
    ((M rc = 1 <-> exists x, M.find r upd = Some (existT (fun k => fullType type k) (SyntaxKind k) x)) /\
     (M rc = 1 -> exists x, M.find r upd = Some (existT (fun k => fullType type k) (SyntaxKind k) x) /\ M rv = encK k x))
    /\ ents_upd M upd mr rest
  | _, _ => False
  end.

Lemma ents_upd_of rho (M: sv -> Z) (l: list Item) (upd: UpdatesT)
  (Hup: forall r1, M.find r1 upd = lkW r1 (enW rho l)) (Hnd: NoDup (map fst (enW rho l))) :
  forall mw rs, ents_sem rho M l mw rs -> ents_upd M upd mw rs.
Proof.
  intro mw. induction mw as [|[r [k [c v]]] mr IH]; intros rs H; cbn [ents_sem] in H; cbn [ents_upd].
  - destruct rs; [exact I|destruct H].
  - destruct rs as [|rc [|rv rest]]; [destruct H|destruct H|].
    destruct H as [[[A1 A2] B] H'].
    split.
    + split.
      * split; intro Hm.
        -- destruct (B Hm) as (c' & v' & Hin & Hc' & Hv'). exists (den rho v'). rewrite (Hup r).
           apply (lkW_of_in r _ _ Hnd). apply enW_in. exists c', k, v'. split; [exact Hin|]. split; [exact Hc'|reflexivity].
        -- destruct Hm as [x Hx]. rewrite Hup in Hx. apply lkW_some in Hx. apply enW_in in Hx.
           destruct Hx as (c1 & k1 & v1 & Hin & Hc1 & He). apply A2. exists c1, k1, v1. split; assumption.
      * intro Hm. destruct (B Hm) as (c' & v' & Hin & Hc' & Hv'). exists (den rho v'). split; [|exact Hv'].
        rewrite Hup. apply lkW_of_in; [exact Hnd|]. apply enW_in. exists c', k, v'.
        split; [exact Hin|]. split; [exact Hc'|reflexivity].
    + exact (IH _ H').
Qed.

(** * Appels : les sorties de condition reflètent les méthodes appelées par la trace *)

Fixpoint call_pairs (l: list CallItem) (rs: list sv) : list (string * sv) :=
  match l, rs with
  | (_, m, _, _, _) :: l', rc :: _ :: rest => (m, rc) :: call_pairs l' rest
  | _, _ => nil
  end.

Lemma enC_fst rho (l: list CallItem) m : In m (map fst (enC rho l)) <->
  exists c sg n a, In (c, m, sg, n, a) l /\ den rho c = true.
Proof.
  induction l as [|[[[[c m'] sg] n'] a] t IH]; cbn [enC].
  - split; [intro H0; destruct H0|intros (c & sg & n & a & H & _); destruct H].
  - destruct (den rho c) eqn:Hc; cbn [map fst In]; split.
    + intros [H|H].
      * subst m'. exists c, sg, n', a. split; [left; reflexivity|exact Hc].
      * apply IH in H. destruct H as (c1 & sg1 & n1 & a1 & H1 & H2). exists c1, sg1, n1, a1. split; [right; exact H1|exact H2].
    + intros (c1 & sg1 & n1 & a1 & H1 & H2). destruct H1 as [H1|H1].
      * injection H1 as <- <- _ _ _. left. reflexivity.
      * right. apply IH. exists c1, sg1, n1, a1. split; assumption.
    + intro H. apply IH in H. destruct H as (c1 & sg1 & n1 & a1 & H1 & H2). exists c1, sg1, n1, a1. split; [right; exact H1|exact H2].
    + intros (c1 & sg1 & n1 & a1 & H1 & H2). destruct H1 as [H1|H1].
      * injection H1 as <- <- _ _ _. rewrite Hc in H2. discriminate.
      * apply IH. exists c1, sg1, n1, a1. split; assumption.
Qed.

Lemma call_pairs_sem rho (M: sv -> Z) (l: list CallItem) : forall rs, calls_sem rho M l rs ->
  (forall m rc, In (m, rc) (call_pairs l rs) -> exists c sg n a, In (c, m, sg, n, a) l /\ M rc = encK Bool (den rho c)) /\
  (forall c m sg n a, In (c, m, sg, n, a) l -> exists rc, In (m, rc) (call_pairs l rs) /\ M rc = encK Bool (den rho c)).
Proof.
  induction l as [|[[[[c m'] sg] n'] a] t IH]; intros rs H.
  - destruct rs; [|destruct H]. split; [intros m rc H0; destruct H0|intros c m sg n a H0; destruct H0].
  - destruct a as [k v]. destruct rs as [|rc [|ra rest]]; try (destruct H; fail).
    cbn [calls_sem] in H. destruct H as (Hc & Ha & H'). destruct (IH _ H') as [P1 P2].
    cbn [call_pairs]. split.
    + intros m rc0 [Hi|Hi].
      * injection Hi as <- <-. exists c, sg, n', (existT _ k v). split; [left; reflexivity|exact Hc].
      * destruct (P1 _ _ Hi) as (c1 & sg1 & n1 & a1 & H1 & H2). exists c1, sg1, n1, a1. split; [right; exact H1|exact H2].
    + intros c1 m sg1 n1 a1 Hi. destruct Hi as [Hi|Hi].
      * injection Hi as <- <- _ _ _. exists rc. split; [left; reflexivity|exact Hc].
      * destruct (P2 _ _ _ _ _ Hi) as (rc1 & H1 & H2). exists rc1. split; [right; exact H1|exact H2].
Qed.

Definition calls_trace (M: sv -> Z) (calls: MethsT) (pairs: list (string * sv)) : Prop :=
  (forall m rc, In (m, rc) pairs -> M rc = 1 -> M.find m calls <> None) /\
  (forall m, M.find m calls <> None -> exists rc, In (m, rc) pairs /\ M rc = 1).

Lemma calls_trace_of rho (M: sv -> Z) (calls: MethsT) (l: list CallItem) rs (Hcs: calls_sem rho M l rs)
  (Cl: forall m, M.find m calls = None <-> ~ In m (map fst (enC rho l))) :
  calls_trace M calls (call_pairs l rs).
Proof.
  destruct (call_pairs_sem rho M l rs Hcs) as [P1 P2]. split.
  - intros m rc Hin Hm1. destruct (P1 _ _ Hin) as (c & sg & n & a & Hl & Hc). cbn [encK] in Hc.
    intro Hnone. apply Cl in Hnone. apply Hnone. apply enC_fst. exists c, sg, n, a. split; [exact Hl|].
    destruct (den rho c); [reflexivity|]. rewrite Hm1 in Hc. cbn in Hc. discriminate.
  - intros m Hne. destruct (in_dec String.string_dec m (map fst (enC rho l))) as [Hi|Hn].
    + apply enC_fst in Hi. destruct Hi as (c & sg & n & a & Hl & Hc).
      destruct (P2 _ _ _ _ _ Hl) as (rc & Hr & Hm). exists rc. split; [exact Hr|].
      rewrite Hm, Hc. reflexivity.
    + exfalso. apply Hne. apply Cl. exact Hn.
Qed.

Lemma symRule_runE (r: Kami.Lib.Struct.Attribute (Action Void)) :
  symRule r = runE (Kami.Lib.Struct.attrType r SE) eTrue 0.
Proof.
  unfold symRule, runE. destruct (symA (Kami.Lib.Struct.attrType r SE) eTrue 0 eff0) as [[a b] c]. reflexivity.
Qed.

(** Composition : pour toute trace [SemAction] d'une règle du processeur aplati (sans registre natif), il existe un
    environnement du module assemblé, cohérent avec la valuation de la trace aux noms de la table de genres, sous
    lequel la sortie de garde vaut 1 et chaque sortie d'écriture reflète exactement les écritures de la trace.
    Hypothèses : [ARrule nm] et [NoNDrule nm] (démontrés règle par règle, FidAR/FidGlue), et le contrôle exécuté
    [forallb rule_full (getRules flat) = true] (écrit tel quel). *)
Theorem rule_fidelity nm r (Hr: rule_of nm = Some r) (HAR: ARrule nm) (HN: NoNDrule nm)
  (Hchk: forallb rule_full (getRules flat) = true)
  oldRegs (HB: forall r0 k, In (r0, k) decl -> exists v, M.find r0 oldRegs = Some (existT _ (SyntaxKind k) v))
  upd calls rv (Sm: SemAction oldRegs (Kami.Lib.Struct.attrType r type) upd calls rv) :
  exists (env: string -> Z) (rs: list sv) (ws: list (nat * sv)) (rg: sv) (rw rc rn: list sv),
    mk_mod (kd_rule (symRule r)) (rule_outs (symRule r)) = Some (rs, ws) /\
    rs = rg :: (rw ++ (rc ++ rn)) /\
    (let M := fun r0 => evs (env_total env (evprog env ws)) r0 in
     M rg = 1 /\ ents_upd M upd (rev (merge_writes (e_writes (symRule r)) nil)) rw /\
     calls_trace M calls (call_pairs (e_calls (symRule r)) rc)).
Proof.
  assert (Hin: In r (getRules flat)).
  { unfold rule_of in Hr. apply find_some in Hr as [Hr _]. rewrite <- rl_eq. exact Hr. }
  assert (Hf: rule_full r = true) by (rewrite forallb_forall in Hchk; exact (Hchk _ Hin)).
  unfold rule_full in Hf. apply andb_true_iff in Hf as [Hok Htr].
  destruct (rule_translated_mk_mod r Htr) as (rs & ws & Hm).
  destruct (rule_ok_hyps r Hok) as [HK Hfr].
  destruct (henv_kd_sat (rho_of oldRegs calls) (kd_rule (symRule r))) as [env Henv].
  pose proof (asm_rule_sound (kd_rule (symRule r)) (rho_of oldRegs calls) env Henv (symRule r) rs ws HK Hm Hfr)
    as (rg & rw & rc & rn & Hrs & Hg & Hw & Hc & Hn).
  cbn zeta in Hg, Hw.
  pose proof (rule_conv nm r Hr HAR HN oldRegs HB eTrue 0 upd calls rv Sm eq_refl) as (G & ND & NDc & Rv & Upd & Cl).
  cbn zeta in G, ND, Upd, Cl. rewrite <- symRule_runE in G, ND, Upd, Cl.
  exists env, rs, ws, rg, rw, rc, rn. split; [exact Hm|]. split; [exact Hrs|]. cbn zeta. split; [|split].
  - rewrite Hg, G. reflexivity.
  - exact (ents_upd_of (rho_of oldRegs calls) _ (e_writes (symRule r)) upd Upd ND _ _ Hw).
  - exact (calls_trace_of (rho_of oldRegs calls) _ calls (e_calls (symRule r)) rc Hc Cl).
Qed.

Print Assumptions rule_fidelity.

(** Les hypothèses de [rule_fidelity] sont disponibles pour 16 règles : [ARrule] (FidAR) et [NoNDrule] (FidGlue).
    ([irqSample] lit l'oracle du timer ; les règles natives et les deux retraits suivent d'autres théorèmes.) *)
Definition fidelity_execBypass := fun r (Hr: rule_of "execBypass" = Some r) => rule_fidelity "execBypass" r Hr ar_execBypass nond_execBypass.
Definition fidelity_pgmInitRq := fun r (Hr: rule_of "pgmInitRq" = Some r) => rule_fidelity "pgmInitRq" r Hr ar_pgmInitRq nond_pgmInitRq.
Definition fidelity_pgmInitRqEnd := fun r (Hr: rule_of "pgmInitRqEnd" = Some r) => rule_fidelity "pgmInitRqEnd" r Hr ar_pgmInitRqEnd nond_pgmInitRqEnd.
Definition fidelity_wrongEpoch := fun r (Hr: rule_of "wrongEpoch" = Some r) => rule_fidelity "wrongEpoch" r Hr ar_wrongEpoch nond_wrongEpoch.
Definition fidelity_decodeLd := fun r (Hr: rule_of "decodeLd" = Some r) => rule_fidelity "decodeLd" r Hr ar_decodeLd nond_decodeLd.
Definition fidelity_decodeSt := fun r (Hr: rule_of "decodeSt" = Some r) => rule_fidelity "decodeSt" r Hr ar_decodeSt nond_decodeSt.
Definition fidelity_decodeNm := fun r (Hr: rule_of "decodeNm" = Some r) => rule_fidelity "decodeNm" r Hr ar_decodeNm nond_decodeNm.
Definition fidelity_modifyPc := fun r (Hr: rule_of "modifyPc" = Some r) => rule_fidelity "modifyPc" r Hr ar_modifyPc nond_modifyPc.
Definition fidelity_execNm := fun r (Hr: rule_of "execNm" = Some r) => rule_fidelity "execNm" r Hr ar_execNm nond_execNm.
Definition fidelity_reqLd := fun r (Hr: rule_of "reqLd" = Some r) => rule_fidelity "reqLd" r Hr ar_reqLd nond_reqLd.
Definition fidelity_reqSt := fun r (Hr: rule_of "reqSt" = Some r) => rule_fidelity "reqSt" r Hr ar_reqSt nond_reqSt.
Definition fidelity_repSt := fun r (Hr: rule_of "repSt" = Some r) => rule_fidelity "repSt" r Hr ar_repSt nond_repSt.
Definition fidelity_repLdZ := fun r (Hr: rule_of "repLdZ" = Some r) => rule_fidelity "repLdZ" r Hr ar_repLdZ nond_repLdZ.
Definition fidelity_repLd := fun r (Hr: rule_of "repLd" = Some r) => rule_fidelity "repLd" r Hr ar_repLd nond_repLd.
Definition fidelity_reqStF := fun r (Hr: rule_of "reqStF" = Some r) => rule_fidelity "reqStF" r Hr ar_reqStF nond_reqStF.
Definition fidelity_reqLdF := fun r (Hr: rule_of "reqLdF" = Some r) => rule_fidelity "reqLdF" r Hr ar_reqLdF nond_reqLdF.
