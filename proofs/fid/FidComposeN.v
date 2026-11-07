(** T3, palier 14 : composition « trace de Kami ⇒ sorties du module » pour les règles à registre natif
    ([instFetchRsIgnore], [instFetchRq], [instFetchRs], [pgmInitRs], [pgmInitRsEnd]).

    Même schéma que [FidCompose.rule_fidelity] (garde, écritures ordinaires, appels), avec en plus les écritures du
    registre natif [option (Bit 32)] : pour chaque registre natif fusionné, la sortie d'écriture vaut 1 ssi la trace
    l'écrit, la sortie de validité vaut alors 1 ssi la trace écrit [Some], et la sortie de charge est la valeur écrite.
    Les hypothèses de contrat sur [natSome]/[natIsSome]/[natPayload] sont celles de [FidGlueN.rule_convN]. *)

From Coq Require Import String List ZArith Bool.
Require Import Kami.Syntax Kami.Lib.FMap Kami.Lib.Word Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVTree fid.FidFlat fid.FidPrint fid.FidMerge
  fid.FidMergeN fid.FidMod fid.FidModAll fid.FidRun fid.FidAR fid.FidConv fid.FidRho fid.FidGlue fid.FidFresh
  fid.FidARN fid.FidConvN fid.FidGlueN fid.FidCompose.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Native.
  Variable rho : forall k, string -> type k.

  Lemma enN_in ns r b w : In (r, b, w) (enN rho ns) <->
    exists c p, In (c, r, b, p) ns /\ den rho c = true /\ w = den rho p.
  Proof.
    induction ns as [|[[[c r'] b'] p'] t IH]; cbn [enN]; split.
    - intro H. destruct H.
    - intros (c & p & H & _). destruct H.
    - destruct (den rho c) eqn:Hc.
      + intros [H|H].
        * injection H as <- <- <-. exists c, p'. split; [left; reflexivity|]. split; [exact Hc|reflexivity].
        * apply IH in H. destruct H as (c1 & p1 & H1 & H2 & H3). exists c1, p1.
          split; [right; exact H1|]. split; assumption.
      + intro H. apply IH in H. destruct H as (c1 & p1 & H1 & H2 & H3). exists c1, p1.
        split; [right; exact H1|]. split; assumption.
    - intros (c1 & p1 & H1 & H2 & H3). destruct H1 as [H1|H1].
      + injection H1 as <- <- <- <-. subst w. rewrite H2. left. reflexivity.
      + destruct (den rho c) eqn:Hc.
        * right. apply IH. exists c1, p1. split; [exact H1|]. split; assumption.
        * apply IH. exists c1, p1. split; [exact H1|]. split; assumption.
  Qed.

  Lemma enNv_in ns r e : In (r, e) (enNv rho ns) <->
    exists c b p, In (c, r, b, p) ns /\ den rho c = true /\
      e = existT (fun k => fullType type k) (@NativeKind (option (type (Bit 32))) None) (if b then Some (den rho p) else None).
  Proof.
    unfold enNv. rewrite in_map_iff. split.
    - intros ([[r1 b1] w1] & E & H). injection E as <- <-. apply enN_in in H.
      destruct H as (c & p & H1 & H2 & H3). exists c, b1, p. split; [exact H1|]. split; [exact H2|].
      subst w1. reflexivity.
    - intros (c & b & p & H1 & H2 & H3). exists (r, b, den rho p). split.
      + subst e. reflexivity.
      + apply enN_in. exists c, p. split; [exact H1|]. split; [exact H2|reflexivity].
  Qed.
End Native.

Definition NK : FullKind := @NativeKind (option (type (Bit 32))) None.

(** Écritures ordinaires d'une règle qui a aussi des écritures natives : [upd] est lié à l'union des deux listes. *)
Lemma ents_upd_all rho (M: sv -> Z) (l: list Item) (n: list (BExp * string * bool * SExp (Bit 32))) (upd: UpdatesT)
  (Hup: forall r1 e, M.find r1 upd = Some e <-> (In (r1, e) (enW rho l) \/ In (r1, e) (enNv rho n))) :
  forall mw rs, ents_sem rho M l mw rs -> ents_upd M upd mw rs.
Proof.
  intro mw. induction mw as [|[r [k [c v]]] mr IH]; intros rs H; cbn [ents_sem] in H; cbn [ents_upd].
  - destruct rs; [exact I|destruct H].
  - destruct rs as [|rc [|rv rest]]; [destruct H|destruct H|].
    destruct H as [[[A1 A2] B] H'].
    split.
    + split.
      * split; intro Hm.
        -- destruct (B Hm) as (c' & v' & Hin & Hc' & Hv'). exists (den rho v').
           apply Hup. left. apply enW_in. exists c', k, v'. split; [exact Hin|]. split; [exact Hc'|reflexivity].
        -- destruct Hm as [x Hx]. apply Hup in Hx. destruct Hx as [Hx|Hx].
           ++ apply enW_in in Hx. destruct Hx as (c1 & k1 & v1 & Hin & Hc1 & He). apply A2.
              exists c1, k1, v1. split; assumption.
           ++ apply enNv_in in Hx. destruct Hx as (c1 & b1 & p1 & Hin & Hc1 & He).
              exfalso. pose proof (f_equal (@projT1 _ _) He) as E. cbn in E. discriminate E.
      * intro Hm. destruct (B Hm) as (c' & v' & Hin & Hc' & Hv'). exists (den rho v'). split; [|exact Hv'].
        apply Hup. left. apply enW_in. exists c', k, v'. split; [exact Hin|]. split; [exact Hc'|reflexivity].
    + exact (IH _ H').
Qed.

(** Sorties d'un registre natif fusionné vues depuis les écritures [upd] de la trace. *)
Fixpoint ents_upd_n (M: sv -> Z) (upd: UpdatesT) (mw: list NEnt) (rs: list sv) : Prop :=
  match mw, rs with
  | nil, nil => True
  | (r, (c, b, p)) :: mr, rc :: rb :: rp :: rest =>
    ((M rc = 1 <-> exists x, M.find r upd = Some (existT (fun k => fullType type k) NK x)) /\
     (M rc = 1 -> exists x, M.find r upd = Some (existT (fun k => fullType type k) NK x) /\
        (match x with Some w => M rb = 1 /\ M rp = encK (Bit 32) w | None => M rb = 0 end)))
    /\ ents_upd_n M upd mr rest
  | _, _ => False
  end.

Lemma ents_upd_n_of rho (M: sv -> Z) (l: list Item) (n: list (BExp * string * bool * SExp (Bit 32))) (upd: UpdatesT)
  (Hup: forall r1 e, M.find r1 upd = Some e <-> (In (r1, e) (enW rho l) \/ In (r1, e) (enNv rho n))) :
  forall mw rs, ents_sem_n rho M (map nconv n) mw rs -> ents_upd_n M upd mw rs.
Proof.
  intro mw. induction mw as [|[r [[c b] p]] mr IH]; intros rs H; cbn [ents_sem_n] in H; cbn [ents_upd_n].
  - destruct rs; [exact I|destruct H].
  - destruct rs as [|rc [|rb [|rp rest]]]; [destruct H|destruct H|destruct H|].
    destruct H as [[[A1 A2] B] H'].
    split.
    + split.
      * split; intro Hm.
        -- destruct (B Hm) as (c' & b' & p' & Hin & Hc' & Hb' & Hp').
           apply in_map_iff in Hin. destruct Hin as ([[[c0 r0] b0] p0] & E & Hin0). cbn in E.
           injection E as <- <- <- <-. exists (if b0 then Some (den rho p0) else None).
           apply Hup. right. apply enNv_in. exists c0, b0, p0. split; [exact Hin0|]. split; [exact Hc'|reflexivity].
        -- destruct Hm as [x Hx]. apply Hup in Hx. destruct Hx as [Hx|Hx].
           ++ apply enW_in in Hx. destruct Hx as (c1 & k1 & v1 & Hin & Hc1 & He).
              exfalso. pose proof (f_equal (@projT1 _ _) He) as E. cbn in E. discriminate E.
           ++ apply enNv_in in Hx. destruct Hx as (c1 & b1 & p1 & Hin & Hc1 & He).
              apply A2. exists c1, (SConst (ConstBool b1)), p1. split; [|exact Hc1].
              apply in_map_iff. exists (c1, r, b1, p1). split; [reflexivity|exact Hin].
      * intro Hm. destruct (B Hm) as (c' & b' & p' & Hin & Hc' & Hb' & Hp').
        apply in_map_iff in Hin. destruct Hin as ([[[c0 r0] b0] p0] & E & Hin0). cbn in E.
        injection E as <- <- <- <-. exists (if b0 then Some (den rho p0) else None). split.
        -- apply Hup. right. apply enNv_in. exists c0, b0, p0. split; [exact Hin0|]. split; [exact Hc'|reflexivity].
        -- destruct b0; cbn [den encK] in Hb', Hp' |- *; [split; assumption|assumption].
    + exact (IH _ H').
Qed.

(** Composition pour une règle à registre natif. *)
Theorem rule_fidelity_native nm r (Hr: rule_of nm = Some r) (HAR: ARNrule nm) (HN: NoNDrule nm)
  (Hchk: forallb rule_full (getRules flat) = true)
  oldRegs (xs: string -> option (type (Bit 32)))
  (HB: forall r0 k, In (r0, k) decl -> exists v, M.find r0 oldRegs = Some (existT _ (SyntaxKind k) v))
  (WFN: forall r0 x, M.find r0 oldRegs = Some (existT _ (@NativeKind (option (type (Bit 32))) None) x) -> x = xs r0)
  (Hn_some : forall e, natSome (option (SExp (Bit 32))) None e = Some e)
  (Hn_isT : forall e, natIsSome (option (SExp (Bit 32))) (Some e) = true)
  (Hn_isF : natIsSome (option (SExp (Bit 32))) None = false)
  (Hn_payS : forall e d, natPayload (option (SExp (Bit 32))) (Some e) d = e)
  upd calls rv (Sm: SemAction oldRegs (Kami.Lib.Struct.attrType r type) upd calls rv) :
  exists (env: string -> Z) (rs: list sv) (ws: list (nat * sv)) (rg: sv) (rw rc rn: list sv),
    mk_mod (kd_rule (symRule r)) (rule_outs (symRule r)) = Some (rs, ws) /\
    rs = rg :: (rw ++ (rc ++ rn)) /\
    (let M := fun r0 => evs (env_total env (evprog env ws)) r0 in
     M rg = 1 /\ ents_upd M upd (rev (merge_writes (e_writes (symRule r)) nil)) rw /\
     ents_upd_n M upd (rev (merge_nwrites (e_nwrites (symRule r)) nil)) rn /\
     calls_trace M calls (call_pairs (e_calls (symRule r)) rc)).
Proof.
  assert (Hin: In r (getRules flat)).
  { unfold rule_of in Hr. apply find_some in Hr as [Hr _]. rewrite <- rl_eq. exact Hr. }
  assert (Hf: rule_full r = true) by (rewrite forallb_forall in Hchk; exact (Hchk _ Hin)).
  unfold rule_full in Hf. apply andb_true_iff in Hf as [Hok Htr].
  destruct (rule_translated_mk_mod r Htr) as (rs & ws & Hm).
  destruct (rule_ok_hyps r Hok) as [HK Hfr].
  destruct (henv_kd_sat (rho_ofN oldRegs calls xs) (kd_rule (symRule r))) as [env Henv].
  pose proof (asm_rule_sound (kd_rule (symRule r)) (rho_ofN oldRegs calls xs) env Henv (symRule r) rs ws HK Hm Hfr)
    as (rg & rw & rc & rn & Hrs & Hg & Hw & Hc & Hn).
  cbn zeta in Hg, Hw, Hc, Hn.
  pose proof (rule_convN nm r Hr HAR HN oldRegs xs HB WFN Hn_some Hn_isT Hn_isF Hn_payS eTrue 0 upd calls rv Sm eq_refl)
    as (G & NDc & Rv & Upd & Cl).
  cbn zeta in G, Upd, Cl. rewrite <- symRule_runE in G, Upd, Cl.
  unfold InAll in Upd.
  exists env, rs, ws, rg, rw, rc, rn. split; [exact Hm|]. split; [exact Hrs|]. cbn zeta. split; [|split; [|split]].
  - rewrite Hg, G. reflexivity.
  - exact (ents_upd_all (rho_ofN oldRegs calls xs) _ (e_writes (symRule r)) (e_nwrites (symRule r)) upd Upd _ _ Hw).
  - exact (ents_upd_n_of (rho_ofN oldRegs calls xs) _ (e_writes (symRule r)) (e_nwrites (symRule r)) upd Upd _ _ Hn).
  - exact (calls_trace_of (rho_ofN oldRegs calls xs) _ calls (e_calls (symRule r)) rc Hc Cl).
Qed.

Print Assumptions rule_fidelity_native.

(** Les hypothèses sont disponibles pour les cinq règles à registre natif ([ARNrule] de FidARN, [NoNDrule] de FidGlueN). *)
Definition fidelity_native_instFetchRsIgnore := fun r (Hr: rule_of "instFetchRsIgnore" = Some r) =>
  rule_fidelity_native "instFetchRsIgnore" r Hr arn_instFetchRsIgnore nond_instFetchRsIgnore.
Definition fidelity_native_instFetchRq := fun r (Hr: rule_of "instFetchRq" = Some r) =>
  rule_fidelity_native "instFetchRq" r Hr arn_instFetchRq nond_instFetchRq.
Definition fidelity_native_instFetchRs := fun r (Hr: rule_of "instFetchRs" = Some r) =>
  rule_fidelity_native "instFetchRs" r Hr arn_instFetchRs nond_instFetchRs.
Definition fidelity_native_pgmInitRs := fun r (Hr: rule_of "pgmInitRs" = Some r) =>
  rule_fidelity_native "pgmInitRs" r Hr arn_pgmInitRs nond_pgmInitRs.
Definition fidelity_native_pgmInitRsEnd := fun r (Hr: rule_of "pgmInitRsEnd" = Some r) =>
  rule_fidelity_native "pgmInitRsEnd" r Hr arn_pgmInitRsEnd nond_pgmInitRsEnd.
