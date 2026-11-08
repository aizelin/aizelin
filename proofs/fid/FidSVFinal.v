(** T3, palier 19, partie 4 : de la trace de Kami au TEXTE des références.

    Les théorèmes de fidélité des paliers 12 à 16 ([FidComposeA.rule_fidelity_args], [FidComposeAN.rule_fidelity_native_args],
    [FidComposeI.fidelity_irqSample]) disent qu'un pas de Kami fixe les sorties du module STRUCTURÉ [(rs, ws)] de [mk_mod],
    évaluées par [evs].  On y ajoute ici, sous le contrôle exécuté [chk_text nm = true] : le texte [s] que [sv_rule3]
    imprime pour la règle — celui des références des miters — se relit par la spécification de FidSVText.v en un module
    [m] dont l'évaluation, avec les entrées [iota], réussit et donne sur chaque sortie de largeur non nulle la même valeur
    [M r].  Les preuves recopient celles des paliers 12 à 16 pour garder la valuation [env] et sa cohérence [Henv]
    (les énoncés existants la cachent sous un quantificateur existentiel) ; les théorèmes des paliers précédents ne
    changent pas. *)

From Coq Require Import String List ZArith Bool.
Require Import Kami.Syntax Kami.Lib.FMap Kami.Lib.Word Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVTree fid.FidFlat fid.FidPrint fid.FidMerge
  fid.FidMergeN fid.FidMod fid.FidModAll fid.FidRun fid.FidAR fid.FidConv fid.FidRho fid.FidGlue fid.FidFresh
  fid.FidARN fid.FidConvN fid.FidGlueN fid.FidIrq fid.FidCompose fid.FidComposeN fid.FidArgs fid.FidArgsN
  fid.FidComposeA fid.FidPrint3 fid.FidSVText fid.FidSVCheck fid.FidSVRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma chk_text_rule nm r : rule_of nm = Some r -> chk_text nm = text_ok nm (symRule r).
Proof. intro Hr. unfold chk_text, findRule. unfold rule_of in Hr. rewrite <- rl_eq, Hr. reflexivity. Qed.

(** Ce que le texte dit, pour toute valuation cohérente avec la table de genres. *)
Definition TextOuts (nm: string) (eff: Eff) (env: string -> Z) (rs: list sv) (ws: list (nat * sv)) : Prop :=
  exists (s: string) (m: smod) (done: list (string * Z)),
    sv_rule3 nm eff = Some s /\ read_mod s = Some m /\
    mod_eval m (iota (binds ws rs) (env_total env (evprog env ws))) = Some done /\
    Forall2 (fun (o: string * nat) r0 => snd o <> 0%nat -> zlk (fst o) done = Some (evs (env_total env (evprog env ws)) r0))
      (out_names eff) rs.

Lemma text_part nm eff rho env (Henv: forall x k0, kd_rule eff x = Some k0 -> env x = encK k0 (rho k0 x)) rs ws :
  mk_mod (kd_rule eff) (rule_outs eff) = Some (rs, ws) -> text_ok nm eff = true -> TextOuts nm eff env rs ws.
Proof.
  intros Hm Ht. unfold text_ok in Ht. cbv zeta in Ht. change (kd_of (kd_table eff)) with (kd_rule eff) in Ht. rewrite Hm in Ht.
  destruct (read_mod (print_mod nm eff rs ws)) as [m|] eqn:Er; [|discriminate].
  destruct (validate_sound (kd_rule eff) rho env Henv (out_names eff) rs ws m Ht) as (done & D1 & D2).
  exists (print_mod nm eff rs ws), m, done. split; [unfold sv_rule3; rewrite Hm; reflexivity|].
  split; [exact Er|]. split; [exact D1|exact D2].
Qed.

(** [FidComposeA.rule_fidelity_args] et le texte (16 règles et les deux retraits). *)
Theorem rule_fidelity_text nm r (Hr: rule_of nm = Some r) (HAR: ARrule nm) (HN: NoNDrule nm)
  (Hchk: forallb rule_full (getRules flat) = true) (Htxt: chk_text nm = true)
  oldRegs (HB: forall r0 k, In (r0, k) decl -> exists v, M.find r0 oldRegs = Some (existT _ (SyntaxKind k) v))
  upd calls rv (Sm: SemAction oldRegs (Kami.Lib.Struct.attrType r type) upd calls rv) :
  exists (env: string -> Z) (rs: list sv) (ws: list (nat * sv)) (rg: sv) (rw rc rn: list sv),
    mk_mod (kd_rule (symRule r)) (rule_outs (symRule r)) = Some (rs, ws) /\
    rs = rg :: (rw ++ (rc ++ rn)) /\
    TextOuts nm (symRule r) env rs ws /\
    (let M := fun r0 => evs (env_total env (evprog env ws)) r0 in
     M rg = 1 /\ ents_upd M upd (rev (merge_writes (e_writes (symRule r)) nil)) rw /\
     calls_trace M calls (call_pairs (e_calls (symRule r)) rc) /\
     calls_args M calls (call_trips (e_calls (symRule r)) rc)).
Proof.
  rewrite (chk_text_rule nm r Hr) in Htxt.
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
  pose proof (rule_args nm r Hr HAR HN oldRegs HB upd calls rv Sm) as HA.
  pose proof (text_part nm (symRule r) (rho_of oldRegs calls) env Henv rs ws Hm Htxt) as HT.
  exists env, rs, ws, rg, rw, rc, rn. split; [exact Hm|]. split; [exact Hrs|]. split; [exact HT|].
  cbn zeta. split; [|split; [|split]].
  - rewrite Hg, G. reflexivity.
  - exact (ents_upd_of (rho_of oldRegs calls) _ (e_writes (symRule r)) upd Upd ND _ _ Hw).
  - exact (calls_trace_of (rho_of oldRegs calls) _ calls (e_calls (symRule r)) rc Hc Cl).
  - exact (calls_args_of (rho_of oldRegs calls) _ calls (e_calls (symRule r)) rc Hc HA).
Qed.

(** [FidComposeAN.rule_fidelity_native_args] et le texte (5 règles à registres natifs). *)
Theorem rule_fidelity_native_text nm r (Hr: rule_of nm = Some r) (HAR: ARNrule nm) (HN: NoNDrule nm)
  (Hchk: forallb rule_full (getRules flat) = true) (Htxt: chk_text nm = true)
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
    TextOuts nm (symRule r) env rs ws /\
    (let M := fun r0 => evs (env_total env (evprog env ws)) r0 in
     M rg = 1 /\ ents_upd M upd (rev (merge_writes (e_writes (symRule r)) nil)) rw /\
     ents_upd_n M upd (rev (merge_nwrites (e_nwrites (symRule r)) nil)) rn /\
     calls_trace M calls (call_pairs (e_calls (symRule r)) rc) /\
     calls_args M calls (call_trips (e_calls (symRule r)) rc)).
Proof.
  rewrite (chk_text_rule nm r Hr) in Htxt.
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
  pose proof (rule_argsN nm r Hr HAR HN oldRegs xs HB WFN Hn_some Hn_isT Hn_isF Hn_payS eTrue 0 upd calls rv Sm eq_refl)
    as HA.
  cbn zeta in G, Upd, Cl. rewrite <- symRule_runE in G, Upd, Cl, HA.
  unfold InAll in Upd.
  pose proof (text_part nm (symRule r) (rho_ofN oldRegs calls xs) env Henv rs ws Hm Htxt) as HT.
  exists env, rs, ws, rg, rw, rc, rn. split; [exact Hm|]. split; [exact Hrs|]. split; [exact HT|].
  cbn zeta. split; [|split; [|split; [|split]]].
  - rewrite Hg, G. reflexivity.
  - exact (ents_upd_all (rho_ofN oldRegs calls xs) _ (e_writes (symRule r)) (e_nwrites (symRule r)) upd Upd _ _ Hw).
  - exact (ents_upd_n_of (rho_ofN oldRegs calls xs) _ (e_writes (symRule r)) (e_nwrites (symRule r)) upd Upd _ _ Hn).
  - exact (calls_trace_of (rho_ofN oldRegs calls xs) _ calls (e_calls (symRule r)) rc Hc Cl).
  - exact (calls_args_of (rho_ofN oldRegs calls xs) _ calls (e_calls (symRule r)) rc Hc HA).
Qed.

(** [FidComposeI.fidelity_irqSample] et le texte. *)
Theorem fidelity_irqSample_text r (Hr: rule_of "irqSample" = Some r)
  (Hchk: forallb rule_full (getRules flat) = true) (Htxt: chk_text "irqSample" = true)
  oldRegs upd calls rv (Sm: SemAction oldRegs (Kami.Lib.Struct.attrType r type) upd calls rv) :
  exists (env: string -> Z) (rs: list sv) (ws: list (nat * sv)) (rg: sv) (rw rc rn: list sv),
    mk_mod (kd_rule (symRule r)) (rule_outs (symRule r)) = Some (rs, ws) /\
    rs = rg :: (rw ++ (rc ++ rn)) /\
    TextOuts "irqSample" (symRule r) env rs ws /\
    (let M := fun r0 => evs (env_total env (evprog env ws)) r0 in
     M rg = 1 /\ ents_upd M upd (rev (merge_writes (e_writes (symRule r)) nil)) rw /\
     calls_trace M calls (call_pairs (e_calls (symRule r)) rc) /\
     calls_args M calls (call_trips (e_calls (symRule r)) rc)).
Proof.
  rewrite (chk_text_rule "irqSample" r Hr) in Htxt.
  assert (Hin: In r (getRules flat)).
  { unfold rule_of in Hr. apply find_some in Hr as [Hr _]. rewrite <- rl_eq. exact Hr. }
  assert (Hf: rule_full r = true) by (rewrite forallb_forall in Hchk; exact (Hchk _ Hin)).
  unfold rule_full in Hf. apply andb_true_iff in Hf as [Hok Htr].
  destruct (rule_translated_mk_mod r Htr) as (rs & ws & Hm).
  destruct (rule_ok_hyps r Hok) as [HK Hfr].
  pose proof irq_is_rule as Ei. rewrite Hr in Ei. destruct Ei as [ES ET].
  rewrite ET in Sm.
  destruct (conv_irq oldRegs upd calls rv Sm) as (rho & G & ND & NDc & Rv & Upd & Cl).
  assert (HA: ArgsOK rho calls (e_calls (runE irqS eTrue 0))).
  { destruct irq_eff as (_ & Ec & _). intros m s a v Hf. exfalso.
    pose proof (proj2 (Cl m)) as Hn. rewrite Ec in Hn. cbn in Hn. rewrite (Hn (fun H => H)) in Hf. discriminate. }
  assert (Es: symRule r = runE irqS eTrue 0) by (rewrite symRule_runE, ES; reflexivity).
  rewrite <- Es in G, ND, Upd, Cl, HA.
  destruct (henv_kd_sat rho (kd_rule (symRule r))) as [env Henv].
  pose proof (asm_rule_sound (kd_rule (symRule r)) rho env Henv (symRule r) rs ws HK Hm Hfr)
    as (rg & rw & rc & rn & Hrs & Hg & Hw & Hc & Hn).
  cbn zeta in Hg, Hw.
  pose proof (text_part "irqSample" (symRule r) rho env Henv rs ws Hm Htxt) as HT.
  exists env, rs, ws, rg, rw, rc, rn. split; [exact Hm|]. split; [exact Hrs|]. split; [exact HT|].
  cbn zeta. split; [|split; [|split]].
  - rewrite Hg, G. reflexivity.
  - exact (ents_upd_of rho _ (e_writes (symRule r)) upd Upd ND _ _ Hw).
  - exact (calls_trace_of rho _ calls (e_calls (symRule r)) rc Hc Cl).
  - exact (calls_args_of rho _ calls (e_calls (symRule r)) rc Hc HA).
Qed.

Print Assumptions rule_fidelity_text.
Print Assumptions rule_fidelity_native_text.
Print Assumptions fidelity_irqSample_text.
