(** T3, palier 9 (suite) : application de [FidFresh] aux règles du processeur aplati [FidRun.flat].

    Le contrôle [rule_ok] des 24 règles n'est PAS exécuté dans le noyau de Rocq : les termes de [symRule] portent des
    transports d'égalité sur des preuves opaques (par exemple [KamiProc.width_inst_valid], conversion
    [Bit 32] ↔ [Bit H]) et [vm_compute] y reste bloqué (constaté le 2026-11-07).  Comme pour les références
    SystemVerilog, il est exécuté sur le code extrait en OCaml (FidExtract.v, [chk_rules], [fid_main.ml] avec
    [FID_CHECK=1], [scripts/fid-gen.sh]).  Les théorèmes ci-dessous disent exactement ce que ce contrôle établit :
    si [forallb rule_ok (getRules flat)] vaut [true] sur la règle, [asm_rule_sound] s'applique sans les hypothèses [Hkind] et [fresh]. *)
From Coq Require Import String List Bool ZArith.
Require Import Kami.Syntax Kami.Lib.Struct.
Require Import Kami.Lib.Word Kami.Semantics.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVTree fid.FidFlat fid.FidPrint fid.FidMerge
  fid.FidMergeN fid.FidMod fid.FidModAll fid.FidRun fid.FidFresh.
Import ListNotations.
Local Open Scope list_scope.

(** Hypothèse unique des théorèmes : [forallb rule_ok (getRules flat) = true] (écrite telle quelle, sans définition
    intermédiaire : le noyau, pour comparer une constante à sa définition, risquerait d'évaluer [symRule] sur les règles). *)

Theorem all_rules_hyps_gen (l: list (Attribute (Action Void))) (Hchk: forallb rule_ok l = true)
  (r: Attribute (Action Void)) : In r l ->
  Hkind (e_writes (symRule r)) /\
  (forall vs, tosv_list (kd_rule (symRule r)) (rule_outs (symRule r)) = Some vs -> Forall fresh vs).
Proof.
  intro Hin. apply rule_ok_hyps.
  rewrite forallb_forall in Hchk. exact (Hchk _ Hin).
Qed.

(** Le théorème d'assemblage de FidModAll, sans les hypothèses [Hkind] et [fresh], sous le contrôle exécuté. *)
Theorem asm_rule_sound_checked (Hchk: forallb rule_ok (getRules flat) = true)
  (rho : forall k, string -> type k) (env : string -> Z)
  (r: Attribute (Action Void))
  (Henv : forall x k0, kd_rule (symRule r) x = Some k0 -> env x = encK k0 (rho k0 x)) rs ws :
  In r (getRules flat) ->
  mk_mod (kd_rule (symRule r)) (rule_outs (symRule r)) = Some (rs, ws) ->
  exists rg rw rc rn, rs = rg :: (rw ++ (rc ++ rn)) /\
    (let eff := symRule r in
     let M := fun r0 => evs (env_total env (evprog env ws)) r0 in
     M rg = encK Bool (den rho (e_guard eff)) /\
     ents_sem rho M (e_writes eff) (rev (merge_writes (e_writes eff) nil)) rw /\
     calls_sem rho M (e_calls eff) rc /\
     ents_sem_n rho M (map nconv (e_nwrites eff)) (rev (merge_nwrites (e_nwrites eff) nil)) rn).
Proof.
  intros Hin Hm. destruct (all_rules_hyps_gen _ Hchk r Hin) as [HK Hfr].
  exact (asm_rule_sound (kd_rule (symRule r)) rho env Henv (symRule r) rs ws HK Hm Hfr).
Qed.

(** Palier 10 : sous [forallb rule_full (getRules flat) = true] (écrit tel quel), les 24 règles sont assemblées
    ([mk_mod] réussit, [execNm] comprise) et la conclusion de [asm_rule_sound] tient pour chacune. *)
Theorem asm_rule_complete (Hchk: forallb rule_full (getRules flat) = true)
  (rho : forall k, string -> type k) (env : string -> Z)
  (r: Attribute (Action Void))
  (Henv : forall x k0, kd_rule (symRule r) x = Some k0 -> env x = encK k0 (rho k0 x)) :
  In r (getRules flat) ->
  exists (rs: list sv) (ws: list (nat * sv)), mk_mod (kd_rule (symRule r)) (rule_outs (symRule r)) = Some (rs, ws) /\
  exists rg rw rc rn, rs = rg :: (rw ++ (rc ++ rn)) /\
    (let eff := symRule r in
     let M := fun r0 => evs (env_total env (evprog env ws)) r0 in
     M rg = encK Bool (den rho (e_guard eff)) /\
     ents_sem rho M (e_writes eff) (rev (merge_writes (e_writes eff) nil)) rw /\
     calls_sem rho M (e_calls eff) rc /\
     ents_sem_n rho M (map nconv (e_nwrites eff)) (rev (merge_nwrites (e_nwrites eff) nil)) rn).
Proof.
  intro Hin. assert (Hf: rule_full r = true) by (rewrite forallb_forall in Hchk; exact (Hchk _ Hin)).
  unfold rule_full in Hf. apply andb_true_iff in Hf as [Hok Htr].
  destruct (rule_translated_mk_mod r Htr) as (rs & ws & Hm).
  exists rs, ws. split; [exact Hm|].
  destruct (all_rules_hyps_gen (getRules flat) ltac:(rewrite forallb_forall; intros x Hx; rewrite forallb_forall in Hchk;
      specialize (Hchk _ Hx); unfold rule_full in Hchk; apply andb_true_iff in Hchk as [H1 _]; exact H1) r Hin) as [HK Hfr].
  exact (asm_rule_sound (kd_rule (symRule r)) rho env Henv (symRule r) rs ws HK Hm Hfr).
Qed.

Print Assumptions asm_rule_sound_checked.
Print Assumptions asm_rule_complete.
