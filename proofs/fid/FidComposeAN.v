(** T3, palier 16 : [FidComposeN.rule_fidelity_native] avec les arguments des appels ([FidArgsN.rule_argsN]). *)

From Coq Require Import String List ZArith Bool.
Require Import Kami.Syntax Kami.Lib.FMap Kami.Lib.Word Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVTree fid.FidFlat fid.FidPrint fid.FidMerge
  fid.FidMergeN fid.FidMod fid.FidModAll fid.FidRun fid.FidAR fid.FidConv fid.FidRho fid.FidGlue fid.FidFresh
  fid.FidARN fid.FidConvN fid.FidGlueN fid.FidCompose fid.FidComposeN fid.FidArgs fid.FidArgsN fid.FidComposeA.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem rule_fidelity_native_args nm r (Hr: rule_of nm = Some r) (HAR: ARNrule nm) (HN: NoNDrule nm)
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
     calls_trace M calls (call_pairs (e_calls (symRule r)) rc) /\
     calls_args M calls (call_trips (e_calls (symRule r)) rc)).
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
  pose proof (rule_argsN nm r Hr HAR HN oldRegs xs HB WFN Hn_some Hn_isT Hn_isF Hn_payS eTrue 0 upd calls rv Sm eq_refl)
    as HA.
  cbn zeta in G, Upd, Cl. rewrite <- symRule_runE in G, Upd, Cl, HA.
  unfold InAll in Upd.
  exists env, rs, ws, rg, rw, rc, rn. split; [exact Hm|]. split; [exact Hrs|]. cbn zeta. split; [|split; [|split; [|split]]].
  - rewrite Hg, G. reflexivity.
  - exact (ents_upd_all (rho_ofN oldRegs calls xs) _ (e_writes (symRule r)) (e_nwrites (symRule r)) upd Upd _ _ Hw).
  - exact (ents_upd_n_of (rho_ofN oldRegs calls xs) _ (e_writes (symRule r)) (e_nwrites (symRule r)) upd Upd _ _ Hn).
  - exact (calls_trace_of (rho_ofN oldRegs calls xs) _ calls (e_calls (symRule r)) rc Hc Cl).
  - exact (calls_args_of (rho_ofN oldRegs calls xs) _ calls (e_calls (symRule r)) rc Hc HA).
Qed.

Print Assumptions rule_fidelity_native_args.

Definition fidelity_args_instFetchRsIgnore := fun r (Hr: rule_of "instFetchRsIgnore" = Some r) =>
  rule_fidelity_native_args "instFetchRsIgnore" r Hr arn_instFetchRsIgnore nond_instFetchRsIgnore.
Definition fidelity_args_instFetchRq := fun r (Hr: rule_of "instFetchRq" = Some r) =>
  rule_fidelity_native_args "instFetchRq" r Hr arn_instFetchRq nond_instFetchRq.
Definition fidelity_args_instFetchRs := fun r (Hr: rule_of "instFetchRs" = Some r) =>
  rule_fidelity_native_args "instFetchRs" r Hr arn_instFetchRs nond_instFetchRs.
Definition fidelity_args_pgmInitRs := fun r (Hr: rule_of "pgmInitRs" = Some r) =>
  rule_fidelity_native_args "pgmInitRs" r Hr arn_pgmInitRs nond_pgmInitRs.
Definition fidelity_args_pgmInitRsEnd := fun r (Hr: rule_of "pgmInitRsEnd" = Some r) =>
  rule_fidelity_native_args "pgmInitRsEnd" r Hr arn_pgmInitRsEnd nond_pgmInitRsEnd.
