(** T3, palier 16 : les arguments des appels dans la composition.

    [FidCompose.rule_fidelity] relie les sorties de condition d'appel du module assemblé aux méthodes appelées par la
    trace ([calls_trace]), sans comparer les arguments. Avec [FidArgs.ar_args], on ajoute : pour toute méthode appelée
    par la trace avec l'argument [a], une sortie de condition d'appel de cette méthode vaut 1 et la sortie d'argument
    du même appel vaut [a] (codé). *)

From Coq Require Import String List ZArith Bool.
Require Import Kami.Syntax Kami.Lib.FMap Kami.Lib.Word Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVTree fid.FidFlat fid.FidPrint fid.FidMerge
  fid.FidMergeN fid.FidMod fid.FidModAll fid.FidRun fid.FidAR fid.FidConv fid.FidRho fid.FidGlue fid.FidFresh
  fid.FidCompose fid.FidArgs.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Sorties (condition, argument) de chaque appel, avec la méthode et la signature de l'appel. *)
Fixpoint call_trips (l: list CallItem) (rs: list sv) : list (string * SignatureT * sv * sv) :=
  match l, rs with
  | (_, m, s, _, _) :: l', rc :: ra :: rest => (m, s, rc, ra) :: call_trips l' rest
  | _, _ => nil
  end.

Lemma call_trips_sem rho (M: sv -> Z) (l: list CallItem) : forall rs, calls_sem rho M l rs ->
  forall c m s n k e, In (c, m, s, n, existT (fun k => SE k) k e) l ->
    exists rc ra, In (m, s, rc, ra) (call_trips l rs) /\ M rc = encK Bool (den rho c) /\ M ra = encK k (den rho e).
Proof.
  induction l as [|[[[[c0 m0] s0] n0] [k0 v0]] t IH]; intros rs H c m s n k e Hi; [destruct Hi|].
  destruct rs as [|rc [|ra rest]]; try (destruct H; fail).
  cbn [calls_sem] in H. destruct H as (Hc & Ha & H'). cbn [call_trips].
  destruct Hi as [Hi|Hi].
  - injection Hi; intros; subst;
      repeat match goal with Hx: existT _ _ _ = existT _ _ _ |- _ => apply Eqdep.EqdepTheory.inj_pair2 in Hx; subst end.
    exists rc, ra. split; [left; reflexivity|]. split; assumption.
  - destruct (IH rest H' c m s n k e Hi) as (rc1 & ra1 & H1 & H2 & H3).
    exists rc1, ra1. split; [right; exact H1|]. split; assumption.
Qed.

Definition calls_args (M: sv -> Z) (calls: MethsT) (trips: list (string * SignatureT * sv * sv)) : Prop :=
  forall m s a v, M.find m calls = Some (existT SignT s (a, v)) ->
    exists rc ra, In (m, s, rc, ra) trips /\ M rc = 1 /\ M ra = encK (arg s) a.

Lemma calls_args_of rho (M: sv -> Z) (calls: MethsT) (l: list CallItem) rs (Hcs: calls_sem rho M l rs)
  (HA: ArgsOK rho calls l) : calls_args M calls (call_trips l rs).
Proof.
  intros m s a v Hf. destruct (HA m s a v Hf) as (c & n & e & Hi & Hc & He).
  destruct (call_trips_sem rho M l rs Hcs c m s n (arg s) e Hi) as (rc & ra & H1 & H2 & H3).
  exists rc, ra. split; [exact H1|]. split.
  - rewrite H2, Hc. reflexivity.
  - rewrite H3, He. reflexivity.
Qed.

(** [ar_args] pour une règle du processeur aplati (comme [FidGlue.rule_conv]). *)
Theorem rule_args nm r (Hr: rule_of nm = Some r) (HAR: ARrule nm) (HN: NoNDrule nm)
  oldRegs (HB: forall r0 k, In (r0, k) decl -> exists v, M.find r0 oldRegs = Some (existT _ (SyntaxKind k) v))
  upd calls rv (Sm: SemAction oldRegs (Kami.Lib.Struct.attrType r type) upd calls rv) :
  ArgsOK (rho_of oldRegs calls) calls (e_calls (symRule r)).
Proof.
  unfold NoNDrule in HN. rewrite Hr in HN.
  assert (HA: forall rho0, AR rho0 decl Void (Kami.Lib.Struct.attrType r SE) (Kami.Lib.Struct.attrType r type)).
  { intro rho0. pose proof (HAR rho0) as H. rewrite Hr in H. exact H. }
  rewrite symRule_runE. exact (ar_args_run oldRegs decl Void _ _ HB HA eTrue 0 HN upd calls rv Sm eq_refl).
Qed.

(** [rule_fidelity] avec les arguments des appels. *)
Theorem rule_fidelity_args nm r (Hr: rule_of nm = Some r) (HAR: ARrule nm) (HN: NoNDrule nm)
  (Hchk: forallb rule_full (getRules flat) = true)
  oldRegs (HB: forall r0 k, In (r0, k) decl -> exists v, M.find r0 oldRegs = Some (existT _ (SyntaxKind k) v))
  upd calls rv (Sm: SemAction oldRegs (Kami.Lib.Struct.attrType r type) upd calls rv) :
  exists (env: string -> Z) (rs: list sv) (ws: list (nat * sv)) (rg: sv) (rw rc rn: list sv),
    mk_mod (kd_rule (symRule r)) (rule_outs (symRule r)) = Some (rs, ws) /\
    rs = rg :: (rw ++ (rc ++ rn)) /\
    (let M := fun r0 => evs (env_total env (evprog env ws)) r0 in
     M rg = 1 /\ ents_upd M upd (rev (merge_writes (e_writes (symRule r)) nil)) rw /\
     calls_trace M calls (call_pairs (e_calls (symRule r)) rc) /\
     calls_args M calls (call_trips (e_calls (symRule r)) rc)).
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
  pose proof (rule_args nm r Hr HAR HN oldRegs HB upd calls rv Sm) as HA.
  exists env, rs, ws, rg, rw, rc, rn. split; [exact Hm|]. split; [exact Hrs|]. cbn zeta. split; [|split; [|split]].
  - rewrite Hg, G. reflexivity.
  - exact (ents_upd_of (rho_of oldRegs calls) _ (e_writes (symRule r)) upd Upd ND _ _ Hw).
  - exact (calls_trace_of (rho_of oldRegs calls) _ calls (e_calls (symRule r)) rc Hc Cl).
  - exact (calls_args_of (rho_of oldRegs calls) _ calls (e_calls (symRule r)) rc Hc HA).
Qed.

Print Assumptions rule_fidelity_args.

Definition fidelity_args_execBypass := fun r (Hr: rule_of "execBypass" = Some r) => rule_fidelity_args "execBypass" r Hr ar_execBypass nond_execBypass.
Definition fidelity_args_pgmInitRq := fun r (Hr: rule_of "pgmInitRq" = Some r) => rule_fidelity_args "pgmInitRq" r Hr ar_pgmInitRq nond_pgmInitRq.
Definition fidelity_args_pgmInitRqEnd := fun r (Hr: rule_of "pgmInitRqEnd" = Some r) => rule_fidelity_args "pgmInitRqEnd" r Hr ar_pgmInitRqEnd nond_pgmInitRqEnd.
Definition fidelity_args_wrongEpoch := fun r (Hr: rule_of "wrongEpoch" = Some r) => rule_fidelity_args "wrongEpoch" r Hr ar_wrongEpoch nond_wrongEpoch.
Definition fidelity_args_decodeLd := fun r (Hr: rule_of "decodeLd" = Some r) => rule_fidelity_args "decodeLd" r Hr ar_decodeLd nond_decodeLd.
Definition fidelity_args_decodeSt := fun r (Hr: rule_of "decodeSt" = Some r) => rule_fidelity_args "decodeSt" r Hr ar_decodeSt nond_decodeSt.
Definition fidelity_args_decodeNm := fun r (Hr: rule_of "decodeNm" = Some r) => rule_fidelity_args "decodeNm" r Hr ar_decodeNm nond_decodeNm.
Definition fidelity_args_modifyPc := fun r (Hr: rule_of "modifyPc" = Some r) => rule_fidelity_args "modifyPc" r Hr ar_modifyPc nond_modifyPc.
Definition fidelity_args_execNm := fun r (Hr: rule_of "execNm" = Some r) => rule_fidelity_args "execNm" r Hr ar_execNm nond_execNm.
Definition fidelity_args_reqLd := fun r (Hr: rule_of "reqLd" = Some r) => rule_fidelity_args "reqLd" r Hr ar_reqLd nond_reqLd.
Definition fidelity_args_reqSt := fun r (Hr: rule_of "reqSt" = Some r) => rule_fidelity_args "reqSt" r Hr ar_reqSt nond_reqSt.
Definition fidelity_args_repSt := fun r (Hr: rule_of "repSt" = Some r) => rule_fidelity_args "repSt" r Hr ar_repSt nond_repSt.
Definition fidelity_args_repLdZ := fun r (Hr: rule_of "repLdZ" = Some r) => rule_fidelity_args "repLdZ" r Hr ar_repLdZ nond_repLdZ.
Definition fidelity_args_repLd := fun r (Hr: rule_of "repLd" = Some r) => rule_fidelity_args "repLd" r Hr ar_repLd nond_repLd.
Definition fidelity_args_reqStF := fun r (Hr: rule_of "reqStF" = Some r) => rule_fidelity_args "reqStF" r Hr ar_reqStF nond_reqStF.
Definition fidelity_args_reqLdF := fun r (Hr: rule_of "reqLdF" = Some r) => rule_fidelity_args "reqLdF" r Hr ar_reqLdF nond_reqLdF.
